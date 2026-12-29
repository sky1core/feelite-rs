import RenderText
import DecimalConversion
import RestatementView

namespace Feelite.RenderValue

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop render_string)
open RenderExtract.value (Value)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.number (Number)
open RestatementView
open feelite.number.render_segments (DigitDomain)
open feelite.diagnostic (Span)
open feelite.eval.failure (EvaluationFailure)
open RenderText (Buffer Bytes)
open PublicClassificationSpecIndependent (signedValue Publishable Allowed)
open DecimalTextRenderingSpec (Plain)
open private make from PowerDiagnostics
open private read_domain from DecimalTextRenderingHost

noncomputable section

def one (step : RenderStep) : alloc.vec.Vec RenderStep := alloc.vec.Vec.from [step] (by simp; scalar_tac)

structure Library : Prop extends Buffer where
  pop : ∀ (v : alloc.vec.Vec RenderStep) step (rest : alloc.vec.Vec RenderStep),
    v.val = rest.val ++ [step] →
    alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some step, rest)
  done : alloc.vec.Vec.pop alloc.alloc.Global (alloc.vec.Vec.new RenderStep) =
    .ok (none, alloc.vec.Vec.new RenderStep)
  reserve : ∀ k : Usize, k.val ≤ 65536 → alloc.string.String.with_capacity k = .ok ""
  share : ∀ x : String, x.utf8ByteSize ≤ 65536 →
    ∃ a, alloc.rcs.arc.ArcStr.Insts.CoreConvertFromString.from x = .ok a ∧ Bytes a.val x
  success : core.result.Result.err (core.result.Result.Ok () :
    core.result.Result Unit DigitDomain) = .ok none
  error : ∀ d : DigitDomain, core.result.Result.err
    (core.result.Result.Err d : core.result.Result Unit DigitDomain) = .ok (some d)

theorem Library.reserved (lib : Library) {k : Usize} (size : k.val = 65536) (i : Usize) :
    alloc.string.String.with_capacity (core.cmp.impls.OrdUsize.min i k) = .ok "" :=
  lib.reserve _ (by simp [size])

theorem push (step : RenderStep) : alloc.vec.Vec.push (alloc.vec.Vec.new RenderStep) step = .ok (one step) := by
  unfold alloc.vec.Vec.push
  dsimp only
  rw [dite_eq_left (by simp [alloc.vec.Vec.new]; scalar_tac)]
  rfl

theorem finish (lib : Library) (span : Span) (x : String) (small : x.utf8ByteSize ≤ 65536) :
    ∃ a : Arc Str, Bytes a.val x ∧
      render_string_loop ⟨alloc.vec.Vec.new RenderStep, x, span⟩ = .ok (.Ok (.String a)) := by
  obtain ⟨a, share, same⟩ := lib.share x small
  refine ⟨a, same, ?_⟩
  rw [render_string_loop, loop.eq_1]
  simp only [render_string_loop.body, lib.done, Std.uncurry_apply_pair, Std.bind_ok, core.convert.IntoFrom.into, share]

theorem single (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    (span : Span) (n : Number) (hp : Publishable (RestatementView.value (stored n).1))
    (reads : IsNarrow n ∨ WideReads) :
    ∃ (codes : List Nat) (a : Arc Str), Plain (RestatementView.value (stored n).1) codes ∧
      a.val.val.map (fun b => b.val) = codes ∧
      render_string_loop ⟨one (.Value (.Number n)), "", span⟩ = .ok (.Ok (.String a)) := by
  let y := fun codes : List Nat => String.ofList (codes.map Char.ofNat)
  obtain ⟨codes, plain, size, step⟩ := RenderText.number lib.toBuffer text c ⟨alloc.vec.Vec.new RenderStep, "", span⟩ n
    (by simp) hp reads
  have small : (y codes).utf8ByteSize ≤ 65536 := by
    have eq := DecimalTextRenderingMath.plain_utf8_size plain
    rw [String.toUTF8_eq_toByteArray, String.size_toByteArray] at eq
    exact eq.trans_le (size.trans (by decide))
  obtain ⟨a, same, done⟩ := finish lib span (y codes) small
  refine ⟨codes, a, plain, same.trans (DecimalTextRenderingMath.plain_utf8 plain), ?_⟩
  have pop := lib.pop (one (.Value (.Number n))) (.Value (.Number n)) (alloc.vec.Vec.new RenderStep) rfl
  dsimp only [y] at small
  simp only [RenderText.outcome, String.utf8ByteSize_empty, Nat.zero_add, String.empty_append,
    ite_eq_left small] at step
  rw [render_string_loop, loop.eq_1]
  simp only [render_string_loop.body, pop, step, Std.uncurry_apply_pair, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact done

theorem argument {s : Slice Value} {v : Value} (h : s.val = [v]) :
    Slice.len s = 1#usize ∧ Slice.index_usize s 0#usize = .ok v := by
  obtain ⟨x, run, eq⟩ := DivisionProof.checked (Slice.index_usize_spec s 0#usize (by simp [h]))
  rw [eq] at run
  exact ⟨UScalar.eq_of_val_eq (by rw [Slice.len_val]; change s.val.length = 1; rw [h]; rfl), by simpa [h] using run⟩

theorem enter (lib : Library) (span : Span) (s : Slice Value) (n : Number)
    (arg : s.val = [.Number n]) (ok : n.public_domain = .ok (.Ok ())) :
    render_string s span = render_string_loop ⟨one (.Value (.Number n)), "", span⟩ := by
  obtain ⟨len, get⟩ := argument arg
  obtain ⟨k, cap, size⟩ := RenderText.capacity
  simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
    Value.numeric_domain, ok, lib.success,
    core.result.Result.Insts.CoreOpsTry.branch, Value.layout, value.LayoutUse.scalar,
    value.ValueLayout.scalar, Value.is_null, Bool.false_eq_true, cap, lift, Std.uncurry_apply_pair, lib.reserved size]
  exact congrArg (fun a => Std.bind a (fun pending =>
    render_string_loop ⟨pending, "", span⟩)) (push (.Value (.Number n))) |>.trans
    (Std.bind_ok _ _)

theorem call (state : eval.state.Evaluation) (span : Span) (s : Slice Value) (n : Number)
    (arg : s.val = [.Number n]) :
    eval.finish_conversion state .String s span =
      (do let r ← render_string s span; pure (r, state)) := by
  obtain ⟨len, get⟩ := argument arg
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, len, ↓reduceIte, get, Std.bind_ok]
  rfl

theorem rejected (lib : Library) (text : PowerDiagnostics.Text) (span : Span) (s : Slice Value)
    (n : Number) (d : DigitDomain) (arg : s.val = [.Number n]) (bad : n.public_domain = .ok (.Err d)) :
    ∃ message, render_string s span =
      .ok (.Err (PowerDiagnostics.numeric span (toStr "string") (toStr "NUMBER_OVERFLOW") message)) := by
  obtain ⟨len, get⟩ := argument arg
  simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
    Value.numeric_domain, bad, lib.error]
  cases d
  all_goals
    simp only [number.DigitDomain.diagnostic_fields, feelite.number.NUMERIC_RANGE_MESSAGE,
      Std.bind_ok, Std.uncurry_apply_pair]
    simp only [make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
      text.2.1, feelite.diagnostic.Diagnostic.with_cause, feelite.eval.failure.semantic_stop,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, PowerDiagnostics.numeric, feelite.eval.numeric.NUMERIC_CAUSE]
    exact ⟨_, Std.bind_ok _ (fun ef : EvaluationFailure =>
      Result.ok (core.result.Result.Err (T := Value) ef))⟩

def Checks.number : Prop :=
  Library → PowerDiagnostics.Text → DecimalConversion.Calls →
  ∀ (state : eval.state.Evaluation) (span : Span) (s : Slice Value) (n : Number),
    s.val = [.Number n] → Allowed (RestatementView.value (stored n).1) (stored n).2 →
    (IsNarrow n ∨ WideReads) →
    let run := eval.finish_conversion state .String s span
    (Publishable (RestatementView.value (stored n).1) →
      ∃ (codes : List Nat) (a : Arc Str), Plain (RestatementView.value (stored n).1) codes ∧
        a.val.val.map (fun b => b.val) = codes ∧ run = .ok (.Ok (.String a), state)) ∧
    (¬ Publishable (RestatementView.value (stored n).1) →
      ∃ msg, run = .ok (.Err (PowerDiagnostics.numeric span (toStr "string")
        (toStr "NUMBER_OVERFLOW") msg), state))

theorem number : Checks.number := by
  intro lib text c state span s n arg valid reads
  have domain := read_domain n (fun wide => reads.resolve_left wide)
  dsimp only
  rw [call state span s n arg]
  constructor
  · intro fits
    have ok := PublicClassificationSpecIndependent.allowed_publishable _ _ fits valid
    obtain ⟨codes, a, plain, eq, loop⟩ := single lib text c.contracts span n fits reads
    refine ⟨codes, a, plain, eq, ?_⟩
    rw [enter lib span s n arg (domain.trans (congrArg Result.ok ok)), loop, Std.bind_ok]
    rfl
  intro bad
  cases h : (stored n).2 with
  | Ok u =>
    cases u
    rw [h] at valid
    exact (bad valid).elim
  | Err d =>
    obtain ⟨msg, run⟩ := rejected lib text span s n d arg (domain.trans (congrArg Result.ok h))
    refine ⟨msg, ?_⟩
    rw [run, Std.bind_ok]
    rfl

end
end Feelite.RenderValue

#print axioms Feelite.RenderValue.number
