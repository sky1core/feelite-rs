import RenderValue

namespace Feelite.RenderFrames

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
open RenderText (Bytes limit)
open PublicClassificationSpecIndependent (Publishable signedValue)
open DecimalTextRenderingSpec (Plain)

noncomputable section

abbrev Iter := core.slice.iter.Iter Entry

structure Library : Prop extends RenderValue.Library where
  view : ∀ {α : Type} (a : Arc α),
    alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val
  nil : ∀ s : Slice Value, s.val = [] → core.slice.Slice.split_first s = .ok none
  cons : ∀ (s : Slice Value) v vs, s.val = v :: vs →
    ∃ t, core.slice.Slice.split_first s = .ok (some (v, t)) ∧ t.val = vs

def Valid (r : StringRendering) : Prop :=
  r.text.utf8ByteSize ≤ 65536 ∧ r.pending.val.length ≤ r.text.utf8ByteSize

def Emitted (r : StringRendering) (s : RenderStep) (y : String) (v : alloc.vec.Vec RenderStep) : Prop :=
  if r.text.utf8ByteSize + y.utf8ByteSize ≤ 65536 then
    r.advance s = .ok (.Ok (), ⟨v, r.text ++ y, r.span⟩)
  else ∃ z, r.advance s = .ok (.Err (.Failure (limit r.span)), z)

def after (v : alloc.vec.Vec RenderStep) (span : Span) (x y : String) :=
  if x.utf8ByteSize + y.utf8ByteSize ≤ 65536 then
    render_string_loop ⟨v, x ++ y, span⟩
  else .ok (.Err (.Failure (limit span)))

theorem forward (T : Type) (e : EvaluationFailure) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame EvaluationFailure) (.Err e) =
      .ok (core.result.Result.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  exact Std.bind_ok e (fun ef => .ok (core.result.Result.Err (T := T) ef))

theorem popped (lib : Library) (r : StringRendering) (s : RenderStep) (v stack : alloc.vec.Vec RenderStep)
    (top : stack.val = r.pending.val ++ [s]) (y : String) (step : Emitted r s y v) :
    render_string_loop ⟨stack, r.text, r.span⟩ = after v r.span r.text y := by
  have pop := lib.pop stack s r.pending top
  cases r
  unfold Emitted at step
  rw [render_string_loop, loop.eq_1]
  simp only [render_string_loop.body, pop, Std.uncurry_apply_pair, Std.bind_ok]
  unfold after
  split at step
  · rename_i h
    rw [ite_eq_left h]
    simp only [step, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  · rename_i h
    obtain ⟨z, err⟩ := step
    rw [ite_eq_right h]
    simp only [err, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      forward]

theorem follow (a b : alloc.vec.Vec RenderStep) (span : Span) (x y z : String)
    (run : (x ++ y).utf8ByteSize ≤ 65536 →
      render_string_loop ⟨a, x ++ y, span⟩ = after b span (x ++ y) z) :
    after a span x y = after b span x (y ++ z) := by
  rw [after]
  split
  · rename_i h
    rw [run (by simpa using h)]
    simp only [after, String.utf8ByteSize_append, String.append_assoc, Nat.add_assoc]
  · rename_i h
    rw [after, ite_eq_right (by rw [String.utf8ByteSize_append]; omega)]

theorem literal (y : String) (h : y.toByteArray.size ≤ U32.max) : Bytes (toStr y h) y := by
  simp only [Bytes, toStr, Slice.from_val, List.map_map, String.toUTF8_eq_toByteArray, BoundaryCommon.toList_eq]
  rfl

theorem single (r : StringRendering) (s : RenderStep) (y : String)
    (run : r.advance s = .ok (RenderText.outcome r y)) : Emitted r s y r.pending := by
  unfold Emitted
  unfold RenderText.outcome at run
  split at run
  · rename_i h
    rw [ite_eq_left h]
    exact run
  · rename_i h
    rw [ite_eq_right h]
    exact ⟨_, run⟩

theorem next (it : Iter) (e : Entry) (es : List Entry) (rows : it.slice.val.drop it.i = e :: es) :
    core.slice.iter.IteratorSliceIter.next it = .ok (some e, {it with i := it.i + 1}) ∧
      it.slice.val.drop (it.i + 1) = es := by
  have available : it.i < it.slice.val.length := by
    have eq := congrArg List.length rows
    rw [List.length_drop, List.length_cons] at eq
    omega
  have hd := congrArg List.head? rows
  have same : it.slice.val[it.i] = e := by simpa [List.head?_drop, available] using hd
  constructor
  · rw [core.slice.iter.IteratorSliceIter.next, dite_eq_left (by simpa using available)]
    simp
    exact same
  · rw [← List.drop_drop, rows]; rfl

theorem done (it : Iter) (rows : it.slice.val.drop it.i = []) :
    core.slice.iter.IteratorSliceIter.next it = .ok (none, it) := by
  have eq := congrArg List.length rows
  rw [List.length_drop, List.length_nil] at eq
  rw [core.slice.iter.IteratorSliceIter.next, dite_eq_right (by simp; omega)]

def Runs (s : RenderStep) (cost : Nat) (word : String) : Prop :=
  ∀ (r : StringRendering) (stack : alloc.vec.Vec RenderStep), stack.val = r.pending.val ++ [s] →
    r.text.utf8ByteSize ≤ 65536 → r.pending.val.length + cost ≤ r.text.utf8ByteSize →
    render_string_loop ⟨stack, r.text, r.span⟩ = after r.pending r.span r.text word

theorem leaf (lib : Library) {s : RenderStep} {y : String} {cost : Nat}
    (step : ∀ r : StringRendering, Valid r → Emitted r s y r.pending) :
    Runs s cost y := by
  intro r stack top small space
  exact popped lib r s r.pending stack top y (step r ⟨small, by omega⟩)

theorem descend (lib : Library) {s next : RenderStep} {x y : String}
    (start : 1 ≤ x.utf8ByteSize)
    (step : ∀ r : StringRendering, Valid r →
      ∃ v : alloc.vec.Vec RenderStep, v.val = r.pending.val ++ [next] ∧ Emitted r s x v)
    (tail : Runs next 1 y) : Runs s 0 (x ++ y) := by
  intro r stack top small space
  obtain ⟨v, eq, run⟩ := step r ⟨small, space⟩
  rw [popped lib r s v stack top x run]
  apply follow
  intro h
  exact tail ⟨r.pending, r.text ++ x, r.span⟩ v eq h (by
    simp only [String.utf8ByteSize_append]; omega)

def Adds (r : StringRendering) (s : RenderStep) (x : String)
    (next : RenderStep) (child : Value) : Prop :=
  ∃ a b : alloc.vec.Vec RenderStep, a.val = r.pending.val ++ [next] ∧ b.val = a.val ++ [.Value child] ∧
    Emitted r s x b

theorem visit (lib : Library) {s next : RenderStep} {child : Value} {x y z : String}
    (step : ∀ r, Valid r → Adds r s x next child)
    (item : Runs (.Value child) 0 y) (tail : Runs next 1 z) :
    Runs s 1 (x ++ (y ++ z)) := by
  intro r stack top small space
  obtain ⟨a, b, ea, eb, run⟩ := step r ⟨small, by omega⟩
  rw [popped lib r s b stack top x run]
  apply follow
  intro h
  rw [item ⟨a, r.text ++ x, r.span⟩ b eb h (by
    simp only [ea, List.length_append, List.length_cons, List.length_nil, String.utf8ByteSize_append]
    omega)]
  apply follow
  intro h'
  exact tail ⟨r.pending, (r.text ++ x) ++ y, r.span⟩ a ea h' (by
    simp only [String.utf8ByteSize_append]; omega)

theorem push (r : StringRendering) (t : RenderStep) (h : Valid r) :
    ∃ v : alloc.vec.Vec RenderStep, alloc.vec.Vec.push r.pending t = .ok v ∧ v.val = r.pending.val ++ [t] := by
  have room := h.2.trans h.1
  obtain ⟨v, run, eq⟩ := DivisionProof.checked (alloc.vec.Vec.push_spec r.pending t (by scalar_tac))
  exact ⟨v, run, by simpa using eq⟩

theorem pushPair (r : StringRendering) (next : RenderStep) (child : Value) (h : Valid r) :
    ∃ a b : alloc.vec.Vec RenderStep, a.val = r.pending.val ++ [next] ∧ b.val = a.val ++ [.Value child] ∧
      alloc.vec.Vec.push r.pending next = .ok a ∧ alloc.vec.Vec.push a (.Value child) = .ok b := by
  obtain ⟨a, first, eq⟩ := push r next h
  have room := h.2.trans h.1
  have fits : a.val.length < Usize.max := by
    rw [eq, List.length_append]
    change r.pending.val.length + 1 < Usize.max
    scalar_tac
  obtain ⟨b, second, entries⟩ := DivisionProof.checked (alloc.vec.Vec.push_spec a (.Value child) fits)
  exact ⟨a, b, eq, by simpa using entries, first, second⟩

end
end Feelite.RenderFrames
