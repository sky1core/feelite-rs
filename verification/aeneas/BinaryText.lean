import PowerCharge

namespace Feelite.BinaryText

open Aeneas Aeneas.Std BinaryExtract
open BoundarySpec
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OperandCall.alloc.rcs.arc (Arc)
open PowerDiagnostics (Text)
open PowerBinary (Packet charge convert reports)
open PowerAccountSpend (Checked OptionResult)
open RoundedPowerDriver (spend)
open PowerOperation (ended)
open private make from PowerDiagnostics

structure Read (a : Arc Str) (n : Usize) : Prop where
  view : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val
  len : core.str.Str.len a.val = .ok n
  count : n.val = a.val.val.length

theorem room :
    ∃ k, limits.MAX_VALUE_STRING_BYTES = .ok k ∧ k.val < Usize.max := by
  have bits : (10 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have spec := UScalar.ShiftLeft_IScalar_spec 64#usize 10#i32 (UScalar.size .Usize)
    (by decide) bits rfl
  unfold limits.MAX_VALUE_STRING_BYTES
  generalize 64#usize <<< 10#i32 = answer at spec ⊢
  cases answer with
  | ret k =>
    have value := ((WP.spec_ok k).1 spec).1
    change k.val = (64 * (2 : ℕ)^10) % UScalar.size .Usize at value
    exact ⟨k, rfl, value.trans_lt ((Nat.mod_le _ _).trans_lt (by scalar_tac))⟩
  | vis _ _ => simp only [WP.spec_vis] at spec
  | div => simp only [WP.spec_div] at spec

theorem total (m n : Usize) :
    (core.num.Usize.saturating_add m n).val = min Usize.max (m.val + n.val) := by
  change min (UScalar.max .Usize) (m.val + n.val) % 2 ^ UScalarTy.Usize.numBits = _
  have below : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalar.max_def]
    exact Nat.sub_lt (by positivity) (by decide)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_left _ _) below)]
  rw [show UScalar.max .Usize = Usize.max by scalar_tac]

theorem units (len : Usize) :
    ∃ u, eval.data_units 0#usize len = .ok u := by
  obtain ⟨a, left, low⟩ := UScalar.div_spec 0#usize (y := 64#usize) (by scalar_tac)
  obtain ⟨b, right, _⟩ := UScalar.div_spec len (y := 256#usize) (by scalar_tac)
  have low' : a.val = 0 := low
  have sum := UScalar.add_spec (x := a) (y := b) (by scalar_tac)
  simp only [eval.data_units, left, right, Std.bind_ok]
  generalize a + b = answer at sum ⊢
  cases answer with
  | ret u => exact ⟨u, rfl⟩
  | vis _ _ => simp only [WP.spec_vis] at sum
  | div => simp only [WP.spec_div] at sum

def overflow (span : Span) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "+",
    toStr "concatenated string bytes", none, toStr ""⟩

noncomputable abbrev convertDiagnostic :=
  eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from

theorem converted (d : feelite.diagnostic.Diagnostic) :
    convertDiagnostic d = .ok (.Failure d) := by
  rfl

noncomputable def run (s : Evaluation) (span : Span) (a b : Arc Str) :=
  eval.operate_binary s span .Plus (.String a) (.String b)

noncomputable def append (s : Evaluation) (span : Span) (a b : Arc Str)
    (len : Usize) : Result Packet := do
  let u ← eval.data_units 0#usize len
  let (result, t) ← PowerBudgetExtract.eval.account_data s span (toStr "+") u
  match result with
  | .Ok _ =>
    let v ← eval.join_text a.val b.val len
    .ok (.Ok v, t)
  | .Err f =>
    let reason ← convert f
    .ok (.Err reason, t)

theorem dispatch (s : Evaluation) (span : Span) {a b : Arc Str} {m n : Usize}
    (left : Read a m) (right : Read b n) (text : Text)
    {cap : Usize} (limit : limits.MAX_VALUE_STRING_BYTES = .ok cap) :
    run s span a b =
      (if cap.val < min Usize.max (m.val + n.val) then .ok (.Err (.Failure (overflow span)), s)
       else append s span a b (core.num.Usize.saturating_add m n)) := by
  have plus : BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq .Plus .Plus =
      .ok true := by
    simp [BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq, read_discriminant,
      OperandCall.«syntax».ast.Op.read_discriminant]
  simp only [run, eval.operate_binary, OperandCall.«syntax».ast.Op.text, plus,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false, ite_true,
    left.view, left.len, right.view, right.len, lift, limit]
  rw [← total]
  split
  · rename_i h
    rw [ite_eq_left (show cap.val < (core.num.Usize.saturating_add m n).val from h)]
    have cast := converted (overflow span)
    unfold convertDiagnostic overflow at cast
    simp only [make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
      core.convert.IntoFrom.into, text.2.1, cast, overflow]
  · rename_i h
    rw [ite_eq_right (show ¬ cap.val < (core.num.Usize.saturating_add m n).val from h)]
    unfold append
    apply congrArg
    funext units
    apply congrArg
    funext pair
    rcases pair with ⟨(_ | failure), state⟩ <;>
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        convert, Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok]

structure Writes (x y : String) (hx : x.toByteArray.size ≤ U32.max)
    (hy : y.toByteArray.size ≤ U32.max) (hxy : (x ++ y).toByteArray.size ≤ U32.max)
    (len : Usize) : Prop where
  reserve : alloc.string.String.with_capacity len = .ok ""
  first : alloc.string.String.push_str "" (toStr x hx) = .ok x
  second : alloc.string.String.push_str x (toStr y hy) = .ok (x ++ y)
  share : alloc.rcs.arc.ArcStr.Insts.CoreConvertFromString.from (x ++ y) =
    .ok ⟨toStr (x ++ y) hxy⟩

theorem joined {x y : String} {hx hy hxy} {len : Usize}
    (writes : Writes x y hx hy hxy len) :
    eval.join_text (toStr x hx) (toStr y hy) len =
      .ok (.String ⟨toStr (x ++ y) hxy⟩) := by
  simp only [eval.join_text, core.convert.IntoFrom.into, writes.reserve, writes.first,
    writes.second, writes.share, Std.bind_ok]

theorem byte_count (x : String) (hx : x.toByteArray.size ≤ U32.max) :
    (toStr x hx).val.length = x.utf8ByteSize := by
  simp [toStr, Slice.from_val, ByteArray.length_toList]

theorem oversized (s : Evaluation) (span : Span) {a b : Arc Str} {m n : Usize}
    (left : Read a m) (right : Read b n) (text : Text)
    {cap : Usize} (limit : limits.MAX_VALUE_STRING_BYTES = .ok cap)
    (large : cap.val < a.val.val.length + b.val.val.length) :
    run s span a b = .ok (.Err (.Failure (overflow span)), s) := by
  obtain ⟨k, exactCap, finite⟩ := room
  rw [limit] at exactCap
  cases Result.ok_injective exactCap
  rw [dispatch s span left right text limit, left.count, right.count,
    ite_eq_left (lt_min finite large)]

theorem accounted (s : Evaluation) (span : Span) {a b : Arc Str} {m n : Usize}
    (left : Read a m) (right : Read b n) (text : Text)
    {cap : Usize} (limit : limits.MAX_VALUE_STRING_BYTES = .ok cap)
    (fits : m.val + n.val ≤ cap.val)
    (opt : OptionResult) (stop : Bool)
    (test : ∀ u, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u →
      u ≠ 0#usize → Checked s stop) :
    ∃ u : Usize, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u ∧
      match spend stop s.operations u with
      | .inl rest => run s span a b = (do
          let v ← eval.join_text a.val b.val (core.num.Usize.saturating_add m n)
          .ok (.Ok v, {s with operations := rest}))
      | .inr e => ∃ f, run s span a b = .ok (.Err f, s) ∧
          reports span (toStr "+") (.Err f) (ended e) := by
  have bound : m.val + n.val ≤ Usize.max := by
    exact fits.trans (by scalar_tac)
  obtain ⟨u, cost⟩ := units (core.num.Usize.saturating_add m n)
  refine ⟨u, cost, ?_⟩
  have check := test u cost
  have debit := charge text opt s span (toStr "+") u stop check
  have output := dispatch s span left right text limit
  rw [min_eq_right bound, ite_eq_right (not_lt.mpr fits)] at output
  cases spent : spend stop s.operations u with
  | inr e =>
    simp only [spent] at debit
    obtain ⟨f, error, stopped, converted, message⟩ := debit
    refine ⟨error, ?_, message⟩
    simp only [output, append, cost, stopped, Std.uncurry_apply_pair, converted, Std.bind_ok]
  | inl rest =>
    simp only [spent] at debit
    simp only [output, append, cost, debit, Std.uncurry_apply_pair, Std.bind_ok]

theorem correct (s : Evaluation) (span : Span) {m n : Usize} {x y : String}
    {hx hy hxy}
    (left : Read ⟨toStr x hx⟩ m) (right : Read ⟨toStr y hy⟩ n)
    (text : Text) {cap : Usize} (limit : limits.MAX_VALUE_STRING_BYTES = .ok cap)
    (fits : (x ++ y).utf8ByteSize ≤ cap.val)
    (opt : OptionResult) (stop : Bool)
    (test : ∀ u, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u →
      u ≠ 0#usize → Checked s stop)
    (writes : Writes x y hx hy hxy (core.num.Usize.saturating_add m n)) :
    let result := run s span ⟨toStr x hx⟩ ⟨toStr y hy⟩
    ∃ u : Usize, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u ∧
      match spend stop s.operations u with
      | .inl rest => result =
          .ok (.Ok (.String ⟨toStr (x ++ y) hxy⟩), {s with operations := rest})
      | .inr e => ∃ f, result = .ok (.Err f, s) ∧
          reports span (toStr "+") (.Err f) (ended e) := by
  have bytes : m.val + n.val = (x ++ y).utf8ByteSize := by
    rw [left.count, right.count, String.utf8ByteSize_append]
    exact congrArg₂ Nat.add (byte_count x hx) (byte_count y hy)
  rw [← bytes] at fits
  obtain ⟨u, cost, result⟩ := accounted s span left right text limit fits opt stop test
  refine ⟨u, cost, ?_⟩
  cases spent : spend stop s.operations u
  · simp only [spent, joined writes, Std.bind_ok] at result
    exact result
  · simpa only [spent] using result

end Feelite.BinaryText

#print axioms Feelite.BinaryText.room
#print axioms Feelite.BinaryText.total
#print axioms Feelite.BinaryText.units
#print axioms Feelite.BinaryText.converted
#print axioms Feelite.BinaryText.dispatch
#print axioms Feelite.BinaryText.joined
#print axioms Feelite.BinaryText.byte_count
#print axioms Feelite.BinaryText.oversized
#print axioms Feelite.BinaryText.accounted
#print axioms Feelite.BinaryText.correct
