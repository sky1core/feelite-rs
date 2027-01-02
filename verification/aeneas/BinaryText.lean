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

theorem total (m n : Usize) :
    (core.num.Usize.saturating_add m n).val = min Usize.max (m.val + n.val) := by
  change min (UScalar.max .Usize) (m.val + n.val) % 2 ^ UScalarTy.Usize.numBits = _
  have below : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalar.max_def]
    exact Nat.sub_lt (by positivity) (by decide)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_left _ _) below)]
  rw [show UScalar.max .Usize = Usize.max by scalar_tac]

def unitCount (items bytes : Usize) : Nat :=
  if items.val = Usize.max ∨ bytes.val = Usize.max then Usize.max else items.val / 64 + bytes.val / 256

theorem data_units (items bytes : Usize) :
    ∃ u, eval.data_units items bytes = .ok u ∧ u.val = unitCount items bytes := by
  have maxValue : core.num.Usize.MAX.val = Usize.max := rfl
  by_cases itemsFull : items.val = Usize.max
  · have maxItems : items = core.num.Usize.MAX := UScalar.eq_of_val_eq itemsFull
    exact ⟨core.num.Usize.MAX, by simp [eval.data_units, maxItems], by simp [unitCount, itemsFull, maxValue]⟩
  · have maxItems : items ≠ core.num.Usize.MAX := fun h => itemsFull (congrArg UScalar.val h)
    by_cases bytesFull : bytes.val = Usize.max
    · have maxBytes : bytes = core.num.Usize.MAX := UScalar.eq_of_val_eq bytesFull
      exact ⟨core.num.Usize.MAX, by simp [eval.data_units, maxItems, maxBytes], by simp [unitCount, bytesFull, maxValue]⟩
    · have maxBytes : bytes ≠ core.num.Usize.MAX := fun h => bytesFull (congrArg UScalar.val h)
      obtain ⟨a, left, itemsVal⟩ := UScalar.div_spec items (y := 64#usize) (by scalar_tac)
      obtain ⟨b, right, bytesVal⟩ := UScalar.div_spec bytes (y := 256#usize) (by scalar_tac)
      have unitsFit : a.val + b.val ≤ Usize.max := by scalar_tac
      have added := Usize.add_spec (x := a) (y := b) unitsFit
      cases sum : (a + b : Result Usize) with
      | ret u =>
        have value := (WP.spec_ok u).1 (sum ▸ added)
        refine ⟨u, by simp [eval.data_units, maxItems, maxBytes, left, right, sum], ?_⟩
        rw [unitCount, ite_eq_right (not_or.mpr ⟨itemsFull, bytesFull⟩), value, itemsVal, bytesVal]
        rfl
      | vis _ _ => simp only [sum, WP.spec_vis] at added
      | div => simp only [sum, WP.spec_div] at added

theorem units (len : Usize) :
    ∃ u, eval.data_units 0#usize len = .ok u := by
  obtain ⟨u, cost, _⟩ := data_units 0#usize len
  exact ⟨u, cost⟩

def overflow (span : Span) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "+",
    toStr "evaluation memory limit exceeded", none, toStr ""⟩

noncomputable abbrev convertDiagnostic :=
  eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from

theorem converted (d : feelite.diagnostic.Diagnostic) :
    convertDiagnostic d = .ok (.Failure d) := by
  rfl

noncomputable def run (s : Evaluation) (span : Span) (a b : Arc Str) :=
  eval.operate_binary s span .Plus (.String a) (.String b)

abbrev appendCapacity (s : Evaluation) : Usize :=
  core.cmp.impls.OrdUsize.min s.memory_remaining (IScalar.hcast .Usize core.num.Isize.MAX)

private theorem append_capacity_lt (s : Evaluation) : (appendCapacity s).val < Usize.max := by
  have val : core.num.Isize.MAX.val = Isize.max := Isize.ofInt_val_eq _
  rw [appendCapacity, core.cmp.impls.OrdUsize.min_val]
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [IScalar.hcast_val_eq, val]
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [Isize.max, Isize.numBits, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

noncomputable def append (t : Evaluation) (span : Span) (a b : Arc Str)
    (len : Usize) : Result Packet := do
  if len > appendCapacity t then .ok (.Err (.Failure (overflow span)), t)
  else
    let buffer ← alloc.string.String.with_capacity len
    let first ← alloc.string.String.push_str buffer a.val
    let joined ← alloc.string.String.push_str first b.val
    let bytes ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref joined
    eval.state.Evaluation.string t span (toStr "+") bytes

theorem dispatch (s : Evaluation) (span : Span) {a b : Arc Str} {m n : Usize}
    (left : Read a m) (right : Read b n) (text : Text) :
    run s span a b = (do
      let len := core.num.Usize.saturating_add m n
      let u ← eval.data_units 0#usize len
      let (result, t) ← PowerBudgetExtract.eval.account_data s span (toStr "+") u
      match result with
      | .Ok _ => append t span a b len
      | .Err f =>
        let reason ← convert f
        .ok (.Err reason, t)) := by
  have plus : BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq .Plus .Plus =
      .ok true := by
    simp [BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq, read_discriminant,
      OperandCall.«syntax».ast.Op.read_discriminant]
  simp only [run, eval.operate_binary, OperandCall.«syntax».ast.Op.text, plus,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false, ite_true,
    left.view, left.len, right.view, right.len, lift]
  apply congrArg
  funext units
  apply congrArg
  funext pair
  rcases pair with ⟨(_ | failure), state⟩
  · simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, append,
      eval.state.Evaluation.impl.memory_remaining, appendCapacity, Std.bind_ok]
    split
    · simp only [eval.state.memory_diagnostic, make text, Std.bind_ok,
        PowerBudgetExtract.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
        text.2.1, converted, overflow]
    · rfl
  · simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      convert, Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok]

structure Writes (a b : Arc Str) (len : Usize) (first joined : String) (bytes : Str) : Prop where
  reserve : alloc.string.String.with_capacity len = .ok ""
  firstWrite : alloc.string.String.push_str "" a.val = .ok first
  secondWrite : alloc.string.String.push_str first b.val = .ok joined
  borrow : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref joined = .ok bytes
  contents : bytes.val = a.val.val ++ b.val.val
  share : alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from bytes = .ok ⟨bytes⟩
  len : core.str.Str.len bytes = .ok len
  debit : ∀ (v : Usize) args, PowerBudgetExtract.core.option.Option.ok_or_else
    eval.state.Evaluation.spend_memory.closure.Insts.CoreOpsFunctionFnOnceTupleDiagnostic
    (some v) args = .ok (.Ok v)

theorem joined (t : Evaluation) (span : Span) {a b : Arc Str} {first output : String} {bytes : Str} {len : Usize}
    (writes : Writes a b len first output bytes) (fits : len.val ≤ (appendCapacity t).val) :
    ∃ left : Usize, left.val = t.memory_remaining.val - len.val ∧
      append t span a b len = .ok (.Ok (.String ⟨bytes⟩), {t with memory_remaining := left}) := by
  have enough : len.val ≤ t.memory_remaining.val := by
    rw [appendCapacity, core.cmp.impls.OrdUsize.min_val] at fits
    exact fits.trans (min_le_left _ _)
  obtain ⟨left, sub, val, _⟩ := DivisionProof.checked (Usize.sub_spec (x := t.memory_remaining) (y := len) enough)
  have checked : t.memory_remaining.checked_sub len = some left := by
    unfold Usize.checked_sub core.num.checked_sub_UScalar
    rw [sub]
    rfl
  have debit := writes.debit left (span, toStr "+")
  refine ⟨left, val, ?_⟩
  simp only [append, ite_eq_right (show ¬ appendCapacity t < len from not_lt_of_ge fits),
    writes.reserve, writes.firstWrite, writes.secondWrite, writes.borrow, writes.len, writes.share,
    eval.state.Evaluation.string, eval.state.Evaluation.spend_memory, lift, checked, debit,
    core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, Std.bind_ok, core.convert.IntoFrom.into]

theorem byte_count (x : String) (hx : x.toByteArray.size ≤ U32.max) :
    (toStr x hx).val.length = x.utf8ByteSize := by
  simp [toStr, Slice.from_val, ByteArray.length_toList]

theorem oversized (t : Evaluation) (span : Span) (a b : Arc Str) (len : Usize)
    (large : (appendCapacity t).val < len.val) :
    append t span a b len = .ok (.Err (.Failure (overflow span)), t) := by
  exact ite_eq_left (show appendCapacity t < len from large)

theorem accounted (s : Evaluation) (span : Span) {a b : Arc Str} {m n : Usize}
    (left : Read a m) (right : Read b n) (text : Text)
    (opt : OptionResult) (stop : Bool)
    (test : ∀ u, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u →
      u ≠ 0#usize → Checked s stop) :
    ∃ u : Usize, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u ∧
      match spend stop s.operations u with
      | .inl rest => run s span a b =
          append {s with operations := rest} span a b (core.num.Usize.saturating_add m n)
      | .inr e => ∃ f, run s span a b = .ok (.Err f, s) ∧
          reports span (toStr "+") (.Err f) (ended e) := by
  obtain ⟨u, cost⟩ := units (core.num.Usize.saturating_add m n)
  refine ⟨u, cost, ?_⟩
  have debit := charge text opt s span (toStr "+") u stop (test u cost)
  have output := dispatch s span left right text
  cases spent : spend stop s.operations u with
  | inr e =>
    simp only [spent] at debit
    obtain ⟨f, error, stopped, converted, message⟩ := debit
    refine ⟨error, ?_, message⟩
    simp only [output, cost, stopped, Std.uncurry_apply_pair, converted, Std.bind_ok]
  | inl rest =>
    simp only [spent] at debit
    simp only [output, cost, debit, Std.uncurry_apply_pair, Std.bind_ok]

theorem correct (s : Evaluation) (span : Span) {a b : Arc Str} {m n : Usize}
    (left : Read a m) (right : Read b n) (text : Text)
    (opt : OptionResult) (stop : Bool)
    (test : ∀ u, eval.data_units 0#usize (core.num.Usize.saturating_add m n) = .ok u →
      u ≠ 0#usize → Checked s stop) :
    let result := run s span a b
    let len := core.num.Usize.saturating_add m n
    let size := a.val.val.length + b.val.val.length
    ∃ u : Usize, eval.data_units 0#usize len = .ok u ∧
      match spend stop s.operations u with
      | .inl rest =>
        let t := {s with operations := rest}
        if size ≤ (appendCapacity t).val then
          (∃ first output bytes, Writes a b len first output bytes) →
            ∃ bytes remaining, bytes.val = a.val.val ++ b.val.val ∧
              remaining.val = s.memory_remaining.val - size ∧
              result = .ok (.Ok (.String ⟨bytes⟩), {t with memory_remaining := remaining})
        else result = .ok (.Err (.Failure (overflow span)), t)
      | .inr e => ∃ f, result = .ok (.Err f, s) ∧
          reports span (toStr "+") (.Err f) (ended e) := by
  dsimp only
  have count : m.val + n.val = a.val.val.length + b.val.val.length := by rw [left.count, right.count]
  obtain ⟨u, cost, result⟩ := accounted s span left right text opt stop test
  refine ⟨u, cost, ?_⟩
  cases spent : spend stop s.operations u with
  | inl rest =>
    simp only [spent] at result ⊢
    let t := {s with operations := rest}
    have cap := append_capacity_lt t
    by_cases fits : a.val.val.length + b.val.val.length ≤ (appendCapacity t).val
    · rw [ite_eq_left fits]
      rintro ⟨first, output, bytes, writes⟩
      have len : (core.num.Usize.saturating_add m n).val = a.val.val.length + b.val.val.length := by
        rw [total]
        exact (congrArg (min Usize.max) count).trans (min_eq_right (fits.trans cap.le))
      obtain ⟨remaining, value, run⟩ := joined t span writes (by rwa [len])
      exact ⟨bytes, remaining, writes.contents, by rwa [len] at value, result.trans run⟩
    · rw [ite_eq_right fits]
      have large : (appendCapacity t).val < (core.num.Usize.saturating_add m n).val := by
        rw [total]
        exact lt_min cap (count.symm ▸ Nat.lt_of_not_ge fits)
      exact result.trans (oversized t span a b _ large)
  | inr e => simpa only [spent] using result

end Feelite.BinaryText

#print axioms Feelite.BinaryText.total
#print axioms Feelite.BinaryText.data_units
#print axioms Feelite.BinaryText.units
#print axioms Feelite.BinaryText.converted
#print axioms Feelite.BinaryText.dispatch
#print axioms Feelite.BinaryText.joined
#print axioms Feelite.BinaryText.byte_count
#print axioms Feelite.BinaryText.oversized
#print axioms Feelite.BinaryText.accounted
#print axioms Feelite.BinaryText.correct
