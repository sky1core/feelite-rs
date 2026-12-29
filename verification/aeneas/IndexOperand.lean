import LinearIndex
import IntegerProjection
import PowerDiagnostics
import ExactDecimalRefFinalStatementTypes
import CoreWorld.DivisionWordSearch
import NumberStorageProof
import DivisionProof

namespace Feelite.IndexOperand

open Aeneas Aeneas.Std
open BoundarySpec (Number Span Outcome)
open OperandCall.value (Value Collection)
open OutcomeCall.«syntax».ast (Expr)
open PowerDiagnostics (Text)
open LinearIndexExtract.eval.source_eval (finish_filter_index)
open feelite.Feelite
open BoundaryCallerPremises
open RestatementView (stored operand IsNarrow WideReads CloneReturns WideCopyValue Run)
open private make from PowerDiagnostics

noncomputable section

def Backing : Prop :=
  ∀ xs : Collection Value,
    BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global xs.rows =
      .ok xs.rows.val

def rows (xs : Collection Value) : Slice Value := alloc.vec.Vec.deref xs.rows.val.rows

theorem view (h : Backing) (xs : Collection Value) :
    StackExtract.value.Collection.as_slice xs = .ok (rows xs) := by
  simp only [StackExtract.value.Collection.as_slice, h xs, Std.bind_ok, rows]

theorem cell (xs : Slice Value) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Value) xs i = .ok xs.val[i.val]? := by
  rfl

theorem distance (len d : Usize) :
    if d.val ≤ len.val then ∃ i, len.checked_sub d = some i ∧ i.val = len.val - d.val
    else len.checked_sub d = none := by
  unfold Usize.checked_sub core.num.checked_sub_UScalar
  split
  · next h =>
    obtain ⟨i, run, eq⟩ := DivisionProof.checked (Usize.sub_spec (x := len) (y := d) h)
    rw [run]
    exact ⟨i, rfl, eq.1⟩
  · next h =>
    simp only [HSub.hSub, UScalar.sub, ite_eq_left (Nat.lt_of_not_ge h)]
    rfl

def Converts (n : ℕ) (call : Result (core.result.Result Usize core.num.error.TryFromIntError)) : Prop :=
  (n ≤ Usize.max → ∃ v : Usize, call = .ok (.Ok v) ∧ v.val = n) ∧
  (Usize.max < n → ∃ err, call = .ok (.Err err))

structure Library : Prop where
  shared : ∀ {T : Type} (a : OperandCall.alloc.rcs.arc.Arc T),
    StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      StackExtract.Global.Insts.CoreAllocAllocatorClone a = .ok a
  backing : Backing
  result : OkPremise extractedOk
  absolute : UnsignedAbsPremise feelite.core.num.I64.unsigned_abs
  positive : ∀ i : I64, 0 ≤ i.val →
    Converts i.val.toNat (StackExtract.Usize.Insts.CoreConvertTryFromI64TryFromIntError.try_from i)
  natural : ∀ i : U64,
    Converts i.val (StackExtract.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from i)

abbrev fromEnd :=
  finish_filter_index.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize

abbrev atIndex :=
  finish_filter_index.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared2Value

abbrev clone := LinearIndexExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0ValueValue

def lookup (xs : Collection Value) (offset : Option Usize) : Result (Outcome Value) := do
  let x ← StackExtract.core.option.Option.and_then atIndex offset xs
  let v ← feelite.core.option.Option.map_or clone x .Null ()
  .ok (.Ok v)

private def copyAnswer : Outcome Value → Result (Outcome Value)
  | .Err e => .ok (.Err e)
  | .Ok v => Std.bind (LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone v)
      (fun copied => .ok (.Ok copied))

private theorem copyNull : copyAnswer (.Ok .Null) = .ok (.Ok .Null) := by
  simp only [copyAnswer, LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone, Std.bind_ok]

theorem read (lib : Library) (xs : Collection Value) (offset : Option Usize) :
    lookup xs offset =
      copyAnswer (.Ok ((offset.bind fun i => (rows xs).val[i.val]?).getD .Null)) := by
  cases offset with
  | none => simp only [lookup, StackExtract.core.option.Option.and_then, Std.bind_ok,
      feelite.core.option.Option.map_or, Option.bind, Option.getD, copyNull]
  | some i =>
    simp only [lookup, StackExtract.core.option.Option.and_then, atIndex,
      finish_filter_index.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared2Value,
      finish_filter_index.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared2Value.call_once,
      view lib.backing, Std.bind_ok, cell, Option.bind_some]
    cases (rows xs).val[i.val]? with
    | none => simp only [feelite.core.option.Option.map_or, Std.bind_ok, Option.getD, copyNull]
    | some v =>
      simp only [feelite.core.option.Option.map_or, clone,
        LinearIndexExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0ValueValue,
        LinearIndexExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0ValueValue.call_once,
        copyAnswer, Option.getD, Std.bind_ok]

def reverseIndex (xs : Collection Value) (d : Usize) : Result (Outcome Value) := do
  let offset ← StackExtract.core.option.Option.and_then fromEnd (some d) xs
  lookup xs offset

theorem reverse (lib : Library) (xs : Collection Value) (d : Usize) :
    reverseIndex xs d = copyAnswer (.Ok (if d.val ≤ (rows xs).val.length then
      (rows xs).val[(rows xs).val.length - d.val]?.getD .Null else .Null)) := by
  simp only [reverseIndex, StackExtract.core.option.Option.and_then, fromEnd,
    finish_filter_index.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize,
    finish_filter_index.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    view lib.backing, Std.bind_ok, read lib]
  have h := distance (rows xs).len d
  rw [Slice.len_val] at h
  split
  · next le =>
    obtain ⟨i, eq, val⟩ := ite_eq_left le ▸ h
    rw [eq]
    simp [val]
  · next gt =>
    rw [ite_eq_right gt] at h
    rw [h]
    rfl

def select (xs : List Value) (i : ℤ) : Value :=
  if 0 < i then xs[i.toNat - 1]?.getD .Null
  else if i < 0 ∧ i.natAbs ≤ xs.length then xs[xs.length - i.natAbs]?.getD .Null
  else .Null

private theorem ok (lib : Library) (r : core.result.Result Usize core.num.error.TryFromIntError) :
    feelite.core.result.Result.ok r = okModel r := lib.result r

theorem integer (lib : Library) (selector : Expr) (op : Str) (xs : Collection Value)
    (b : Number) (i : I64) (ref : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef)
    (reference : feelite.number.Number.exact_operand_ref b = .ok ref)
    (run : feelite.feelite_decnum.fixed_index.fixed_i64 ref = .ok (.Integer i)) :
    finish_filter_index selector.span op xs (.Number b) =
      copyAnswer (.Ok (select (rows xs).val i.val)) := by
  simp only [finish_filter_index, LinearIndexExtract.number.Number.exact_operand_ref,
    reference, run, Std.bind_ok]
  have bound := (rows xs).property
  by_cases pos : 0 < i.val
  · rw [ite_eq_left (by scalar_tac : i > 0#i64), select, ite_eq_left pos]
    obtain ⟨u, sub, data⟩ := DivisionProof.checked (I64.sub_spec (x := i) (y := 1#i64)
      (by scalar_tac) (by scalar_tac))
    have repr : u.val.toNat = i.val.toNat - 1 := by scalar_tac
    have conv := lib.positive u (by scalar_tac)
    by_cases fits : u.val.toNat ≤ Usize.max
    · obtain ⟨n, cast, eq⟩ := conv.1 fits
      simp only [sub, cast, ok lib, okModel, Std.bind_ok]
      simpa only [lookup, atIndex, clone, Option.bind_some, eq, repr] using read lib xs (some n)
    · obtain ⟨err, cast⟩ := conv.2 (by omega)
      have miss : (rows xs).val[i.val.toNat - 1]? = none := List.getElem?_eq_none (by omega)
      simp only [sub, cast, ok lib, okModel, Std.bind_ok, miss]
      exact read lib xs none
  rw [ite_eq_right (by scalar_tac : ¬ i > 0#i64), select, ite_eq_right pos]
  by_cases neg : i.val < 0
  · rw [ite_eq_left (by scalar_tac : i < 0#i64)]
    obtain ⟨abs, take, size⟩ := lib.absolute i
    have conv := lib.natural abs
    by_cases fits : abs.val ≤ Usize.max
    · obtain ⟨d, cast, eq⟩ := conv.1 fits
      simp only [take, cast, ok lib, okModel, Std.bind_ok, neg, true_and]
      simpa only [reverseIndex, fromEnd, lookup, atIndex, clone, eq, size] using reverse lib xs d
    · obtain ⟨err, cast⟩ := conv.2 (by omega)
      have miss : ¬ (i.val < 0 ∧ i.val.natAbs ≤ (rows xs).val.length) := by omega
      simp only [take, cast, ok lib, okModel, Std.bind_ok, ite_eq_right miss,
        StackExtract.core.option.Option.and_then, feelite.core.option.Option.map_or, copyNull]
  simp only [ite_eq_right (by scalar_tac : ¬ i < 0#i64), neg, false_and, ↓reduceIte, Std.bind_ok]
  exact read lib xs none

def reject (span : Span) (op reason : Str) : feelite.eval.failure.EvaluationFailure :=
  .SubsetStop ⟨span, .Borrowed (toStr "SUBSET_UNSUPPORTED"), op, reason, none, toStr ""⟩

def invalid (selector : Expr) (op : Str) : Outcome Value :=
  .Err (reject selector.span op (toStr "a list index needs an exact integer"))

theorem rejected (text : Text) (expr : Expr) (op : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    LinearIndexExtract.eval.failure.subset_stop expr.span op (toStr msg h) = .ok (reject expr.span op (toStr msg h)) := by
  simp only [LinearIndexExtract.eval.failure.subset_stop, make text, Std.bind_ok,
    LinearIndexExtract.diagnostic.Diagnostic.new, LinearIndexExtract.diagnostic.Diagnostic.at_operation,
    LinearIndexExtract.alloc.string.String.Insts.CoreConvertFromShared0Str, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1, reject]

theorem invalidIndex (text : Text) (selector : Expr) (op : Str) :
    finish_filter_index.closure.Insts.CoreOpsFunctionFnTupleEvaluationFailure.call (selector.span, op) () =
      .ok (reject selector.span op (toStr "a list index needs an exact integer")) := by
  simp only [finish_filter_index.closure.Insts.CoreOpsFunctionFnTupleEvaluationFailure.call,
    Std.uncurry_apply_pair, rejected text]

def answer (selector : Expr) (op : Str) (xs : List Value) : Value → Outcome Value
  | .Number n =>
    let q := RestatementView.value (stored n).1
    if q.den = 1 then
      if IntegerProjection.Within q.num then .Ok (select xs q.num)
      else .Ok .Null
    else invalid selector op
  | _ => invalid selector op

private theorem selection_call (ints : IntegerProjectionPremises.Contracts) (lib : Library) (text : Text)
    (selector : Expr) (op : Str) (xs : Collection Value) (v : Value)
    (reads : match v with | .Number (.Wide _) => WideReads | _ => True) :
    finish_filter_index selector.span op xs v = copyAnswer (answer selector op (rows xs).val v) := by
  cases v <;> simp only [finish_filter_index, invalidIndex text, Std.bind_ok, answer, invalid, copyAnswer]
  case Number n =>
    have access : ¬ IsNarrow n → WideReads := by
      cases n with
      | Narrow n => intro notNarrow; exact (notNarrow trivial).elim
      | Wide p => exact fun _ => reads
    have search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition := by
      intro it start _ i rest found
      exact feelite.Feelite.DivisionWordSearch.premise ints.rPositionHolds it start i rest found
    have reference := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search n access
    obtain ⟨result, ran, correct⟩ := IntegerProjection.project ints n
    obtain ⟨ref, built⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
      (stored n).1.coefficient (stored n).1.exponent (stored n).1.negative
    change operand (stored n).1 = .ok ref at built
    rw [built, bind_tc_ok] at ran
    have read := reference.trans built
    cases result with
    | Integer i =>
      have eq : RestatementView.value (stored n).1 = i.val := correct
      have inBounds : IntegerProjection.Within i.val := by unfold IntegerProjection.Within; scalar_tac
      simpa only [finish_filter_index, eq, Rat.den_intCast, Rat.num_intCast, inBounds, ↓reduceIte,
        invalidIndex text, Std.bind_ok, copyAnswer] using integer lib selector op xs n i ref read ran
    | Fractional =>
      have bad : (RestatementView.value (stored n).1).den ≠ 1 := correct
      simp only [LinearIndexExtract.number.Number.exact_operand_ref, read, ran,
        Std.bind_ok, invalidIndex text, bad, ↓reduceIte, copyAnswer, invalid]
    | Range =>
      obtain ⟨int, large⟩ := correct
      simp only [LinearIndexExtract.number.Number.exact_operand_ref, read, ran,
        Std.bind_ok, StackExtract.core.option.Option.and_then,
        feelite.core.option.Option.map_or, int, large, ↓reduceIte, copyAnswer,
        LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone]

def Checks.selection : Prop :=
  Library → Text → ∀ (selector : Expr) (op : Str) (xs : Collection Value) (v : Value),
    (match v with | .Number (.Wide _) => WideReads | _ => True) →
    let expected := answer selector op (rows xs).val v
    let run := finish_filter_index selector.span op xs v
    match expected with
    | .Ok (.Number (.Wide p)) => WideCopyValue → Run (CloneReturns p) run (· = expected)
    | _ => run = .ok expected

def Checks.selected : Prop :=
  IntegerProjectionPremises.Contracts → Checks.selection

theorem selected : Checks.selected := by
  intro ints lib text selector op xs v reads
  dsimp only
  rw [selection_call ints lib text selector op xs v reads]
  generalize answer selector op (rows xs).val v = expected
  cases expected with
  | Err e => rfl
  | Ok item =>
    cases item <;> simp only [copyAnswer, LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone,
      LinearIndexExtract.value.Collection.Insts.CoreCloneClone.clone,
      LinearIndexExtract.value.FunctionValue.Insts.CoreCloneClone.clone, lib.shared, Std.bind_ok,
      Std.lift, core.clone.impls.CloneBool.clone, core.clone.CloneUnit.clone]
    case Number n =>
      cases n with
      | Narrow n => simp only [LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone,
          LinearIndexExtract.number.Repr.Insts.CoreCloneClone.clone,
          LinearIndexExtract.number.NarrowNumber.Insts.CoreCloneClone.clone, Std.bind_ok]
      | Wide p =>
        simp only [LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone,
          LinearIndexExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
        change WideCopyValue → Run (CloneReturns p)
          (Std.bind (RestatementView.cloneWide p) (fun q => .ok (.Ok (.Number (.Wide q)) : Outcome Value))) _
        intro content
        constructor
        · intro out returned
          obtain ⟨q, cloned, result⟩ := NumberStorageProof.bind_returned returned
          rw [← Result.ok_injective result, content p q cloned]
        · rintro ⟨q, returned⟩
          exact ⟨_, by rw [returned, Std.bind_ok]⟩

def Checks.selectedFromWords : Prop :=
  IntegerBoundary.Calls → Checks.selection

theorem selectedFromWords : Checks.selectedFromWords :=
  fun c => selected (IntegerBoundary.contracts c)

end
end Feelite.IndexOperand
