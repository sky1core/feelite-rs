import ExtremumChoice
import RankDispatch
import MedianOrder
import ExactStack
import BoundaryFinalStatementTypes
import ContextKeys
import ExactDecimalRefFinalStatementTypes

namespace Feelite.ExtremaBoundary

open Aeneas Aeneas.Std Result
open BoundarySpec (Number value Span)
open OutcomeCall.«syntax».names (Extremum)
open OperandCall.value (Value)
open StackExtract.eval.builtin_aggregate (evaluate number_extremum number_extremum_next
  string_extremum string_extremum_next)
open SumReader (Projection FilterOf start reader adapter)
open RestatementView (IsNarrow WideReads WideCopyValue CloneReturns Run stored)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open NumberCompareTarget (coefficientValue)
open private scaled scaled_order from MedianOrder
open ExtremumChoice (improves choose First Step selection)

noncomputable section

def OrderingEq : Prop :=
  ∀ a b, feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (a == b)

private theorem actual (eq : OrderingEq) (d : Extremum) (o : Ordering) :
    StackExtract.eval.builtin_aggregate.Extremum.improves d o = .ok (improves d o) := by
  cases d <;> apply eq

private def OperandMatches (n : Number) (operand : ExactDecimalRef) : Prop :=
  let stored := (RestatementView.stored n).1
  operand.exponent = stored.exponent ∧ operand.negative = stored.negative ∧
    operand.coefficient.val.length ≤ 4 ∧
    coefficientValue operand.coefficient.val = coefficientValue stored.coefficient.val ∧
    (operand.coefficient.val.length = 0 ↔ coefficientValue stored.coefficient.val = 0)

private theorem numberOperand (cmp : NumberMagnitude.Contracts) (n : Number)
    (reads : IsNarrow n ∨ WideReads) :
    ∃ operand, feelite.number.Number.exact_operand_ref n = .ok operand ∧ OperandMatches n operand := by
  let d := (stored n).1
  have width : d.coefficient.to_slice.val.length ≤ 4 := by
    rw [Array.val_to_slice, d.coefficient.property]
    decide
  obtain ⟨operand, call, exponent, sign, len, coefficient, zero⟩ :=
    NumberParts.operand_of_words cmp d.coefficient.to_slice d.exponent d.negative width
  refine ⟨operand, ?_, exponent, sign, len.trans width, ?_, ?_⟩
  · rw [ExactDecimalRefFinalStatementTypes.exactOperandRef_holds cmp.rPosition n
      (fun non => reads.resolve_left non)]
    simpa only [RestatementView.operand, ExactDecimalRef.from_wide, lift, Std.bind_ok] using call
  · simpa only [Array.val_to_slice] using coefficient
  · simpa only [Array.val_to_slice] using zero

private theorem operandOrder (cmp : NumberMagnitude.Contracts) (x y : Number)
    (a b : ExactDecimalRef) (aMatches : OperandMatches x a) (bMatches : OperandMatches y b) :
    ∃ i, feelite.feelite_decnum.fixed_compare.exact_decimal_order a b = .ok i ∧
      core.cmp.impls.OrdI8.cmp i 0#i8 = compare (value (stored x)) (value (stored y)) := by
  obtain ⟨ae, an, aw, av, az⟩ := aMatches
  obtain ⟨be, bn, bw, bv, bz⟩ := bMatches
  obtain ⟨i, order, result⟩ := NumberMagnitude.exact_order cmp a b aw bw
    (az.trans (by rw [av])) (bz.trans (by rw [bv]))
  refine ⟨i, order, ?_⟩
  rw [av, ae, an, bv, be, bn, NumberParts.comparisonSign_expected] at result
  let x' := (stored x).1
  let y' := (stored y).1
  let e := min x'.exponent.val y'.exponent.val
  change compare i.val 0 = compare (PublicClassificationSpec.valueOf x') (PublicClassificationSpec.valueOf y')
  rw [← BoundaryFinalStatementTypes.storage_value_eq, ← BoundaryFinalStatementTypes.storage_value_eq,
    result, scaled x' e (min_le_left ..), scaled y' e (min_le_right ..)]
  exact scaled_order _ _ _ (zpow_pos (by norm_num : (0 : ℚ) < 10) e)

private theorem numericLoop (eq : OrderingEq) (cmp : NumberMagnitude.Contracts) (d : Extremum)
    (xs : List Number) (src : SumReader.Filtered)
    (yields : IteratorItems.Yields (reader adapter) src xs)
    (reads : ∀ x ∈ xs, IsNarrow x ∨ WideReads) (best : Number) (cached : ExactDecimalRef)
    (matched : OperandMatches best cached) :
    number_extremum_next d best cached src =
      .ok (xs.foldl (choose d (value ∘ stored)) best) := by
  induction xs generalizing best cached src with
  | nil =>
    obtain ⟨next, read⟩ := yields
    unfold number_extremum_next
    change StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter Value) adapter src = .ok (none, next) at read
    rw [read, Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  | cons x xs ih =>
    obtain ⟨next, read, rest⟩ := yields
    obtain ⟨operand, call, good⟩ := numberOperand cmp x (reads x (by simp))
    obtain ⟨i, compared, ordered⟩ := operandOrder cmp x best operand cached good matched
    change StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter Value) adapter src = .ok (some x, next) at read
    unfold number_extremum_next
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, call, compared, lift, ordered, actual eq,
      choose, Function.comp_apply, List.foldl_cons]
    have tail : ∀ n ∈ xs, IsNarrow n ∨ WideReads :=
      fun n h => reads n (List.mem_cons_of_mem _ h)
    split
    · simpa only [Std.bind_ok, Std.uncurry_apply_pair] using ih next rest tail x operand good
    · simpa only [Std.bind_ok, Std.uncurry_apply_pair] using ih next rest tail best cached matched

abbrev Arc := OperandCall.alloc.rcs.arc.Arc Str

def bytes (s : Str) : List Nat := s.val.map UScalar.val

private theorem byteOrder (xs ys : List UInt8) :
    compare (xs.map UInt8.toNat) (ys.map UInt8.toNat) = compare xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, List.compare_cons_cons, ih]
      have h : compare x.toNat y.toNat = compare x y := by
        change compareOfLessAndEq x.toNat y.toNat = compareOfLessAndEq x y
        simp only [compareOfLessAndEq, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
      rw [h]

private theorem lex_lt (xs ys : List Nat) : compare xs ys = .lt ↔ xs < ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.compare_cons_cons, List.cons_lt_cons_iff]
      rcases lt_trichotomy x y with lt | eq | gt
      · rw [compare_lt_iff_lt.mpr lt]
        simp [Ordering.then, lt]
      · subst y
        simp [Ordering.then, ih]
      · rw [compare_gt_iff_gt.mpr gt]
        simp [Ordering.then, not_lt_of_ge gt.le, gt.ne']

private theorem lex_order (xs ys : List Nat) :
    compare xs ys = @compare (List Nat) (inferInstance : LinearOrder (List Nat)).toOrd xs ys := by
  rcases lt_trichotomy xs ys with lt | eq | gt
  · rw [(lex_lt xs ys).mpr lt]
    exact (compare_lt_iff_lt.mpr lt).symm
  · subst ys
    simp
  · have h := (lex_lt ys xs).mpr gt
    have s := Std.OrientedOrd.eq_swap (a := xs) (b := ys)
    rw [s, h]
    exact (compare_gt_iff_gt.mpr gt).symm

def Checks.scalar : Prop :=
  ∀ (x y : String) (hx : x.toByteArray.size ≤ U32.max) (hy : y.toByteArray.size ≤ U32.max),
    @compare (List Nat) (inferInstance : LinearOrder (List Nat)).toOrd
      (bytes (toStr x hx)) (bytes (toStr y hy)) = compare x.toList y.toList

theorem scalar : Checks.scalar := by
  intro x y hx hy
  rw [← lex_order, ← ContextKeys.byte_compare_eq_scalar, ← byteOrder]
  simp only [bytes, toStr, Slice.from_val, List.map_map, ContextKeys.bytes, String.toUTF8_eq_toByteArray,
    BoundaryCommon.toList_eq]
  rfl

abbrev strings : Projection Arc :=
  StackExtract.eval.builtin_aggregate.string_extremum.closure.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared1ArcStr

def key (a : Arc) := bytes a.val

def TextOrder : Prop :=
  ∀ x y, BinaryExtract.Str.Insts.CoreCmpOrd.cmp x y = .ok (compare (bytes x) (bytes y))

def View : Prop :=
  ∀ a : Arc, BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val

def CopyText : Prop :=
  ∀ a : Arc, StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
    StackExtract.Global.Insts.CoreAllocAllocatorClone a = .ok a

private theorem textStep (eq : OrderingEq) (view : View) (order : TextOrder) (d : Extremum) :
    Step d key strings (string_extremum_next d) := by
  intro best src item next read
  erw [StackExtract.eval.builtin_aggregate.string_extremum_next.eq_def]
  change StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
    (core.iter.traits.iterator.IteratorSliceIter Value) strings src = .ok (item, next) at read
  erw [read, Std.bind_ok, Std.uncurry_apply_pair]
  cases item with
  | none => rfl
  | some x =>
    simp only [BinaryExtract.comparison.compare_strings, choose, key]
    erw [view x, Std.bind_ok, view best, Std.bind_ok, order, Std.bind_ok, actual eq, Std.bind_ok, lex_order]
    split <;> erw [Std.bind_ok] <;> apply congrArg (fun t => string_extremum_next d t next)
    · exact (ite_eq_left ‹_›).symm
    · exact (ite_eq_right ‹_›).symm

def ExtremaReturns (best : Number) : Prop :=
  match best with
  | .Narrow _ => True
  | .Wide p => CloneReturns p

private theorem copyResult (best : Number) (content : IsNarrow best ∨ WideCopyValue) :
    Run (ExtremaReturns best) (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone best) (· = best) := by
  cases best with
  | Narrow n =>
    rw [show LinearExactExtract.number.Number.Insts.CoreCloneClone.clone (.Narrow n) =
      .ok (.Narrow n) from ExactStack.copy (.Narrow n)]
    exact ⟨fun _ h => (Result.ok_injective h).symm, fun _ => ⟨_, rfl⟩⟩
  | Wide p => exact ExactStack.copy (.Wide p) (content.resolve_left (fun h => h))

def Checks.numbers : Prop :=
  OrderingEq → NumberMagnitude.Contracts → SumReader.Filter →
  ∀ (d : Extremum) (first : Number) (tail : Slice Value) (xs : List Number)
    (s : feelite.feelite_decnum.DecimalScale) (span : Span) (op : Str), tail.val = List.map Value.Number xs →
    (RestatementView.WideReads ∨ ∀ n ∈ first :: xs, RestatementView.IsNarrow n) →
    ∃ best, number_extremum d first tail = .ok best ∧
      First d (value ∘ RestatementView.stored) (first :: xs) best ∧
      ∀ slots, (RestatementView.IsNarrow best ∨ RestatementView.WideCopyValue) →
        RestatementView.Run (ExtremaReturns best)
          (evaluate slots (.NumberExtremum d first tail) s span op)
          (· = (.Ok (.Number best), slots))

theorem numbers : Checks.numbers := by
  intro eq cmp filter d first tail xs s span op all reads
  have access : ∀ n ∈ first :: xs, IsNarrow n ∨ WideReads :=
    fun n h => reads.elim Or.inr (fun narrow => Or.inl (narrow n h))
  obtain ⟨cached, ref, matched⟩ := numberOperand cmp first (access first (by simp))
  obtain ⟨src, iter, made, into, yields⟩ := SumReader.read filter tail xs all
  have eqIter : src = iter := Result.ok_injective into
  subst iter
  let best := xs.foldl (choose d (value ∘ stored)) first
  have got : number_extremum d first tail = .ok best := by
    unfold number_extremum
    unfold start at made
    rw [ref, Std.bind_ok, core.slice.Slice.iter, Std.bind_ok, made, Std.bind_ok]
    exact numericLoop eq cmp d xs src yields
      (fun n h => access n (List.mem_cons_of_mem _ h)) first cached matched
  refine ⟨best, got, ExtremumChoice.first d (value ∘ stored) first xs, fun slots content => ?_⟩
  simp only [evaluate, got, Std.bind_ok]
  have copied := copyResult best content
  constructor
  · intro r returned
    obtain ⟨n, run, result⟩ := NumberStorageProof.bind_returned returned
    cases copied.1 n run
    exact (Result.ok_injective result).symm
  · intro returns
    obtain ⟨n, run⟩ := copied.2 returns
    exact ⟨_, by rw [run, Std.bind_ok]⟩

def Checks.texts : Prop :=
  OrderingEq → View → TextOrder → CopyText → FilterOf Arc →
  ∀ (d : Extremum) (first : Arc) (tail : Slice Value) (xs : List Arc)
    (s : feelite.feelite_decnum.DecimalScale) (span : Span) (op : Str), tail.val = List.map Value.String xs →
    ∃ best, string_extremum d first tail = .ok best ∧
      (∀ slots, evaluate slots (.StringExtremum d first tail) s span op = .ok (.Ok (.String best), slots)) ∧
      First d key (first :: xs) best

theorem texts : Checks.texts := by
  intro eq view order copy filter d first tail xs s span op all
  have project : ∀ x, strings.call_mut () (.String x) = .ok (some x, ()) := by
    intro x
    rfl
  obtain ⟨src, best, made, run, chosen⟩ := selection d key Value.String strings
    (string_extremum_next d) filter project (textStep eq view order d) first tail xs all
  have got : string_extremum d first tail = .ok best := by
    unfold string_extremum
    unfold start at made
    erw [core.slice.Slice.iter, Std.bind_ok, made, Std.bind_ok]
    exact run
  refine ⟨best, got, ?_, chosen⟩
  intro slots
  erw [evaluate, got, Std.bind_ok, copy, Std.bind_ok]

open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (BoundAggregate)
open SumDispatch (Transpose cost account)

def Ready : BoundAggregate → Prop
  | .EmptyExtremum => True
  | .NumberExtremum _ _ tail => ∃ xs, tail.val = List.map Value.Number xs
  | .StringExtremum _ _ tail => ∃ xs, tail.val = List.map Value.String xs
  | .Numeric _ _ => False

def Answer (bound : BoundAggregate) (out : Value) : Prop :=
  match bound with
  | .EmptyExtremum => out = .Null
  | .NumberExtremum d first tail =>
    ∃ xs best, tail.val = List.map Value.Number xs ∧ out = .Number best ∧ First d (value ∘ stored) (first :: xs) best
  | .StringExtremum d first tail =>
    ∃ xs best, tail.val = List.map Value.String xs ∧ out = .String best ∧ First d key (first :: xs) best
  | .Numeric _ _ => False

def Checks.delivered : Prop :=
  OrderingEq → NumberMagnitude.Contracts → SumReader.Filter →
  View → TextOrder → CopyText → FilterOf Arc →
  PowerDiagnostics.Text → SumArguments.Backing → Transpose → ExtremaArguments.Split →
  ∀ (direction : Extremum) (s t : Evaluation) (span : Span) (op : Str)
    (args : BuiltinArguments) (bound : BoundAggregate) (units : Usize),
    ExtremaArguments.request direction span op args = .Ok bound →
    cost args.values = .ok units →
    PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t) → Ready bound →
    (∀ d first tail, bound = .NumberExtremum d first tail →
      (RestatementView.IsNarrow first ∨ RestatementView.WideReads) ∧
      ∀ n, Value.Number n ∈ tail.val → RestatementView.IsNarrow n ∨ RestatementView.WideReads) →
    (∀ d first tail best, bound = .NumberExtremum d first tail →
      number_extremum d first tail = .ok best →
      RestatementView.IsNarrow best ∨ RestatementView.WideCopyValue) →
    let returns := match bound with
      | .NumberExtremum d first tail => ∀ best, number_extremum d first tail = .ok best → ExtremaReturns best
      | _ => True
    RestatementView.Run returns (eval_builtin_values s span (.Regular (.Aggregate (.Extremum direction))) op args)
      (fun (result, next) => next = t ∧ ∃ out, result = .Ok out ∧ Answer bound out)

theorem delivered : Checks.delivered := by
  intro eq cmp num view order copy str text access transpose split direction s t span op args
    bound units accepted count paid ready reads content
  rw [RankDispatch.extrema text access transpose split direction s span op args, accepted]
  simp only [count, paid, Std.bind_ok, Std.uncurry_apply_pair]
  cases bound with
  | EmptyExtremum =>
    simp only [RankDispatch.select, Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨fun _ h => Result.ok_injective h ▸ ⟨rfl, .Null, rfl, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | Numeric _ _ => exact False.elim ready
  | StringExtremum d first tail =>
    obtain ⟨xs, all⟩ := ready
    obtain ⟨best, got, selected, chosen⟩ := texts eq view order copy str d first tail xs t.automatic_scale span op all
    have call : RankDispatch.select t.wide_slots (.StringExtremum d first tail) t.automatic_scale span op =
        .ok (.Ok (.String best), t.wide_slots) := by
      change evaluate t.wide_slots (.StringExtremum d first tail) t.automatic_scale span op = _
      exact selected _
    rw [call, Std.bind_ok]
    refine ⟨fun _ h => Result.ok_injective h ▸ ⟨rfl, .String best, rfl, ?_⟩, fun _ => ⟨_, rfl⟩⟩
    exact ⟨xs, best, all, rfl, chosen⟩
  | NumberExtremum d first tail =>
    obtain ⟨xs, all⟩ := ready
    obtain ⟨left, right⟩ := reads d first tail rfl
    have domain : WideReads ∨ ∀ n ∈ first :: xs, IsNarrow n := by
      by_cases wide : WideReads
      · exact Or.inl wide
      · refine Or.inr fun n h => ?_
        rcases List.mem_cons.mp h with rfl | h
        · exact left.resolve_right wide
        · exact (right n (all.symm ▸ List.mem_map.mpr ⟨n, h, rfl⟩)).resolve_right wide
    obtain ⟨best, got, chosen, selected⟩ :=
      numbers eq cmp num d first tail xs t.automatic_scale span op all domain
    have run := selected t.wide_slots (content d first tail best rfl got)
    change Run (ExtremaReturns best)
      (RankDispatch.select t.wide_slots (.NumberExtremum d first tail) t.automatic_scale span op)
      (· = (.Ok (.Number best), t.wide_slots)) at run
    constructor
    · intro r returned
      obtain ⟨pair, invoked, result⟩ := NumberStorageProof.bind_returned returned
      cases run.1 pair invoked
      cases Result.ok_injective result
      exact ⟨rfl, .Number best, rfl, xs, best, all, rfl, chosen⟩
    · intro returns
      obtain ⟨⟨out, slots⟩, invoked⟩ := run.2 (returns best got)
      exact ⟨_, by rw [invoked, Std.bind_ok]; rfl⟩

end
end Feelite.ExtremaBoundary

#print axioms Feelite.ExtremaBoundary.scalar
#print axioms Feelite.ExtremaBoundary.numbers
#print axioms Feelite.ExtremaBoundary.texts
#print axioms Feelite.ExtremaBoundary.delivered
