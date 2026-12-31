import IterationNumber
import IntegerProjectionEndpointAgreement

namespace Feelite.IterationCursor
open Aeneas Aeneas.Std Result IterationExtract
open IterationExtract.eval.source_eval
open IterationExtract.eval.builtin_collection (ListBuilder)
open IterationExtract.eval.linear (IterationSite)
open IterationExtract.iteration (Cursor)
open IterationExtract.number (Number)
open IterationExtract.diagnostic (Span)

open IterationNumber
open Feelite.IntegerProjectionSpecIndependent (IsInteger)

noncomputable section

def count (lo hi : I64) := (hi.val - lo.val + 1).toNat

structure Range (lo hi : I64) : Prop where
  lower : -(10 ^ 18 : Int) < lo.val
  ascending : lo.val ≤ hi.val
  upper : hi.val < (10 : Int) ^ 18

def AtRow (lo hi : I64) (i : Nat) (row : Iteration) : Prop :=
  ∃ n, row.cursor = Cursor.Inclusive n hi ∧ n.val = lo.val + (i : Int)

variable {site : IterationSite} {lo hi : I64} {a b : Number}
  {last : Span} {operation : Str}

variable {i : Nat} {row : Iteration}


def Rows : Nat → Int → Iteration → Prop
  | 0, _, row => row.next = .ok (none, row)
  | remaining + 1, expected, row =>
    ∃ n queued, Encodes n expected ∧ queued.result = row.result ∧
      row.next = .ok (some (.Number n), queued) ∧
      ∀ output, Rows remaining (expected + 1) { queued with result := .List output }




private theorem empty_output :
    ∃ lb, ListBuilder.new = .ok lb ∧ lb.values.val = [] := by
  simp only [ListBuilder.new,
    iteration.iteration_output.Size.new, value.ValueLayout.empty, value.ValueLayout.scalar,
    value.LayoutUse.scalar, Std.bind_ok]
  exact ⟨_, rfl, rfl⟩

theorem open_numbers (site : IterationSite) (last : Span) (operation : Str)
    (a b : Number) (kind : site.kind = .For) :
    open_iteration site operation (.Number a) (some (last, .Number b)) = (do
      let left ← eval.iteration_endpoint site.source operation a
      match left with
      | .Err e => .ok (.Err e)
      | .Ok lo =>
        let right ← eval.iteration_endpoint last operation b
        match right with
        | .Err e => .ok (.Err e)
        | .Ok hi =>
          if lo > hi then
            let failure ← eval.failure.subset_stop last operation
              (toStr "an iteration interval must be ascending")
            .ok (.Err failure)
          else
            let lb ← ListBuilder.new
            .ok (.Ok (some ⟨.Inclusive lo hi, .List lb⟩))) := by
  simp only [open_iteration, endpoint_number, Std.uncurry_apply_pair, Std.bind_ok, kind, Cursor.inclusive,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
    open_iteration.closure.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
    open_iteration.closure_1.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
    IterationExtract.core.option.OptionResult.transpose, bind_tc_eq, Std.bind_assoc]
  congr 1
  funext left
  cases left with
  | Err e =>
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | Ok lo =>
    simp only [Std.bind_ok]
    congr 1
    funext right
    cases right with
    | Err e =>
      simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok hi => simp only [Std.bind_ok]


theorem open_null (site : IterationSite) (operation : Str) :
    open_iteration site operation .Null none = .ok (.Ok none) := rfl

theorem open_null_left (site : IterationSite) (last : Span) (operation : Str) (b : Number) :
    open_iteration site operation .Null (some (last, .Number b)) = (do
      let checked ← eval.iteration_endpoint last operation b
      match checked with
      | .Err e => .ok (.Err e)
      | .Ok _ => .ok (.Ok none)) := by
  simp only [open_iteration, endpoint_number, Std.uncurry_apply_pair, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
    open_iteration.closure_1.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
    IterationExtract.core.option.OptionResult.transpose, bind_tc_eq, Std.bind_assoc]
  congr 1
  funext checked
  cases checked <;>
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

theorem open_null_right (site : IterationSite) (last : Span) (operation : Str) (a : Number) :
    open_iteration site operation (.Number a) (some (last, .Null)) = (do
      let checked ← eval.iteration_endpoint site.source operation a
      match checked with
      | .Err e => .ok (.Err e)
      | .Ok _ => .ok (.Ok none)) := by
  simp only [open_iteration, endpoint_number, Std.uncurry_apply_pair, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
    open_iteration.closure.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
    IterationExtract.core.option.OptionResult.transpose, bind_tc_eq, Std.bind_assoc]
  congr 1
  funext checked
  cases checked <;>
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

theorem open_range (kind : site.kind = .For)
    (left : eval.iteration_endpoint site.source operation a = .ok (.Ok lo))
    (right : eval.iteration_endpoint last operation b = .ok (.Ok hi))
    (ascending : lo.val ≤ hi.val) :
    ∃ row, open_iteration site operation (.Number a) (some (last, .Number b)) = .ok (.Ok (some row)) ∧
      AtRow lo hi 0 row ∧ (∃ lb, row.result = .List lb ∧ lb.values.val = []) := by
  obtain ⟨lb, init, empty⟩ := empty_output
  have order : ¬ lo > hi := not_lt.mpr ascending
  refine ⟨⟨.Inclusive lo hi, .List lb⟩, ?_, ⟨lo, rfl, by simp⟩, _, rfl, empty⟩
  simp only [open_numbers site last operation a b kind, left, right, Std.bind_ok, ite_eq_right order, init]

theorem descending (kind : site.kind = .For)
    (left : eval.iteration_endpoint site.source operation a = .ok (.Ok lo))
    (right : eval.iteration_endpoint last operation b = .ok (.Ok hi))
    (order : hi.val < lo.val) :
    ∃ reason, open_iteration site operation (.Number a) (some (last, .Number b)) =
      (do
        let failure ← eval.failure.subset_stop last operation reason
        ok (core.result.Result.Err failure)) := by
  have rev : lo > hi := order
  simp only [open_numbers site last operation a b kind, left, right, Std.bind_ok, ite_eq_left rev]
  exact ⟨_, rfl⟩

variable {i : Nat} {row : Iteration}

theorem stop (range : Range lo hi) (pos : AtRow lo hi (count lo hi) row)
    : row.next = .ok (none, row) := by
  obtain ⟨n, cursor, eq⟩ := pos
  have done : n > hi := by
    change hi.val < n.val
    have := range.ascending
    unfold count at eq
    omega
  simp only [Iteration.next, cursor, ite_eq_right (not_le.mpr done)]

private theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem successor {x : I64} (range : Range lo hi) (atX : x.val = lo.val + (i : Int))
    (more : i < count lo hi) :
    ¬ x > hi ∧ ∃ nx, (x + 1#i64 : Result I64) = .ok nx ∧ nx.val = x.val + 1 := by
  have lower := range.lower
  have upper := range.upper
  unfold count at more
  have next : x.val ≤ hi.val := by omega
  refine ⟨not_lt.mpr next, ?_⟩
  have low : I64.min ≤ x.val + (1#i64).val := by
    rw [I64.min_eq, show (1#i64).val = 1 from rfl]
    omega
  have high : x.val + (1#i64).val ≤ I64.max := by
    rw [I64.max_eq, show (1#i64).val = 1 from rfl]
    omega
  exact checked (I64.add_spec (x := x) (y := 1#i64) low high)

theorem advance (range : Range lo hi) (pos : AtRow lo hi i row) (more : i < count lo hi) :
  UnsignedAbs →
    ∃ n queued, Encodes n (lo.val + (i : Int)) ∧ queued.result = row.result ∧
      AtRow lo hi (i + 1) queued ∧ row.next = .ok (some (.Number n), queued) := by
  intro abs
  obtain ⟨x, cursor, atX⟩ := pos
  obtain ⟨go, nx, add, value⟩ := successor range atX more
  obtain ⟨n, make, exactNumber⟩ := IterationNumber.exact_integer abs x
  let queued := { row with cursor := Cursor.Inclusive nx hi }
  refine ⟨n, queued, atX ▸ exactNumber, rfl, ⟨nx, rfl, by omega⟩, ?_⟩
  simp only [Iteration.next, cursor, ite_eq_left (le_of_not_gt go), add, Std.bind_ok, make, queued]

theorem remaining_rows (range : Range lo hi) (pos : AtRow lo hi i row) (remaining : Nat)
    (length : i + remaining = count lo hi) :
  UnsignedAbs →
    Rows remaining (lo.val + (i : Int)) row := by
  intro abs
  induction remaining generalizing i row with
  | zero =>
    rw [Nat.add_zero] at length
    subst i
    exact stop range pos
  | succ remaining ih =>
    obtain ⟨n, queued, exactNumber, sameResult, position, run⟩ := advance range pos (by omega) abs
    refine ⟨n, queued, exactNumber, sameResult, run, ?_⟩
    intro output
    rw [show lo.val + (i : Int) + 1 = lo.val + ((i + 1 : Nat) : Int) by omega]
    obtain ⟨x, cursor, value⟩ := position
    exact ih ⟨x, cursor, value⟩ (by omega)

theorem inclusive
    (kind : site.kind = .For)
    (left : eval.iteration_endpoint site.source operation a = .ok (.Ok lo))
    (right : eval.iteration_endpoint last operation b = .ok (.Ok hi))
    (range : Range lo hi) :
  UnsignedAbs →
    0 < count lo hi ∧ lo.val + (count lo hi : Int) = hi.val + 1 ∧
      ∃ row, open_iteration site operation (.Number a) (some (last, .Number b)) = .ok (.Ok (some row)) ∧
        (∃ lb, row.result = .List lb ∧ lb.values.val = []) ∧ Rows (count lo hi) lo.val row := by
  intro abs
  obtain ⟨row, start, pos, empty⟩ := open_range kind left right range.ascending
  have order := range.ascending
  refine ⟨by unfold count; omega, by unfold count; omega, row, start, empty, ?_⟩
  simpa only [Nat.cast_zero, add_zero] using
    remaining_rows range pos (count lo hi) (Nat.zero_add _) abs

abbrev extractedRPosition : IntegerProjectionPremises.RPositionFn := fun predicate it state =>
  IterationExtract.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    predicate
    (IterationExtract.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (IterationExtract.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it state

abbrev EndpointSearch := IntegerProjectionPremises.RPositionPremise extractedRPosition

abbrev EndpointMapOr := IntegerProjectionPremises.MapOrPremise IterationExtract.core.option.Option.map_or

private theorem last_append_zeros {words padding : List U64} {pos : Option Usize}
    (last : SliceSearch.Last (· != 0#u64) words pos)
    (zeros : ∀ w ∈ padding, w = 0#u64) :
    SliceSearch.Last (· != 0#u64) (words ++ padding) pos := by
  cases pos with
  | none =>
    intro w mem
    exact (List.mem_append.mp mem).elim (last w) (fun h => by simp [zeros w h])
  | some i =>
    obtain ⟨before, word, after, shape, index, found, tail⟩ := last
    exact ⟨before, word, after ++ padding, by simp [shape], index, found,
      fun w mem => (List.mem_append.mp mem).elim (tail w) (fun h => by simp [zeros w h])⟩

private theorem from_words_agree (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (words padded : Slice U64)
    (padding : List U64) (shape : padded.val = words.val ++ padding)
    (zeros : ∀ w ∈ padding, w = 0#u64) (exponent : I64) (negative : Bool) :
    IterationExtract.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
      words exponent negative =
    _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
      padded exponent negative := by
  let p := IterationExtract.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
  let q := _root_.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
  obtain ⟨pos, rest, run, found⟩ := search p (· != 0#u64) (fun _ => rfl) words
  obtain ⟨pos', rest', run', found'⟩ := std.rPositionHolds q (· != 0#u64) (fun _ => rfl) padded
  change extractedRPosition p ⟨words, 0⟩ () = .ok (pos, rest) at run
  change IntegerProjectionPremises.extractedRPosition q ⟨padded, 0⟩ () = .ok (pos', rest') at run'
  rw [shape] at found'
  have same := SliceSearch.Last.unique (last_append_zeros found zeros) found'
  subst pos'
  let use := IterationExtract.feelite_decnum.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
  let use' := _root_.feelite_decnum.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
  have left : IterationExtract.feelite_decnum.payload.integer_words words =
      IntegerProjectionPremises.mapOrModel use pos 0#usize () := by
    unfold IterationExtract.feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    change Std.bind (extractedRPosition p ⟨words, 0⟩ ()) _ = _
    rw [run, Std.bind_ok]
    exact mapOr use pos 0#usize ()
  have right : _root_.feelite_decnum.payload.integer_words padded =
      IntegerProjectionPremises.mapOrModel use pos 0#usize () := by
    unfold _root_.feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    change Std.bind (IntegerProjectionPremises.extractedRPosition q ⟨padded, 0⟩ ()) _ = _
    rw [run', Std.bind_ok]
    exact IntegerProjectionMapOrDischarged.mapOrHolds use' pos 0#usize ()
  obtain ⟨used, usedRun, bound⟩ : ∃ used : Usize,
      IntegerProjectionPremises.mapOrModel use pos 0#usize () = .ok used ∧ used.val ≤ words.val.length := by
    cases pos with
    | none => exact ⟨0#usize, rfl, Nat.zero_le _⟩
    | some i =>
      obtain ⟨before, word, after, eq, index, _, _⟩ := found
      have len : i.val + 1 ≤ words.val.length := by simp [eq, index]
      obtain ⟨used, run, val⟩ := checked
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      exact ⟨used, run, by simpa only [val, show (1#usize).val = 1 from rfl] using len⟩
  have paddedBound : used.val ≤ padded.val.length := by simp [shape]; omega
  obtain ⟨short, shortRun, shortVal, _⟩ :=
    checked (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ words bound)
  obtain ⟨long, longRun, longVal, _⟩ :=
    checked (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ padded paddedBound)
  have sameSlice : short = long := by
    apply Slice.ext
    rw [shortVal, longVal, shape]
    simpa only [List.slice, Nat.sub_zero, List.drop_zero] using
      (List.take_append_of_le_length (l₂ := padding) bound).symm
  unfold IterationExtract.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
    _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
  change Std.bind (IterationExtract.feelite_decnum.payload.integer_words words) _ =
    Std.bind (_root_.feelite_decnum.payload.integer_words padded) _
  rw [left, right, usedRun, Std.bind_ok, Std.bind_ok]
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    words ⟨used⟩ = .ok short at shortRun
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    padded ⟨used⟩ = .ok long at longRun
  rw [shortRun, longRun, Std.bind_ok, Std.bind_ok, sameSlice]

private def decimal (num : Number) : IntegerProjectionSpecIndependent.Decimal :=
  let d := (stored num).1
  ⟨d.coefficient, d.exponent, d.negative⟩

private theorem decimal_value (num : Number) :
    IntegerProjectionSpecIndependent.value (decimal num) = endpointValue num := by
  have limbs (words : List U64) :
      IntegerProjectionSpecIndependent.limbsValue words =
        words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 := by
    induction words with
    | nil => rfl
    | cons w ws ih => simp only [IntegerProjectionSpecIndependent.limbsValue, List.foldr_cons, ih]
  simp only [IntegerProjectionSpecIndependent.value, IntegerProjectionSpecIndependent.coefficientValue, endpointValue, decimal, limbs]
  rfl

private theorem operand_agrees (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (num : Number)
    (read : IsNarrow num ∨ WideReads) :
    Number.exact_operand_ref num = IntegerProjectionSpec.operand (decimal num) := by
  cases num with
  | Narrow n =>
    have sign : number.NarrowFlags.negative n.flags = .ok (narrowNegative n.flags) := by
      cases n.flags <;> rfl
    have exponent : core.convert.num.FromI64I32.from n.exponent =
        ⟨BitVec.ofInt 64 n.exponent.val⟩ := by
      apply IScalar.eq_of_val_eq
      rw [core.convert.num.FromI64I32.from_val_eq]
      let bound : -(2 ^ 63 : Int) ≤ n.exponent.val ∧ n.exponent.val < 2 ^ 63 := by scalar_tac
      exact (I64.ofInt_val_eq (x := n.exponent.val) bound).symm
    unfold Number.exact_operand_ref IntegerProjectionSpec.operand
    simp only [lift, Std.bind_ok, sign, exponent, decimal, stored,
      IterationExtract.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_narrow,
      _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide]
    exact from_words_agree std search mapOr _ _ [0#u64, 0#u64]
      (by simp [Array.val_to_slice, Array.make_val])
      (by simp) _ _
  | Wide p =>
    have deref : IterationNumber.deref p = .ok p.val :=
      (read.resolve_left (by simp [IsNarrow])) p
    unfold IterationNumber.deref at deref
    unfold Number.exact_operand_ref IntegerProjectionSpec.operand
    simp only [deref, Std.bind_ok, decimal, stored,
      IterationExtract.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.as_operand,
      IterationExtract.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide,
      _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide, lift]
    exact from_words_agree std search mapOr _ _ [] (by simp) (by simp) _ _

theorem endpoint_result (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (num : Number)
    (read : IsNarrow num ∨ WideReads) :
    let run := Std.bind (Number.exact_operand_ref num)
      _root_.feelite_decnum.fixed_index.bounded_integer_endpoint
    (∀ n : I64, run = .ok (.Ok n) ↔
      endpointValue num = (n.val : ℚ) ∧ |endpointValue num| < 10 ^ 18) ∧
    (run = .ok (.Err .Fractional) ↔ ¬ IsInteger (endpointValue num)) ∧
    (run = .ok (.Err .Magnitude) ↔
      IsInteger (endpointValue num) ∧ 10 ^ 18 ≤ |endpointValue num|) := by
  dsimp only
  simpa only [Std.bind_tc_eq, operand_agrees std search mapOr num read, ← decimal_value num] using
    IntegerProjectionEndpointAgreement.result std (decimal num)

theorem converted (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (expr : Span) (operation : Str)
    (num : Number) (k : Int) (meaning : endpointValue num = (k : ℚ))
    (bound : |k| < (10 : Int) ^ 18) :
    (IsNarrow num ∨ WideReads) →
    ∃ n : I64, eval.iteration_endpoint expr operation num = .ok (.Ok n) ∧ n.val = k := by
  intro read
  have limits := abs_lt.mp bound
  let n := I64.ofIntCore k (by simp only [IScalarTy.I64_numBits_eq]; omega)
  have eq : n.val = k := I64.ofInt_val_eq _
  have inRange : |endpointValue num| < (10 : ℚ) ^ 18 := by
    rw [meaning]
    exact_mod_cast bound
  have convert := ((endpoint_result std search mapOr num read).1 n).2
    ⟨by rw [eq, meaning], inRange⟩
  refine ⟨n, ?_, eq⟩
  rw [eval.iteration_endpoint, ← Std.bind_assoc, convert, Std.bind_ok]
  rfl

theorem unsupported (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (expr : Span) (operation : Str)
    (num : Number)
    (bad : ¬ IsInteger (endpointValue num) ∨ (10 : ℚ) ^ 18 ≤ |endpointValue num|) :
    (IsNarrow num ∨ WideReads) →
    ∃ reason, eval.iteration_endpoint expr operation num =
      (do
        let failure ← eval.failure.subset_stop expr operation reason
        ok (core.result.Result.Err failure)) := by
  intro read
  obtain ⟨_, fractional, magnitude⟩ := endpoint_result std search mapOr num read
  by_cases whole : IsInteger (endpointValue num)
  · have limit := magnitude.2 ⟨whole, bad.resolve_left (not_not.mpr whole)⟩
    rw [eval.iteration_endpoint, ← Std.bind_assoc, limit, Std.bind_ok]
    exact ⟨_, rfl⟩
  · have fraction := fractional.2 whole
    rw [eval.iteration_endpoint, ← Std.bind_assoc, fraction, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem all_rows
    (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (kind : site.kind = .For)
    (a b : Number) (last : Span) (operation : Str) (first final : Int)
    (left : endpointValue a = (first : ℚ)) (right : endpointValue b = (final : ℚ))
    (lower : -(10 ^ 18 : Int) < first) (order : first ≤ final) (upper : final < (10 : Int) ^ 18) :
    UnsignedAbs →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    ∃ row, open_iteration site operation (.Number a) (some (last, .Number b)) = .ok (.Ok (some row)) ∧
      (∃ lb, row.result = .List lb ∧ lb.values.val = []) ∧
      Rows (final - first + 1).toNat first row := by
  intro abs read
  have readA : IsNarrow a ∨ WideReads := read.elim (fun h => .inl h.1) Or.inr
  have readB : IsNarrow b ∨ WideReads := read.elim (fun h => .inl h.2) Or.inr
  obtain ⟨lo, start, sameLo⟩ := converted std search mapOr site.source operation a first left
    (abs_lt.mpr ⟨lower, lt_of_le_of_lt order upper⟩) readA
  obtain ⟨hi, finish, sameHi⟩ := converted std search mapOr last operation b final right
    (abs_lt.mpr ⟨lt_of_lt_of_le lower order, upper⟩) readB
  have range : Range lo hi := ⟨by omega, by omega, by omega⟩
  simpa only [count, sameLo, sameHi] using
    (inclusive kind start finish range abs).2.2

private theorem unbind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : Std.bind x f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | ret z => exact ⟨z, rfl, by simpa only [Std.bind_ok] using run⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at run
  | div => simp only [Std.bind_div, div_not_ok] at run

private theorem accepted (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr)
    {expr : Span} {operation : Str} {num : Number} {x : I64}
    (read : IsNarrow num ∨ WideReads)
    (run : eval.iteration_endpoint expr operation num = .ok (.Ok x)) :
    endpointValue num = (x.val : ℚ) ∧ |x.val| < (10 : Int) ^ 18 := by
  rw [eval.iteration_endpoint, ← Std.bind_assoc] at run
  obtain ⟨result, convert, map⟩ := unbind run
  cases result with
  | Ok k =>
    simp [core.result.Result.map_err] at map
    obtain ⟨meaning, limit⟩ := ((endpoint_result std search mapOr num read).1 k).1 convert
    rw [meaning] at limit
    subst x
    exact ⟨meaning, by exact_mod_cast limit⟩
  | Err reason =>
    simp only [core.result.Result.map_err] at map
    obtain ⟨_, _, impossible⟩ := unbind map
    simp at impossible

theorem opens_iff (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (kind : site.kind = .For)
    (a b : Number) (last : Span) (operation : Str) :
    (IsNarrow a ∨ WideReads) →
    (IsInteger (endpointValue a) ∧ |endpointValue a| < (10 : ℚ) ^ 18 → IsNarrow b ∨ WideReads) →
    ((∃ row, open_iteration site operation (.Number a) (some (last, .Number b)) = .ok (.Ok (some row))) ↔
    (∃ first final : Int, endpointValue a = (first : ℚ) ∧ endpointValue b = (final : ℚ) ∧
      -(10 ^ 18 : Int) < first ∧ first ≤ final ∧ final < (10 : Int) ^ 18)) := by
  intro readA readB
  constructor
  · rintro ⟨row, started⟩
    rw [open_numbers site last operation a b kind] at started
    change Std.bind (eval.iteration_endpoint site.source operation a) _ =
      ok (core.result.Result.Ok (some row) : core.result.Result (Option Iteration) eval.failure.EvaluationFailure) at started
    obtain ⟨left, lhs, rest⟩ := unbind started
    cases left with
    | Err _ =>
      simp at rest
    | Ok start =>
      obtain ⟨right, rhs, tail⟩ := unbind rest
      cases right with
      | Err _ =>
        simp at tail
      | Ok finish =>
        dsimp only at tail
        by_cases backwards : start > finish
        · rw [ite_eq_left backwards] at tail
          obtain ⟨_, _, impossible⟩ := unbind tail
          simp at impossible
        · obtain ⟨sameLo, loBound⟩ := accepted std search mapOr readA lhs
          obtain ⟨sameHi, hiBound⟩ := accepted std search mapOr
            (readB ⟨⟨start.val, sameLo⟩, by rw [sameLo]; exact_mod_cast loBound⟩) rhs
          have order : start.val ≤ finish.val := le_of_not_gt backwards
          exact ⟨_, _, sameLo, sameHi, (abs_lt.mp loBound).1, order, (abs_lt.mp hiBound).2⟩
  · rintro ⟨first, final, left, right, lower, order, upper⟩
    have leftBound : |first| < (10 : Int) ^ 18 :=
      abs_lt.mpr ⟨lower, lt_of_le_of_lt order upper⟩
    obtain ⟨lo, start, sameLo⟩ := converted std search mapOr
      site.source operation a first left leftBound readA
    obtain ⟨hi, finish, sameHi⟩ := converted std search mapOr last operation b final right
      (abs_lt.mpr ⟨lt_of_lt_of_le lower order, upper⟩)
      (readB ⟨⟨first, left⟩, by rw [left]; exact_mod_cast leftBound⟩)
    obtain ⟨row, run, _⟩ := open_range kind start finish (by omega)
    exact ⟨row, run⟩

end
end Feelite.IterationCursor

#print axioms Feelite.IterationCursor.open_range
#print axioms Feelite.IterationCursor.descending
#print axioms Feelite.IterationCursor.stop
#print axioms Feelite.IterationCursor.advance
#print axioms Feelite.IterationCursor.remaining_rows
#print axioms Feelite.IterationCursor.inclusive
#print axioms Feelite.IterationCursor.converted
#print axioms Feelite.IterationCursor.unsupported
#print axioms Feelite.IterationCursor.all_rows
#print axioms Feelite.IterationCursor.opens_iff
#print axioms Feelite.IterationCursor.open_null
#print axioms Feelite.IterationCursor.open_null_left
#print axioms Feelite.IterationCursor.open_null_right
