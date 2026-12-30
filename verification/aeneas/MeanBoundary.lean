import PublicClassificationPremises
import BoundaryCallerPremises
import AggregateFields
import ExpandedOutput
import MeanFinish
import SumFinish
import MedianSelection
import MedianPair
import AggregateCallDispatch
import MeanOutcome
import MedianReader
import Batteries.Tactic.OpenPrivate

namespace Feelite.MeanBoundary

open Aeneas Aeneas.Std
open BoundarySpec (Span SlotOutcome)
open AggregateRestatement
open DecimalStorage (Fits)
open RestatementView
open feelite.number (Number WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open RootCall.eval.builtin_aggregate (prepare_terms median_pair)
open private narrow_example from MedianPair
open BandSplitExtract.eval.builtin_aggregate (expanded_sum)
open DivisionSpec (decimalValue exactValue)
open DecimalMean (Rounded withinRange)
open SumBoundary (publishSum ProducesRejected)
open OperandCall.value (Value)
open MeanQuotientRunSpec (Divisor)
open AggregateTerms (Input Sorts sortBy Denominator)
open feelite_decnum.fixed_division.mean_quotient (calculate)

noncomputable section

open StackExtract.eval.builtin_aggregate (aggregate_sum)

private abbrev arrayReader := MedianReader.array.iteratorInst
private abbrev arrayCopy :=
  StackExtract.core.array.iter.IntoIter.Insts.CoreCloneClone 2#usize
    (StackExtract.Shared0T.Insts.CoreCloneClone Number)
private abbrev arrayProjection :=
  aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef arrayReader arrayCopy
private abbrev arrayMapped :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator arrayReader arrayProjection
private abbrev arrayMappedCopy :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreCloneClone arrayCopy
    (aggregate_sum.closure.Insts.CoreCloneClone arrayReader arrayCopy)

def ArrayMaps : Prop :=
  SumBoundary.MapYields MedianReader.array arrayProjection

def ArrayMapCopies : Prop :=
  IteratorItems.CloneYields arrayMappedCopy (core.iter.traits.collect.IntoIterator.Blanket arrayMapped)

def Checks.nearest : Prop :=
  ∀ {q : ℚ} {s : ℕ} {k z : ℤ}, Rounded q 2 s k → z % 2 = 0 →
    |q * 10 ^ s - (z : ℚ) * 2| ≤ 1 → k = z

theorem nearest : Checks.nearest := by
  intro q s k z rounding even close
  by_contra ne
  obtain ⟨near, tie⟩ := rounding z
  norm_num at near tie
  have lower : (2 : ℚ) ≤ |(k : ℚ) * 2 - z * 2| := by
    rcases lt_or_gt_of_ne ne with less | more
    · have h : (k : ℚ) + 1 ≤ z := by exact_mod_cast (show k + 1 ≤ z by omega)
      exact le_trans (by linarith) (neg_le_abs _)
    · have h : (z : ℚ) + 1 ≤ k := by exact_mod_cast (show z + 1 ≤ k by omega)
      exact le_trans (by linarith) (le_abs_self _)
  have upper := abs_sub_le ((k : ℚ) * 2) (q * 10 ^ s) (z * 2)
  rw [abs_sub_comm ((k : ℚ) * 2) (q * 10 ^ s)] at upper
  have keven := tie (Ne.symm ne) (le_antisymm near (by linarith))
  have h := abs_le.mp (show |(k : ℚ) * 2 - z * 2| ≤ 2 by linarith)
  have a : (k : ℚ) - z ≤ 1 := by linarith [h.2]
  have b : (z : ℚ) - k ≤ 1 := by linarith [h.1]
  have av : k - z ≤ 1 := by exact_mod_cast a
  have bv : z - k ≤ 1 := by exact_mod_cast b
  omega

private theorem size (s : ℕ) (pos : 0 < s) (small : s ≤ 38) (z : ℤ)
    (magnitude : z.natAbs = 10 ^ 76) (x : ℤ) (one : x = 1 ∨ x = 2) :
    Fits 76 (decimalValue (x * z) (-(s : ℤ))) := by
  obtain ⟨k, eq, bounded⟩ : ∃ k : ℤ, z = k * 10 ∧ k.natAbs = 10 ^ 75 := by
    rcases (show z = 10 ^ 76 ∨ z = -(10 ^ 76) by omega) with rfl | rfl
    · exact ⟨10 ^ 75, by decide, by decide⟩
    · exact ⟨-(10 ^ 75), by decide, by decide⟩
  refine ⟨x * k, s-1, ?_, by omega, ?_⟩
  · rw [Int.natAbs_mul, bounded]
    rcases one with rfl | rfl <;> decide
  · have step : -((s - 1 : ℕ) : ℤ) = 1 + -(s : ℤ) := by omega
    rw [DivisionProof.decimalValue_eq, step, zpow_add₀ (by norm_num), zpow_one, eq]
    push_cast
    ring

private theorem small_term {s : ℕ} (hs : s ≤ 38) {d : ℤ} (unit : |d| ≤ 1) :
    Fits 76 (decimalValue d (-(s : ℤ))) :=
  ⟨d, s, by have := abs_le.mp unit; omega, by omega, DivisionProof.decimalValue_eq _ _⟩

def PairSuccess (q : ℚ) (run : SlotOutcome Value) : Prop :=
  ∃ n v slots, run = .ok (.Ok (.Number n), slots) ∧ stored n = v ∧
      toRational v = q ∧ FullyClassified v

def PairPartial (span : Span) (op : Str) (q : ℚ) (onBoundary : Prop)
    (run : SlotOutcome Value) : Prop :=
  ∀ out slots, run = .ok (out, slots) → ValidSlots slots ∧
    match out with
    | .Ok (.Number n) => onBoundary ∧ ∃ v, stored n = v ∧ toRational v = q ∧ FullyClassified v
    | .Ok _ => False
    | .Err e => ¬ onBoundary ∧ (PowerDiagnostics.Text → e = PowerDiagnostics.overflow span op)

def PairFor (conclusion : WideSlots → Span → Str → ℚ → Int →
    core.result.Result ExactDecimal FixedExactError → Prop) : Prop :=
  SampleRatioLeaves.Arithmetic → MeanFinish.Scratch →
  (SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty) → BandGuard.Abs →
  DivisionLimbQuotientNarrow.IterCmpPremise → Sorts sortBy →
  ∀ slots span (op : Str) {s : ℕ}, 0 < s → s ≤ 38 →
    ∀ (t : I32), t.val = -(s : ℤ) →
    ∀ (z d : ℤ), z.natAbs = 10 ^ 76 → |d| ≤ 1 →
    ∀ {V I : Type} {input : Input V I} {src : V} {xs : List Number},
    AggregateTerms.Reads input src xs →
    ∀ (values : List StoredValue), ValidSlots slots → values = xs.map stored →
    (WideReads ∨ ∀ n ∈ xs, IsNarrow n) →
    (values.map toRational).Perm [decimalValue (2*z) t.val, decimalValue d t.val] →
    ∃ v, prepare_terms input 2#usize src = .ok v ∧ (∃ n, Denominator n 2) ∧
      ∀ n, Denominator n 2 →
        ∃ last r published, expanded_sum (alloc.vec.Vec.deref v) (.Rounded n) = .ok (.Ok last) ∧
          calculate last t n = .ok r ∧
          (match r with
           | .Ok f =>
             (do
               let v ← StackExtract.aggregate_from_fixed (SumLink.fixed f)
               .ok (core.result.Result.Ok v))
           | .Err .Unrepresentable => .ok (core.result.Result.Err FixedExactError.Unrepresentable)) = .ok published ∧
          Rounded ((values.map toRational).sum) 2 s z ∧
          conclusion slots span op (decimalValue z t.val) d published

def Checks.pair : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  PairFor fun slots span op q d r =>
    let run := publishSum slots span op r
    (∀ v, r = .Ok v → ¬ SelectsNarrow (toFixed v) → StoreValue) →
    PairPartial span op q (d = 0) run ∧
      (d ≠ 0 → PowerDiagnostics.Text → ProducesRejected span op run) ∧
      (d = 0 → PublishedAt slots q r run)

theorem pair : Checks.pair := by
  intro storage okOrElse arithmetic view fresh gap cmp order slots span op s pos small t scale z d
    magnitude unit V I input src xs read values valid valuesEq reads data
  subst values
  let total := ((xs.map stored).map toRational).sum
  have rawValues : (AggregateTerms.raw xs).map exactValue = (xs.map stored).map toRational := by
    simp only [AggregateTerms.raw, List.map_map]
    exact List.map_congr_left fun n _ => SumLink.decimal_value (stored n).1
  have len : xs.length = 2 := by simpa using data.length_eq
  have termsFit : ∀ x ∈ AggregateTerms.raw xs, Fits 76 (exactValue x) := by
    intro x hx
    have mem := List.mem_map_of_mem (f := exactValue) hx
    rw [rawValues] at mem
    rcases List.mem_pair.mp (data.mem_iff.mp mem) with h | h
    · rw [h, scale]
      exact size s pos small z magnitude 2 (.inr rfl)
    · rw [h, scale]
      exact small_term small unit
  have center : total * 10 ^ s = (z : ℚ) * 2 + d := by
    unfold total
    rw [data.sum_eq, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, scale,
      DivisionProof.decimalValue_eq, DivisionProof.decimalValue_eq, zpow_neg, zpow_natCast]
    push_cast
    field_simp
  have close : |total * 10 ^ s - (z : ℚ) * 2| ≤ 1 := by
    rw [center, add_sub_cancel_left]
    exact_mod_cast unit
  have fit : Fits 76 (decimalValue z t.val) := by
    simpa only [scale, one_mul] using size s pos small z magnitude 1 (.inl rfl)
  have tick : withinRange total 2 s z ↔ d = 0 := by
    simp [withinRange, magnitude, center]
  have lib : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
    ⟨fun _ => ⟨storage.classification.contracts, fun _ => storage.exponent trivial,
      storage.branch, storage.fromResidual⟩, okOrElse⟩
  obtain ⟨v, prep, _, possible, rounded⟩ :=
    ExpandedOutput.terms arithmetic view fresh gap cmp lib order span op 2#usize read
      (by simp [len]) (by omega) (by omega) termsFit reads
  rw [len] at possible rounded
  refine ⟨v, prep, possible, ?_⟩
  intro n denom
  obtain ⟨last, k, r, folded, calculated, best, published⟩ := rounded n denom t s scale
  have totalEq : SumBandFoldSpec.total (AggregateTerms.raw xs) = total := by
    exact congrArg List.sum rawValues
  rw [totalEq] at best published
  have kEq := nearest best (by omega : z % 2 = 0) close
  subst k
  have expose (answer : core.result.Result ExactDecimal FixedExactError)
      (post : ∀ slots,
        let fits := withinRange total 2 s z ∧ Fits 76 (decimalValue z t.val)
        let run := publishSum slots span op answer
        (¬ fits → run = publishSum slots span op (.Err .Unrepresentable)) ∧
        (fits → ValidSlots slots → AggregatePublication.PublicationContent answer →
          AggregatePublication.PublishedAt slots (decimalValue z t.val) answer run) ∧
        ((∃ n next, run = .ok (.Ok (.Number n), next)) → fits)) :
      let run := publishSum slots span op answer
      AggregatePublication.PublicationContent answer →
      PairPartial span op (decimalValue z t.val) (d = 0) run ∧
        (d ≠ 0 → PowerDiagnostics.Text → ProducesRejected span op run) ∧
        (d = 0 → PublishedAt slots (decimalValue z t.val) answer run) := by
    intro run content
    have good (zero : d = 0) := (post slots).2.1 ⟨tick.mpr zero, fit⟩ valid content
    have reject (nz : d ≠ 0) : run = publishSum slots span op (.Err .Unrepresentable) :=
      (post slots).1 (fun h => nz (tick.mp h.1))
    refine ⟨?_, ?_, ?_⟩
    · intro out next returned
      by_cases zero : d = 0
      · obtain ⟨_, forward, _⟩ := good zero
        obtain ⟨nextValid, number, rfl, eq, classified, _⟩ := forward _ returned
        refine ⟨nextValid, zero, stored number, rfl, eq, classified, ?_⟩
        simpa [toRational, RestatementView.value, RestatementView.coefficientValue, PublicClassificationSpec.coefficientValue]
          using DecimalClassification.classification _ _ _ _ classified
      · rw [reject zero, publishSum] at returned
        obtain ⟨err, converted, tail⟩ := NumberStorageProof.bind_returned returned
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
        refine ⟨valid, zero, fun text => ?_⟩
        rw [PowerDiagnostics.range_error text] at converted
        exact (Result.ok_injective converted).symm
    · intro nz text
      exact ⟨slots, by rw [reject nz, publishSum, PowerDiagnostics.range_error text, Std.bind_ok]⟩
    · intro zero
      obtain ⟨⟨v, eq⟩, forward, backward⟩ := good zero
      refine ⟨v, eq, forward, ?_⟩
      exact fun enough => backward (fun w same => by cases eq.symm.trans same; exact enough)
  refine ⟨last, r, ?_⟩
  cases r with
  | Ok f =>
    obtain ⟨answer, call, post⟩ := published
    have call' : StackExtract.aggregate_from_fixed (SumLink.fixed f) = .ok answer := call
    refine ⟨.Ok answer, folded, calculated, ?_, best, expose _ post⟩
    change Std.bind (StackExtract.aggregate_from_fixed (SumLink.fixed f))
      (fun v => .ok (core.result.Result.Ok v)) = .ok (core.result.Result.Ok answer)
    rw [call', Std.bind_ok]
  | Err err =>
    cases err
    exact ⟨.Err .Unrepresentable, folded, calculated, rfl, best, expose _ published⟩

def MeanResultPremise (span : Span) (op : Str) (q : ℚ) (s : Nat) (k t : Int)
    (run : SlotOutcome Value) : Prop :=
  let expected := decimalValue k t
  (withinRange q 2 s k →
    (Fits 76 expected →
      ∃ n v slots, run = .ok (.Ok (.Number n), slots) ∧ stored n = v ∧ toRational v = expected ∧
        DivisionNormalizeCanonical.Canonical (SumLink.decimal v.1) ∧ FullyClassified v) ∧
    (¬ Fits 76 expected → ProducesRejected span op run)) ∧
  (¬ withinRange q 2 s k → ProducesRejected span op run)

def Checks.classify : Prop :=
  ∀ {q : ℚ} {s : ℕ} {t z k : ℤ} {run : SlotOutcome Value} {span : Span} {op : Str},
    Rounded q 2 s k → MeanResultPremise span op q s k t run → 0 < s → s ≤ 38 → t = -(s : ℤ) → z.natAbs = 10 ^ 76 →
    |q * 10 ^ s - (z : ℚ) * 2| ≤ 1 →
    k = z ∧ (PairSuccess (decimalValue z t) run ↔ q * 10 ^ s = (z : ℚ) * 2) ∧
      (ProducesRejected span op run ↔ q * 10 ^ s ≠ (z : ℚ) * 2)

theorem classify : Checks.classify := by
  intro q s t z k run span op rounding answer pos small target magnitude close
  have same := nearest (z := z) rounding (by omega) close
  subst k
  have fit : Fits 76 (decimalValue z t) := by
    simpa only [target, one_mul] using size s pos small z magnitude 1 (.inl rfl)
  have tick : withinRange q 2 s z ↔ q * 10 ^ s = (z : ℚ) * 2 := by
    simp [withinRange, magnitude]
  have good := fun h => (answer.1 (tick.mpr h)).1 fit
  have bad := fun h => answer.2 (mt tick.mp h)
  refine ⟨rfl, ⟨?_, ?_⟩, ⟨?_, bad⟩⟩
  · rintro ⟨n, v, slots, ran, _, _, _⟩
    by_contra h
    obtain ⟨next, rejected⟩ := bad h
    rw [ran] at rejected
    cases Result.ok_injective rejected
  · intro h
    obtain ⟨n, v, slots, ran, fields, eq, _, classified⟩ := good h
    exact ⟨n, v, slots, ran, fields, eq, classified⟩
  · rintro ⟨next, rejected⟩ h
    obtain ⟨n, v, slots, ran, _⟩ := good h
    rw [ran] at rejected
    cases Result.ok_injective rejected

def Checks.inputs : Prop :=
  PublicClassificationPremises.Contracts → MedianPair.SelectionContracts → MedianPair.LeftMax →
  ∀ {s : ℕ}, 0 < s → s ≤ 38 → ∀ (t : I32), t.val = -(s : ℤ) →
  ∀ (z d : ℤ), z.natAbs = 10 ^ 76 → |d| ≤ 1 →
  let a := decimalValue (2*z) t.val
  let b := decimalValue d t.val
  ∃ (xs : Slice RootCall.value.Value) (low high : Number) (l h : StoredValue),
    NumericSlice xs [low, high] ∧ stored low = l ∧ stored high = h ∧ IsNarrow low ∧ IsNarrow high ∧
    [toRational l, toRational h].Perm [a, b] ∧ toRational l ≤ toRational h ∧
    FullyClassified l ∧ FullyClassified h ∧
    median_pair xs = .ok (high, some low) ∧
    ∀ (ys : List Number) vs, ys.Perm [low, high] → vs = ys.map stored →
      (vs.map toRational).Perm [a, b]

theorem inputs : Checks.inputs := by
  intro domain selection left s pos small t scale z d magnitude unit a b
  have make (c : U64) (e : ℤ) (negative : Bool)
      (lo : -(2 ^ 31 : ℤ) ≤ e) (hi : e < 2 ^ 31) :
      ∃ n : Number, IsNarrow n ∧ FullyClassified (stored n) ∧
        toRational (stored n) = (if negative then -1 else 1) * (c.val : ℚ) * (10 : ℚ) ^ e := by
    let exponent : I32 := ⟨BitVec.ofInt 32 e⟩
    have eq : exponent.val = e := BitVec.toInt_ofInt_eq_self (by decide) lo hi
    simpa only [eq] using narrow_example domain c exponent negative
  obtain ⟨x, nx, cx, xval⟩ : ∃ x : Number, IsNarrow x ∧ FullyClassified (stored x) ∧
      toRational (stored x) = a := by
    rcases (show z = 10 ^ 76 ∨ z = -(10 ^ 76) by omega) with rfl | rfl
    · obtain ⟨n, narrow, classified, eq⟩ := make 2#u64 (76 + t.val) false
        (by rw [scale]; omega) (by rw [scale]; omega)
      refine ⟨n, narrow, classified, eq.trans ?_⟩
      rw [show a = decimalValue (2 * 10 ^ 76) t.val from rfl, DivisionProof.decimalValue_eq,
        zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
      norm_num
      ring
    · obtain ⟨n, narrow, classified, eq⟩ := make 2#u64 (76 + t.val) true
        (by rw [scale]; omega) (by rw [scale]; omega)
      refine ⟨n, narrow, classified, eq.trans ?_⟩
      rw [show a = decimalValue (2 * -(10 ^ 76)) t.val from rfl, DivisionProof.decimalValue_eq,
        zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
      norm_num
      ring
  obtain ⟨y, ny, cy, yval⟩ : ∃ y : Number, IsNarrow y ∧ FullyClassified (stored y) ∧
      toRational (stored y) = b := by
    have bounds := abs_le.mp unit
    rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl | rfl | rfl
    · obtain ⟨n, narrow, classified, eq⟩ := make 1#u64 t.val true
        (by rw [scale]; omega) (by rw [scale]; omega)
      exact ⟨n, narrow, classified, by simpa [b, DivisionProof.decimalValue_eq] using eq⟩
    · obtain ⟨n, narrow, classified, eq⟩ := make 0#u64 t.val false
        (by rw [scale]; omega) (by rw [scale]; omega)
      exact ⟨n, narrow, classified, by simpa [b, DivisionProof.decimalValue_eq] using eq⟩
    · obtain ⟨n, narrow, classified, eq⟩ := make 1#u64 t.val false
        (by rw [scale]; omega) (by rw [scale]; omega)
      exact ⟨n, narrow, classified, by simpa [b, DivisionProof.decimalValue_eq] using eq⟩
  have witness (low high : Number) (nl : IsNarrow low) (nh : IsNarrow high)
      (cl : FullyClassified (stored low)) (ch : FullyClassified (stored high))
      (perm : [toRational (stored low), toRational (stored high)].Perm [a, b])
      (order : toRational (stored low) ≤ toRational (stored high)) :
      ∃ (xs : Slice RootCall.value.Value) (low high : Number) (l h : StoredValue),
        NumericSlice xs [low, high] ∧ stored low = l ∧ stored high = h ∧ IsNarrow low ∧ IsNarrow high ∧
        [toRational l, toRational h].Perm [a, b] ∧ toRational l ≤ toRational h ∧
        FullyClassified l ∧ FullyClassified h ∧ median_pair xs = .ok (high, some low) ∧
        ∀ (ys : List Number) vs, ys.Perm [low, high] → vs = ys.map stored →
          (vs.map toRational).Perm [a, b] := by
    let xs : Slice RootCall.value.Value := Slice.from [.Number low, .Number high] (by scalar_tac)
    have numeric : NumericSlice xs [low, high] := Slice.from_val _ _
    have call := MedianPair.two selection left xs low high (stored low) (stored high)
      numeric rfl rfl (.inr ⟨nl, nh⟩)
    refine ⟨xs, low, high, stored low, stored high, numeric, rfl, rfl, nl, nh, perm, order,
      cl, ch, by simpa only [ite_eq_left order] using call, ?_⟩
    intro ys vs p eq
    subst vs
    exact ((p.map stored).map toRational).trans perm
  rcases le_total (toRational (stored x)) (toRational (stored y)) with order | order
  · exact witness x y nx ny cx cy (by rw [xval, yval]) order
  · exact witness y x ny nx cy cx (by rw [yval, xval]; exact List.Perm.swap _ _ _) order

end
end Feelite.MeanBoundary

#print axioms Feelite.MeanBoundary.nearest
#print axioms Feelite.MeanBoundary.classify
#print axioms Feelite.MeanBoundary.pair
#print axioms Feelite.MeanBoundary.inputs
