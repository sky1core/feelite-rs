import MedianPair
import AggregateTerms
import AggregateRestatement
import MedianComparator
import NumberComparison

namespace Feelite.MedianOrder

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open feelite.number (Number)
open RootCall.value (Value)
open feelite.eval.builtin_aggregate.aggregate_sort.sort.closure.Insts

noncomputable def comparator (x y : Number) : Result (Ordering × Unit) :=
  feelite.eval.builtin_aggregate.aggregate_sort.sort.closure.Insts.CoreOpsFunctionFnMutPairShared4Shared2NumberShared5Shared3NumberOrdering.call_mut () (x, y)

def InOrder (x y : Number) : Prop :=
  ∃ o, comparator x y = .ok (o, ()) ∧ o ≠ .gt

private theorem scaled (d : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal)
    (q : ℤ) (le : q ≤ d.exponent.val) :
    RestatementView.value d = (NumberCompareTarget.numeratorAt q d : ℚ) * 10 ^ q := by
  have eq : (10 : ℚ) ^ d.exponent.val =
      (10 : ℚ) ^ (d.exponent.val - q).toNat * 10 ^ q := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le),
      ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
  have same : RestatementView.coefficientValue d =
      NumberCompareTarget.coefficientValue d.coefficient.val := rfl
  simp only [RestatementView.value, NumberCompareTarget.numeratorAt, eq, same]
  cases d.negative <;> simp [mul_assoc]

private theorem scaled_order (a b : ℤ) (m : ℚ) (pos : 0 < m) :
    compare (Int.sign (a - b)) 0 = compare ((a : ℚ) * m) ((b : ℚ) * m) := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · have h : (a : ℚ) * m < (b : ℚ) * m :=
      mul_lt_mul_of_pos_right (by exact_mod_cast lt) pos
    rw [Int.sign_eq_neg_one_of_neg (sub_neg.mpr lt), compare_lt_iff_lt.mpr h]
    decide
  · simp
  · have h : (b : ℚ) * m < (a : ℚ) * m :=
      mul_lt_mul_of_pos_right (by exact_mod_cast gt) pos
    rw [Int.sign_eq_one_of_pos (sub_pos.mpr gt), compare_gt_iff_gt.mpr h]
    decide

theorem comparison :
    NumberMagnitude.Contracts → ∀ x y, (WideReads ∨ IsNarrow x ∧ IsNarrow y) →
      comparator x y = .ok (compare (toRational (stored x)) (toRational (stored y)), ()) := by
  intro contracts x y read
  obtain ⟨i, call, sign⟩ := NumberComparison.number_compare_correct contracts x y
    (fun notBoth => read.elim id (fun both => False.elim (notBoth both)))
  have run : comparator x y = .ok (compare i.val 0, ()) := by
    simp only [comparator, CoreOpsFunctionFnMutPairShared4Shared2NumberShared5Shared3NumberOrdering.call_mut,
      Std.uncurry_apply_pair, call, Std.bind_ok, lift]
    rfl
  let a := (stored x).1
  let b := (stored y).1
  let e := min a.exponent.val b.exponent.val
  change i.val = Int.sign (NumberCompareTarget.numeratorAt e a - NumberCompareTarget.numeratorAt e b) at sign
  change comparator x y = .ok (compare (RestatementView.value a) (RestatementView.value b), ())
  rw [run, sign, scaled a e (min_le_left ..), scaled b e (min_le_right ..),
    scaled_order _ _ _ (zpow_pos (by norm_num : (0 : ℚ) < 10) e)]

theorem ordered_iff :
    NumberMagnitude.Contracts → ∀ xs : List Number, (xs.length ≤ 1 ∨ WideReads ∨ ∀ n ∈ xs, IsNarrow n) →
      (xs.Pairwise InOrder ↔ (xs.map (toRational ∘ stored)).Pairwise (· ≤ ·)) := by
  intro contracts xs domain
  rw [List.pairwise_map]
  rcases domain with small | reads
  · cases xs with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest => simp at small
  · have agrees (x y : Number) (hx : x ∈ xs) (hy : y ∈ xs) :
        InOrder x y ↔ toRational (stored x) ≤ toRational (stored y) := by
      have domain : WideReads ∨ IsNarrow x ∧ IsNarrow y :=
        reads.imp_right fun narrow => ⟨narrow x hx, narrow y hy⟩
      simp [InOrder, comparison contracts x y domain, Result.ok.injEq, compare_le_iff_le]
    exact ⟨fun h => h.imp_of_mem (fun hx hy => (agrees _ _ hx hy).mp),
      fun h => h.imp_of_mem (fun hx hy => (agrees _ _ hx hy).mpr)⟩

theorem possible :
    NumberMagnitude.Contracts → ∀ xs : Slice Number,
      (xs.val.length ≤ 1 ∨ WideReads ∨ ∀ n ∈ xs.val, IsNarrow n) →
      ∃ ys : Slice Number, ys.val.Perm xs.val ∧ ys.val.Pairwise InOrder := by
  intro contracts xs domain
  let le (x y : Number) := decide (toRational (stored x) ≤ toRational (stored y))
  let sorted := xs.val.mergeSort le
  let ys := Slice.from sorted (by
    rw [show sorted = xs.val.mergeSort le from rfl, List.length_mergeSort]
    exact xs.property)
  have perm : ys.val.Perm xs.val := by
    simpa only [ys, Slice.from_val] using List.mergeSort_perm xs.val le
  have trans (a b c : Number) : le a b → le b c → le a c := by
    intro ab bc
    exact decide_eq_true (le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have either (a b : Number) : le a b || le b a := by
    rcases le_total (toRational (stored a)) (toRational (stored b)) with h | h <;> simp [le, h]
  have smallOrReaders : ys.val.length ≤ 1 ∨ WideReads ∨ ∀ n ∈ ys.val, IsNarrow n := by
    rcases domain with small | reads | narrow
    · exact Or.inl (perm.length_eq.le.trans small)
    · exact Or.inr (Or.inl reads)
    · exact Or.inr (Or.inr (fun n h => narrow n (perm.mem_iff.mp h)))
  refine ⟨ys, perm, (ordered_iff contracts _ smallOrReaders).mpr ?_⟩
  rw [List.pairwise_map]
  simp only [ys, Slice.from_val, sorted]
  exact (List.pairwise_mergeSort trans either _).imp fun h => of_decide_eq_true h


theorem central :
  MedianPair.SelectionContracts →
  ∀ (xs ys : Slice Value) (ns ms : List Number),
    NumericSlice xs ns → NumericSlice ys ms → ms.Perm ns → ms.Pairwise InOrder → 0 < ns.length →
    (ns.length % 2 = 0 → MedianPair.LeftMax) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ high low upper lowerValue,
      RootCall.eval.builtin_aggregate.median_pair ys = .ok (high, low) ∧
      ReadPair high low upper lowerValue ∧
      Middle (ns.map (toRational ∘ stored)) upper lowerValue ∧
      toRational upper ∈ ns.map (toRational ∘ stored) ∧
      (∀ v ∈ lowerValue, toRational v ∈ ns.map (toRational ∘ stored)) ∧
      (low = none ↔ ns.length % 2 = 1) := by
  intro contracts _ ys ns ms _ numeric perm _ pos mx reads
  have size := perm.length_eq
  have readMs : WideReads ∨ ∀ n ∈ ms, IsNarrow n :=
    reads.imp_right (fun narrow n hn => narrow n (perm.mem_iff.mp hn))
  obtain ⟨vs, high, low, upper, lowerValue, rfl, run, _, read, middle, u, l, parity⟩ :=
    MedianPair.central contracts ys ms numeric (size.symm ▸ pos) (by rwa [size]) readMs
  have valuePerm : ((ms.map stored).map toRational).Perm (ns.map (toRational ∘ stored)) := by
    rw [List.map_map]
    exact perm.map _
  refine ⟨high, low, upper, lowerValue, run, read,
    fun zs h sorted => middle zs (h.trans valuePerm.symm) sorted,
    valuePerm.mem_iff.mp u, fun v hv => valuePerm.mem_iff.mp (l v hv), ?_⟩
  rwa [size] at parity

end Feelite.MedianOrder
namespace Feelite.MedianOrder

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open RootCall.value (Value)
open feelite.number (Number)
open DecimalStorage (Fits)
open DivisionSpec (exactValue decimalValue)
open SumGroupsSpec (kept)
open RootCall.eval.builtin_aggregate (prepare_terms)

def EvenTerms : Prop :=
  ∀ (xs ys : Slice Value) (ns ms : List Number) (vs ws : List StoredValue),
    NumericSlice xs ns → NumericSlice ys ms → vs = ns.map stored → ws = ms.map stored →
    ms.Perm ns → ms.Pairwise InOrder → 0 < ns.length → ns.length % 2 = 0 →
    (∀ v ∈ vs, Fits 76 (toRational v)) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ high low h l, MedianPair.EvenPair ys ms ws high low h l ∧
      Middle (vs.map toRational) h (some l) ∧
      ∀ {V I : Type} (input : AggregateTerms.Input V I) (src : V),
        AggregateTerms.Reads input src [low, high] →
        ∃ zs out, prepare_terms input 2#usize src = .ok out ∧
          let ready := SumSpanRejectionSpec.Ready [SumLink.decimal l.1, SumLink.decimal h.1] zs out.val
          (∃ gs os, ready gs os) ∧
          ∀ gs os, ready gs os →
            let run := SumAcrossBandsSpec.Run ((kept os).headD SumBandFoldSpec.zero) (kept os).tail
            (∃ last, run last) ∧ (∃ n, AggregateTerms.Denominator n 2) ∧
            ∀ last n, run last → AggregateTerms.Denominator n 2 → ∀ (t : I32) (s : ℕ), t.val = -(s : ℤ) →
              ∃ k r, feelite_decnum.fixed_division.mean_quotient.calculate last t n = .ok r ∧
                DecimalMean.Rounded (toRational l + toRational h) 2 s k ∧
                DecimalMean.storedAt (toRational l + toRational h) 2 s k t.val
                  (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) ∧
                ∀ d, d + s ≤ 76 → Fits d (toRational l) → Fits d (toRational h) →
                  ∃ v, r = .Ok v ∧ exactValue v = decimalValue k t.val ∧
                    DivisionNormalizeCanonical.Canonical v ∧ Fits 76 (exactValue v)

theorem even_terms :
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
  DivisionLimbQuotientNarrow.IterCmpPremise → AggregateTerms.Sorts AggregateTerms.sortBy →
  MedianPair.SelectionContracts → MedianPair.LeftMax → EvenTerms := by
  intro groups p scratch cmp order selection left xs ys ns ms vs ws _ numeric values positions perm _ pos parity valid reads
  have size := perm.length_eq
  have readsMs : WideReads ∨ ∀ n ∈ ms, IsNarrow n :=
    reads.imp_right (fun narrow n mem => narrow n (perm.mem_iff.mp mem))
  have permValues : ws.Perm vs := by rw [positions, values]; exact perm.map stored
  obtain ⟨high,low,h,l,run,selected,read,middle,fits⟩ :=
    MedianPair.even selection left ys ms ws 76 numeric positions (size.symm ▸ pos)
      (size.symm ▸ parity) (fun v mem => valid v (permValues.mem_iff.mp mem)) readsMs
  refine ⟨high,low,h,l,⟨run,selected,read,middle⟩,
    fun zs hp sorted => middle zs (hp.trans (permValues.map toRational).symm) sorted,?_⟩
  intro V I input src enumerates
  have pairReads : WideReads ∨ ∀ n ∈ [low,high], IsNarrow n := by
    apply readsMs.imp_right
    intro narrow n mem
    obtain ⟨indices,i,j,_,_,highFound,lowFound⟩ := selected
    cases j with
    | none => exact lowFound.elim
    | some j =>
      rcases List.mem_pair.mp mem with rfl | rfl
      · exact narrow n (List.mem_of_getElem? lowFound)
      · exact narrow n (List.mem_of_getElem? highFound)
  have raw : AggregateTerms.raw [low,high] =
      [SumLink.decimal l.1, SumLink.decimal h.1] := by
    simp only [AggregateTerms.raw, List.map_cons, List.map_nil]
    rw [read.1, show stored low = l from read.2]
    rfl
  have bounds : ∀ x ∈ AggregateTerms.raw [low,high], Fits 76 (exactValue x) := by
    rw [raw]
    intro x mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · simpa only [SumLink.decimal_value, toRational] using fits l (by simp)
    · simpa only [SumLink.decimal_value, toRational] using fits h (by simp)
  obtain ⟨zs,out,prepared,_,_,_,ready,mean⟩ := AggregateTerms.aggregate groups p scratch cmp order
    enumerates 2#usize rfl (by simp) (by norm_num) bounds pairReads
  have total : SumBandFoldSpec.total (AggregateTerms.raw [low,high]) = toRational l + toRational h := by
    simp [raw,SumBandFoldSpec.total,SumLink.decimal_value,toRational]
  refine ⟨zs,out,prepared,by rwa [← raw],?_⟩
  intro gs os r
  rw [← raw] at r
  have parts := mean gs os r
  have result := parts.2.2
  rw [AggregateTerms.Means, total] at result
  refine ⟨parts.1.2.2.1, result.1, ?_⟩
  intro last n called den t s scale
  obtain ⟨k,r,returns,rounded,storedAt,bounded⟩ := result.2 last n called den t s scale
  refine ⟨k,r,returns,rounded,storedAt,fun d room lowFits highFits => bounded d room ?_⟩
  rw [raw]
  intro x mem
  rcases List.mem_pair.mp mem with rfl | rfl
  · simpa only [SumLink.decimal_value,toRational] using lowFits
  · simpa only [SumLink.decimal_value,toRational] using highFits

end Feelite.MedianOrder

#print axioms Feelite.MedianOrder.comparison
#print axioms Feelite.MedianOrder.ordered_iff
#print axioms Feelite.MedianOrder.possible
#print axioms Feelite.MedianOrder.central
#print axioms Feelite.MedianOrder.even_terms
