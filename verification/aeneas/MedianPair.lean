import AggregateFields
import MedianRank
import SumLink
import DecimalClassification
import PublicClassificationProof

namespace Feelite.MedianPair

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open DecimalStorage (Fits)
open DivisionSpec (exactValue decimalValue)
open AggregateDecimalDownshiftSpec (signed)
open RootCall.value (Value)
open RootCall.eval.builtin_aggregate (median_pair)
open feelite.number (Number)

def EvenPair (xs : Slice Value) (ns : List Number) (vs : List StoredValue)
    (high low : Number) (h l : StoredValue) : Prop :=
  median_pair xs = .ok (high, some low) ∧ Selected ns vs high (some low) ∧
    ReadPair high (some low) h (some l) ∧ Middle (vs.map toRational) h (some l)

theorem even_bounded :
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch → DivisionLimbQuotientNarrow.IterCmpPremise →
  SelectionContracts → LeftMax →
  ∀ (xs : Slice Value) (ns : List Number) (vs : List StoredValue) (digits s : Nat) (t : I32),
    NumericSlice xs ns → vs = ns.map stored → 0 < ns.length → ns.length % 2 = 0 →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    (∀ v ∈ vs, Fits digits (toRational v)) → digits + s ≤ 76 → t.val = -(s : ℤ) →
    ∃ high low h l, EvenPair xs ns vs high low h l ∧
      let pair := [SumLink.decimal l.1, SumLink.decimal h.1]
      (∃ last n, DecimalMean.Prepared pair last n) ∧
      ∀ last n, DecimalMean.Prepared pair last n →
        ∃ k v, feelite_decnum.fixed_division.mean_quotient.calculate last t n = .ok (.Ok v) ∧
          DecimalMean.Rounded (toRational l + toRational h) 2 s k ∧
          exactValue v = decimalValue k t.val ∧
          DivisionNormalizeCanonical.Canonical v ∧ Fits 76 (exactValue v) := by
  intro groups p scratch cmp selection left xs ns vs digits s t numeric values pos parity reads fits space scale
  obtain ⟨high, low, h, l, run, selected, read, middle, bounds⟩ :=
    even selection left xs ns vs digits numeric values pos parity fits reads
  refine ⟨high, low, h, l, ⟨run, selected, read, middle⟩, ?_⟩
  let pair := [SumLink.decimal l.1, SumLink.decimal h.1]
  have valid : ∀ x ∈ pair, Fits digits (exactValue x) := by
    intro x hx
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (SumLink.decimal_value l.1).symm ▸ bounds l (by simp)
    · exact (SumLink.decimal_value h.1).symm ▸ bounds h (by simp)
  have sum : SumBandFoldSpec.total pair = toRational l + toRational h := by
    simp [pair, SumBandFoldSpec.total, SumLink.decimal_value, toRational]
  have result := DecimalMean.bounded groups p scratch cmp space t scale pair (by simp [pair]) (by norm_num [pair]) valid
  simpa only [pair, sum, List.length_cons, List.length_nil] using result


private theorem narrow_example (domain : PublicClassificationPremises.Contracts) (word : U64) (e : I32)
    (negative : Bool) :
    ∃ n : Number, IsNarrow n ∧ FullyClassified (stored n) ∧
      toRational (stored n) = (if negative then -1 else 1) * (word.val : ℚ) * (10 : ℚ) ^ e.val := by
  let fields : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal :=
    ⟨Array.make 4#usize [word, 0#u64, 0#u64, 0#u64], ⟨BitVec.ofInt 64 e.val⟩, negative⟩
  obtain ⟨classification, allowed, _⟩ := classifyNumber_holds domain fields.coefficient fields.exponent
  let n : Number := .Narrow ⟨narrowFlags negative classification, e, Array.make 2#usize [word, 0#u64]⟩
  have data : stored n = (fields, classification) := by
    cases negative <;> cases classification with
    | Ok => rfl
    | Err err => cases err <;> rfl
  have expEq : fields.exponent.val = e.val := by
    change (BitVec.ofInt 64 e.val).toInt = e.val
    exact BitVec.toInt_ofInt_eq_self (by decide) (by scalar_tac) (by scalar_tac)
  have valueEq : toRational (fields, classification) =
      (if negative then -1 else 1) * (word.val : ℚ) * (10 : ℚ) ^ e.val := by
    simp [toRational, RestatementView.value, RestatementView.coefficientValue, fields, expEq]
  refine ⟨n, trivial, ?_, data.symm ▸ valueEq⟩
  rw [data]
  refine ⟨allowed, ?_⟩
  simpa [toRational, RestatementView.value, RestatementView.coefficientValue, PublicClassificationSpec.coefficientValue]
    using DecimalClassification.classification fields.coefficient fields.exponent negative _ allowed

theorem overflow :
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
  DivisionLimbQuotientNarrow.IterCmpPremise →
  PublicClassificationPremises.Contracts → SelectionContracts → LeftMax → ∀ large unit : Bool,
    let a := signed (9 * 10 ^ 75) large
    let b := signed 1 unit
    ∃ (xs : Slice Value) (high low : Number) (h l : StoredValue),
      NumericSlice xs [low, high] ∧ IsNarrow low ∧ IsNarrow high ∧
      [toRational l, toRational h].Perm [a,b] ∧ [toRational l, toRational h].Perm [b,a] ∧
      toRational l ≤ toRational h ∧ Fits 76 (toRational l) ∧ Fits 76 (toRational h) ∧
      FullyClassified l ∧ FullyClassified h ∧
      ReadPair high (some low) h (some l) ∧ median_pair xs = .ok (high, some low) ∧
      DecimalMean.Excess [SumLink.decimal l.1, SumLink.decimal h.1] (a + b) := by
  intro groups p scratch cmp domain selection left large unit a b
  obtain ⟨x, nx, cx, valueX⟩ := narrow_example domain 9#u64 75#i32 large
  obtain ⟨y, ny, cy, valueY⟩ := narrow_example domain 1#u64 0#i32 unit
  have xEq : toRational (stored x) = a := by
    rw [valueX]
    cases large <;> norm_num [a, signed]
  have yEq : toRational (stored y) = b := by
    rw [valueY]
    cases unit <;> norm_num [b, signed]
  have fitA : Fits 76 (a : ℚ) := ⟨a, 0, by cases large <;> decide, by decide, by simp⟩
  have fitB : Fits 76 (b : ℚ) := ⟨b, 0, by cases unit <;> decide, by decide, by simp⟩
  have facts : Odd (a + b) ∧ 10 ^ 76 ≤ ((a + b) * 5).natAbs ∧
      ((a + b) * 5).natAbs < 2 ^ 256 := by
    dsimp [a, b]
    cases large <;> cases unit <;> decide
  have ordered {low high : Number} (nl : IsNarrow low) (nh : IsNarrow high)
      (cl : FullyClassified (stored low)) (ch : FullyClassified (stored high))
      (perm : [toRational (stored low), toRational (stored high)].Perm [a,b])
      (le : toRational (stored low) ≤ toRational (stored high)) :
      ∃ (xs : Slice Value) (high low : Number) (h l : StoredValue),
        NumericSlice xs [low, high] ∧ IsNarrow low ∧ IsNarrow high ∧
        [toRational l, toRational h].Perm [a,b] ∧ [toRational l, toRational h].Perm [b,a] ∧
        toRational l ≤ toRational h ∧ Fits 76 (toRational l) ∧ Fits 76 (toRational h) ∧
        FullyClassified l ∧ FullyClassified h ∧
        ReadPair high (some low) h (some l) ∧ median_pair xs = .ok (high, some low) ∧
        DecimalMean.Excess [SumLink.decimal l.1, SumLink.decimal h.1] (a+b) := by
    let xs : Slice Value := Slice.from [Value.Number low, Value.Number high] (by scalar_tac)
    have numeric : NumericSlice xs [low, high] := Slice.from_val _ _
    have call := two selection left xs low high _ _ numeric rfl rfl (.inr ⟨nl, nh⟩)
    rw [ite_eq_left le] at call
    have fit (q : ℚ) (mem : q ∈ [toRational (stored low), toRational (stored high)]) :
        Fits 76 q := by
      rcases List.mem_pair.mp (perm.mem_iff.mp mem) with rfl | rfl
      · exact fitA
      · exact fitB
    let inputs := [SumLink.decimal (stored low).1, SumLink.decimal (stored high).1]
    have valid : ∀ z ∈ inputs, Fits 76 (exactValue z) := by
      intro z mem
      rcases List.mem_pair.mp mem with rfl | rfl
      · simpa only [SumLink.decimal_value, toRational] using fit (toRational (stored low)) (by simp)
      · simpa only [SumLink.decimal_value, toRational] using fit (toRational (stored high)) (by simp)
    have sum : SumBandFoldSpec.total inputs = ((a+b : ℤ) : ℚ) := by
      change (inputs.map exactValue).sum = _
      simp only [inputs, List.map_cons, List.map_nil, SumLink.decimal_value]
      change [toRational (stored low), toRational (stored high)].sum = _
      rw [perm.sum_eq]
      simp
    exact ⟨xs, high, low, stored high, stored low, numeric, nl, nh, perm,
      perm.trans (List.Perm.swap _ _ _), le, fit _ (by simp), fit _ (by simp),
      cl, ch, ⟨rfl, rfl⟩, call,
      DecimalMean.odd_pair groups p scratch cmp rfl valid (a+b) sum facts.1 facts.2.1 facts.2.2⟩
  rcases le_total (toRational (stored x)) (toRational (stored y)) with le | le
  · exact ordered nx ny cx cy (by rw [xEq, yEq]) le
  · exact ordered ny nx cy cx (by rw [xEq, yEq]; exact List.Perm.swap _ _ _) le

end Feelite.MedianPair
#print axioms Feelite.MedianPair.lower_valid
#print axioms Feelite.MedianPair.select
#print axioms Feelite.MedianPair.central
#print axioms Feelite.MedianPair.odd
#print axioms Feelite.MedianPair.even
#print axioms Feelite.MedianPair.even_bounded
#print axioms Feelite.MedianPair.two
#print axioms Feelite.MedianPair.overflow
