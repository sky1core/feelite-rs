import Spec
import SpecIndependent
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Cast.Lemmas

namespace Feelite.ExactComparisonEquivalence

abbrev A := ExactComparisonSpec.Stored
abbrev B := DecimalComparisonSpec.Stored
abbrev OpA := ExactComparisonSpec.Operator
abbrev OpB := DecimalComparisonSpec.Operator

def toIndependent (x : A) : B where
  coefficient := x.coefficient
  coefficientInRange := x.coefficientFits
  exponent := x.exponent
  exponentAtLeastMin := x.exponentFits.1
  exponentAtMostMax := by
    have h := x.exponentFits.2
    change x.exponent ≤ 9223372036854775807
    change x.exponent < 9223372036854775808 at h
    omega
  sign := x.negative

def fromIndependent (x : B) : A where
  coefficient := x.coefficient
  coefficientFits := x.coefficientInRange
  exponent := x.exponent
  exponentFits := ⟨x.exponentAtLeastMin, by
    have h := x.exponentAtMostMax
    change x.exponent ≤ 9223372036854775807 at h
    change x.exponent < 9223372036854775808
    omega⟩
  negative := x.sign

theorem stored_left_inverse (x : A) : fromIndependent (toIndependent x) = x := by
  cases x
  rfl

theorem stored_right_inverse (x : B) : toIndependent (fromIndependent x) = x := by
  cases x
  rfl

theorem stored_bijective : Function.Bijective toIndependent :=
  ⟨fun _ _ h => by simpa only [stored_left_inverse] using congrArg fromIndependent h,
   fun y => ⟨fromIndependent y, stored_right_inverse y⟩⟩

def toOperator : OpA → OpB
  | .lt => .lt | .le => .le | .gt => .gt
  | .ge => .ge | .eq => .eq | .ne => .ne

def fromOperator : OpB → OpA
  | .lt => .lt | .le => .le | .gt => .gt
  | .ge => .ge | .eq => .eq | .ne => .ne

theorem operator_left_inverse (op : OpA) : fromOperator (toOperator op) = op := by
  cases op <;> rfl

theorem operator_right_inverse (op : OpB) : toOperator (fromOperator op) = op := by
  cases op <;> rfl

theorem operator_bijective : Function.Bijective toOperator :=
  ⟨fun _ _ h => by simpa only [operator_left_inverse] using congrArg fromOperator h,
   fun op => ⟨fromOperator op, operator_right_inverse op⟩⟩

private def signed (neg : Bool) (coefficient shift : Nat) : Int :=
  if neg then -((coefficient * 10 ^ shift : Nat) : Int)
  else ((coefficient * 10 ^ shift : Nat) : Int)

private theorem numerator_as_signed (q : Int) (x : A) :
    ExactComparisonSpec.numeratorAt q x = signed x.negative x.coefficient (x.exponent - q).toNat := by
  cases h : x.negative <;>
    simp [ExactComparisonSpec.numeratorAt, ExactComparisonSpec.signedCoefficient, signed, h, Nat.cast_mul, Nat.cast_pow]

private theorem clamp_comparison (negative otherNegative : Bool) (c d shift : Nat)
    (hd : d < 2 ^ 256) :
    compare (signed negative c shift) (signed otherNegative d 0) =
    compare (signed negative c (min 78 shift)) (signed otherNegative d 0) := by
  by_cases hs : shift ≤ 78
  · rw [min_eq_right hs]
  by_cases hz : c = 0
  · simp [hz, signed]
  have hc : 1 ≤ c := by omega
  have hsmall : d < (10 : Nat) ^ 78 :=
    Nat.lt_trans hd (by decide)
  have hb : (10 : Nat) ^ 78 ≤ 10 ^ shift :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : d < c * 10 ^ shift := by
    have hmul := Nat.mul_le_mul_right (10 ^ shift) hc
    simp only [Nat.one_mul] at hmul
    omega
  have h2 : d < c * 10 ^ 78 := by
    have hmul := Nat.mul_le_mul_right (10 ^ 78) hc
    simp only [Nat.one_mul] at hmul
    omega
  rw [min_eq_left (by omega : 78 ≤ shift)]
  cases negative <;> cases otherNegative <;>
    simp only [signed, Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
  · rw [Int.compare_eq_gt.mpr (by omega), Int.compare_eq_gt.mpr (by omega)]
  · rw [Int.compare_eq_gt.mpr (by omega), Int.compare_eq_gt.mpr (by omega)]
  · rw [Int.compare_eq_lt.mpr (by omega), Int.compare_eq_lt.mpr (by omega)]
  · rw [Int.compare_eq_lt.mpr (by omega), Int.compare_eq_lt.mpr (by omega)]

private theorem common_comparison (x y : A) :
    let q := min x.exponent y.exponent
    let sx := (x.exponent - q).toNat
    let sy := (y.exponent - q).toNat
    compare (signed x.negative x.coefficient sx) (signed y.negative y.coefficient sy) =
      compare (signed x.negative x.coefficient (min 78 sx))
        (signed y.negative y.coefficient (min 78 sy)) := by
  dsimp only
  rcases Int.le_total x.exponent y.exponent with h | h
  · rw [min_eq_left h]
    simp only [Int.sub_self, Int.toNat_zero, Nat.min_zero]
    rw [← Int.compare_swap, ← Int.compare_swap
      (signed y.negative y.coefficient (min 78 (y.exponent - x.exponent).toNat))
      (signed x.negative x.coefficient 0)]
    rw [clamp_comparison _ _ _ _ _ x.coefficientFits]
  · rw [min_eq_right h]
    simp only [Int.sub_self, Int.toNat_zero, Nat.min_zero]
    exact clamp_comparison _ _ _ _ _ y.coefficientFits

private def relation (op : OpA) (o : Ordering) : Bool :=
  match op with
  | .lt => decide (o = .lt)
  | .le => decide (o ≠ .gt)
  | .gt => decide (o = .gt)
  | .ge => decide (o ≠ .lt)
  | .eq => decide (o = .eq)
  | .ne => decide (o ≠ .eq)

private theorem original_bits (op : OpA) (x y : A) :
    ExactComparisonSpec.compareExact op x y =
      relation op (compare (ExactComparisonSpec.numeratorAt (min x.exponent y.exponent) x)
        (ExactComparisonSpec.numeratorAt (min x.exponent y.exponent) y)) := by
  cases op <;>
    simp [ExactComparisonSpec.compareExact, relation, Int.compare_eq_lt, Int.compare_eq_gt]

private theorem independent_bits (op : OpA) (x y : A) :
    let q := min x.exponent y.exponent
    DecimalComparisonSpec.referenceResult (toOperator op) (toIndependent x) (toIndependent y) =
      relation op (compare
        (signed x.negative x.coefficient (min 78 (x.exponent - q).toNat))
        (signed y.negative y.coefficient (min 78 (y.exponent - q).toNat))) := by
  cases op <;>
    simp [DecimalComparisonSpec.referenceResult, toOperator, toIndependent, signed, relation,
      Int.compare_eq_lt, Int.compare_eq_gt]

theorem compare_exact_iff (op : OpA) (x y : A) :
    ExactComparisonSpec.compareExact op x y =
      DecimalComparisonSpec.referenceResult (toOperator op) (toIndependent x) (toIndependent y) := by
  rw [original_bits, independent_bits, numerator_as_signed, numerator_as_signed, common_comparison]

def transport (execute : OpA → A → A → Option Bool) : OpB → B → B → Option Bool :=
  fun op x y => execute (fromOperator op) (fromIndependent x) (fromIndependent y)

theorem target_iff (execute : OpA → A → A → Option Bool) :
    ExactComparisonSpec.CorrectComparison execute ↔ DecimalComparisonSpec.Target (transport execute) := by
  constructor
  · intro h op x y
    rw [transport, h, compare_exact_iff,
      operator_right_inverse, stored_right_inverse, stored_right_inverse]
  · intro h op x y
    have r := h (toOperator op) (toIndependent x) (toIndependent y)
    simpa only [transport, operator_left_inverse, stored_left_inverse, compare_exact_iff] using r

private def aConst (c : Nat) (e : Int) (neg : Bool)
    (hc : c < 2 ^ 256 := by decide)
    (he : -(2 ^ 63 : Int) ≤ e ∧ e < (2 ^ 63 : Int) := by decide) : A :=
  ⟨c, e, neg, hc, he⟩

private def bConst (c : Nat) (e : Int) (neg : Bool)
    (hc : c < DecimalComparisonSpec.coefficientLimit := by decide)
    (hlo : DecimalComparisonSpec.minExponent ≤ e := by decide)
    (hhi : e ≤ DecimalComparisonSpec.maxExponent := by decide) : B :=
  ⟨c, hc, e, hlo, hhi, neg⟩

theorem case_7_both :
    ExactComparisonSpec.compareExact .eq (aConst 1 0 false) (aConst 10 (-1) false) = true ∧
    DecimalComparisonSpec.referenceResult .eq
      (bConst 1 0 false) (bConst 10 (-1) false) = true := by
  decide

theorem case_8_both :
    ExactComparisonSpec.compareExact .ne (aConst 1 0 false) (aConst 1 1 false) = true ∧
    DecimalComparisonSpec.referenceResult .ne
      (bConst 1 0 false) (bConst 1 1 false) = true := by
  decide

theorem case_9_both :
    ExactComparisonSpec.compareExact .lt (aConst 1 0 false) (aConst 1 1 false) = true ∧
    DecimalComparisonSpec.referenceResult .lt
      (bConst 1 0 false) (bConst 1 1 false) = true := by
  decide

theorem case_10_both :
    ExactComparisonSpec.compareExact .lt (aConst 1 1 false) (aConst 1 0 false) = false ∧
    DecimalComparisonSpec.referenceResult .lt
      (bConst 1 1 false) (bConst 1 0 false) = false := by
  decide

theorem case_17_both :
    ExactComparisonSpec.compareExact .lt (aConst 1 77 false) (aConst (2 ^ 256 - 1) 0 false) = true ∧
    DecimalComparisonSpec.referenceResult .lt
      (bConst 1 77 false) (bConst (2 ^ 256 - 1) 0 false) = true := by
  decide

theorem case_18_both :
    ExactComparisonSpec.compareExact .lt (aConst 1 78 false) (aConst (2 ^ 256 - 1) 0 false) = false ∧
    DecimalComparisonSpec.referenceResult .lt
      (bConst 1 78 false) (bConst (2 ^ 256 - 1) 0 false) = false := by
  decide

#print axioms stored_left_inverse
#print axioms stored_right_inverse
#print axioms stored_bijective
#print axioms operator_left_inverse
#print axioms operator_right_inverse
#print axioms operator_bijective
#print axioms numerator_as_signed
#print axioms clamp_comparison
#print axioms common_comparison
#print axioms original_bits
#print axioms independent_bits
#print axioms compare_exact_iff
#print axioms target_iff

#print axioms case_7_both
#print axioms case_8_both
#print axioms case_9_both
#print axioms case_10_both
#print axioms case_17_both
#print axioms case_18_both

end Feelite.ExactComparisonEquivalence
