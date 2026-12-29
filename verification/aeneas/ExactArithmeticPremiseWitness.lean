import ExactArithmeticWithNormalization
import Mathlib.Data.Finset.Max

namespace Feelite.ExactArithmeticPremiseWitness

open Aeneas Aeneas.Std
open Feelite

set_option linter.concreteInstances false

abbrev PremisesFor := ArithmeticNormalizeKernel.StandardLibraryContractsFor

private def B : Nat := 2^64

private theorem B_pos : 0 < B := by decide

private def addModel (a b : U64) (c : Bool) : Result (U64 × Bool) :=
  let n := a.val + b.val + RadixCombineChecked.bit c
  .ok (U64.ofNatCore (n % B) (Nat.mod_lt _ B_pos), decide (B ≤ n))

private theorem addModelHolds : RadixCombineChecked.CarryWord addModel := by
  intro a b c
  let n := a.val + b.val + RadixCombineChecked.bit c
  refine ⟨_, _, rfl, ?_⟩
  change n % B + B * RadixCombineChecked.bit (decide (B ≤ n)) = n
  have hb := U64.lt_succ_max b
  have ha := U64.lt_succ_max a
  change a.val < B at ha
  change b.val < B at hb
  have hc : RadixCombineChecked.bit c ≤ 1 := by cases c <;> decide
  have h2 : n < B + B := by dsimp [n]; omega
  by_cases h : B ≤ n
  · simp only [h, decide_true, RadixCombineChecked.bit, ite_true, Nat.mul_one]
    have hm : n % B = n - B := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, decide_false, RadixCombineChecked.bit, Bool.false_eq_true, ↓reduceIte,
      Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

private def subModel (a b : U64) (c : Bool) : Result (U64 × Bool) :=
  let rhs := b.val + RadixCombineChecked.bit c
  if h : a.val < rhs then
    .ok (U64.ofNatCore (a.val + B - rhs) (by
      have hb : b.val < B := U64.lt_succ_max b
      change a.val + B - rhs < B
      omega), true)
  else
    .ok (U64.ofNatCore (a.val - rhs) (by
      have ha := U64.lt_succ_max a
      exact (Nat.sub_le ..).trans_lt ha), false)

private theorem subModelHolds : RadixCombineChecked.BorrowWord subModel := by
  intro a b c
  let rhs := b.val + RadixCombineChecked.bit c
  have ha : a.val < B := U64.lt_succ_max a
  have hb : b.val < B := U64.lt_succ_max b
  have hc : RadixCombineChecked.bit c ≤ 1 := by cases c <;> decide
  change ∃ r next, subModel a b c = .ok (r, next) ∧
    r.val + b.val + RadixCombineChecked.bit c = a.val + B * RadixCombineChecked.bit next
  by_cases h : a.val < rhs
  · let r := U64.ofNatCore (a.val + B - rhs) (by
        change a.val + B - rhs < B
        omega)
    refine ⟨r, true, ?_, ?_⟩
    · unfold subModel
      rw [dite_eq_left h]
    · rw [Nat.add_assoc]
      change a.val + B - rhs + rhs = a.val + B * RadixCombineChecked.bit true
      rw [show RadixCombineChecked.bit true = 1 from rfl, Nat.mul_one]
      apply Nat.sub_add_cancel
      dsimp [rhs]
      omega
  · let r := U64.ofNatCore (a.val - rhs) (by
        change a.val - rhs < B
        omega)
    refine ⟨r, false, ?_, ?_⟩
    · unfold subModel
      rw [dite_eq_right h]
    · rw [Nat.add_assoc]
      change a.val - rhs + rhs = a.val + B * RadixCombineChecked.bit false
      rw [show RadixCombineChecked.bit false = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      exact Nat.sub_add_cancel (by omega)

private theorem mulBound (x y c w : U64) :
    x.val*y.val + c.val + w.val < B * B := by
  have hx : x.val < B := U64.lt_succ_max x
  have hy : y.val < B := U64.lt_succ_max y
  have hc : c.val < B := U64.lt_succ_max c
  have hw : w.val < B := U64.lt_succ_max w
  have hm : x.val * y.val ≤ (B - 1) * (B - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold B at *
  norm_num at *
  omega

private def mulModel (x y c w : U64) : Result (U64 × U64) :=
  let n := x.val*y.val + c.val + w.val
  .ok (U64.ofNatCore (n % B) (Nat.mod_lt _ B_pos),
    U64.ofNatCore (n / B) ((Nat.div_lt_iff_lt_mul B_pos).mpr (mulBound x y c w)))

private theorem mulModelHolds (x y c w : U64) :
    ∃ lo hi, mulModel x y c w = .ok (lo,hi) ∧
      lo.val + B * hi.val = x.val*y.val + c.val + w.val :=
  ⟨_, _, rfl, Nat.mod_add_div ..⟩
open Feelite.DivisionCorePremises
open Feelite.DivisionSpec

def powersDividing (w : U64) : Finset Nat :=
  (Finset.range 65).filter (fun k => 2 ^ k ∣ w.val)

private theorem powersNonempty (w : U64) : (powersDividing w).Nonempty :=
  ⟨0, by simp [powersDividing]⟩

private def trailingNat (w : U64) : Nat := (powersDividing w).max' (powersNonempty w)

private theorem trailing_mem (w : U64) : trailingNat w ≤ 64 ∧ 2 ^ trailingNat w ∣ w.val := by
  have h := Finset.max'_mem _ (powersNonempty w)
  simpa [powersDividing, trailingNat, Nat.lt_succ_iff] using h

private def trailingModel (w : U64) : U32 :=
  U32.ofNatCore (trailingNat w) (by have h := (trailing_mem w).1; scalar_tac)

private theorem trailing_correct (w : U64) : (trailingModel w).val ≤ 64 ∧
    ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ (trailingModel w).val := by
  simp only [trailingModel]
  refine ⟨(trailing_mem w).1, ?_⟩
  intro k hk
  constructor
  · intro hd
    have h : k ∈ powersDividing w := by simp [powersDividing, Nat.lt_succ_iff, hk, hd]
    exact Finset.le_max' _ _ h
  · intro he
    exact dvd_trans (pow_dvd_pow (2 : Nat) he) (trailing_mem w).2

open IteratorOrder

universe u v

private theorem exhausts_deterministic {It : Type u} {Item : Type v}
    (inst : core.iter.traits.iterator.Iterator It Item)
    (it : It) (xs ys : List Item)
    (hx : Exhausts inst it xs) (hy : Exhausts inst it ys) :
    xs = ys := by
  induction xs generalizing it ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_, hx⟩ := hx
      obtain ⟨_, hy, _⟩ := hy
      have h := Result.ok_injective (hx.symm.trans hy)
      have hn := congrArg Prod.fst h
      cases hn
  | cons x xs ih =>
    cases ys with
    | nil =>
      obtain ⟨_, hx, _⟩ := hx
      obtain ⟨_, hy⟩ := hy
      have h := Result.ok_injective (hx.symm.trans hy)
      have hn := congrArg Prod.fst h
      cases hn
    | cons y ys =>
      obtain ⟨ix, hx, hxs⟩ := hx
      obtain ⟨iy, hy, hys⟩ := hy
      have h := Result.ok_injective (hx.symm.trans hy)
      have hhead : x = y := Option.some.inj (congrArg Prod.fst h)
      have htail : ix = iy := congrArg Prod.snd h
      subst y
      subst iy
      rw [ih ix ys hxs hys]

private def CmpOutcome {Self Input Item RightIter : Type}
    (leftInst : core.iter.traits.iterator.Iterator Self Item)
    (rightInst : core.iter.traits.collect.IntoIterator Input Item RightIter)
    (ordInst : core.cmp.Ord Item) (left : Self) (right : Input)
    (order : Ordering) : Prop :=
  ∃ (rightIter : RightIter) (xs ys : List Item),
    rightInst.into_iter right = Result.ok rightIter ∧
    Exhausts leftInst left xs ∧ Exhausts rightInst.iteratorInst rightIter ys ∧
    compareLists ordInst.cmp xs ys = Result.ok order

private theorem cmpOutcome_unique {Self Input Item RightIter : Type}
    (leftInst : core.iter.traits.iterator.Iterator Self Item)
    (rightInst : core.iter.traits.collect.IntoIterator Input Item RightIter)
    (ordInst : core.cmp.Ord Item) (left : Self) (right : Input)
    (a b : Ordering) :
    CmpOutcome leftInst rightInst ordInst left right a →
    CmpOutcome leftInst rightInst ordInst left right b → a = b := by
  rintro ⟨ra, xs, ys, hIntoA, hxa, hya, hca⟩
    ⟨rb, xs', ys', hIntoB, hxb, hyb, hcb⟩
  have hr := Result.ok_injective (hIntoA.symm.trans hIntoB)
  subst rb
  have hx := exhausts_deterministic leftInst left xs xs' hxa hxb
  have hy := exhausts_deterministic rightInst.iteratorInst ra ys ys' hya hyb
  subst xs'
  subst ys'
  exact Result.ok_injective (hca.symm.trans hcb)

private noncomputable def iteratorCmpModel : IteratorCmpFn :=
  fun leftInst rightInst ordInst left right => by
    classical
    exact if h : ∃ order, CmpOutcome leftInst rightInst ordInst left right order then
      Result.ok (Classical.choose h)
    else Result.div

private theorem iteratorCmpModel_satisfies : IteratorCmpPremise iteratorCmpModel := by
  intro _ _ _ _ leftInst rightInst ordInst left right rightIter xs ys order hi hx hy ho
  have hw : CmpOutcome leftInst rightInst ordInst left right order :=
    ⟨rightIter, xs, ys, hi, hx, hy, ho⟩
  have he : ∃ o, CmpOutcome leftInst rightInst ordInst left right o := ⟨order, hw⟩
  dsimp only [iteratorCmpModel]
  rw [dite_eq_left he]
  rw [cmpOutcome_unique leftInst rightInst ordInst left right _ _ (Classical.choose_spec he) hw]

private def referenceOrdModel : ReferenceOrdFn := fun ordInst x y => ordInst.cmp x y

private theorem referenceOrdModel_satisfies : ReferenceOrdPremise referenceOrdModel := by
  intro _ ordInst x y
  rfl

def Satisfiable : Prop :=
  ∃ first cmp reference add subtract mul zeros search,
    PremisesFor first cmp reference add subtract mul zeros search

theorem premisesJointlySatisfiable : Satisfiable := by
  refine ⟨ExactDecimalArithmeticPremises.firstMutModel, iteratorCmpModel, referenceOrdModel, addModel, subModel, mulModel,
    (fun w => .ok (trailingModel w)),
      (fun p it state => SliceSearch.model p it.slice.val.length it state), ?_⟩
  refine ⟨?_, iteratorCmpModel_satisfies, referenceOrdModel_satisfies _, addModelHolds, subModelHolds, mulModelHolds,
    (fun w => ⟨trailingModel w, rfl, trailing_correct w⟩), SliceSearch.model_satisfies⟩
  intro s
  exact ⟨_, rfl, by split <;> intros <;> rfl⟩

abbrev ForActualFunctions := ArithmeticNormalizeKernel.StandardLibraryContracts

theorem preservesExactlyResidualFields :
    ForActualFunctions ↔ ExactArithmeticWithNormalization.RemainingPremises := Iff.rfl

#print axioms premisesJointlySatisfiable
#print axioms preservesExactlyResidualFields
end Feelite.ExactArithmeticPremiseWitness
