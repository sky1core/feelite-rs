import SampleRatioLeaves
import MeanKernelModel

namespace Feelite.SampleRatioLeaves

open Aeneas Aeneas.Std Result
open feelite_decnum
open DivisionCorePremises (cmpRevWords)
open DivisionSpec (FixedExactDecimal)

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

theorem jointlySatisfiable :
    ∃ (N W : Type) (mean : MeanOperations N), ∃ carry borrow intoIter iterCmp orderingEq view,
      ∃ (wideGet : W → Result U128) (wideNew : U128 → Result (Option W))
      (thenSome : Bool → FixedExactDecimal → Result (Option FixedExactDecimal)),
      ArithmeticFor mean carry borrow intoIter iterCmp orderingEq view wideGet wideNew ∧
      (∃ remove, SumGroupsSpec.PaddingFor remove mean.absDiff mean.fromU32) ∧
      (∀ b v, thenSome b v = ok (if b then some v else none)) := by
  obtain ⟨N, search, absDiff, fromU32, multiply, get, new,
    reserve, truncate, first, isGt, isEq, zeros, divide, separate, firstMut, shared⟩ :=
    MeanKernelModel.satisfiable
  let mean : MeanOperations N :=
    ⟨search, absDiff, fromU32, multiply, get, new,
      reserve, truncate, first, isGt, isEq, zeros, divide, separate, firstMut⟩
  let W := { d : U128 // 0 < d.val }
  let wideGet (n : W) := ok n.val
  let wideNew (d : U128) : Result (Option W) := if h : 0 < d.val then ok (some ⟨d, h⟩) else ok none
  have nonzero : SampleRatioCompose.NonZeroFor wideGet wideNew := by
    refine ⟨fun n => ⟨n.val, rfl, n.property⟩, ?_⟩
    intro d h
    have pos := Nat.pos_of_ne_zero h
    exact ⟨⟨d, pos⟩, by simp [wideNew, pos], rfl⟩
  refine ⟨N, W, mean, addModel, subModel, core.slice.Slice.iter_mut, cmpRevWords,
    (fun a b => .ok (decide (a = b))),
    (fun v => .ok (alloc.vec.Vec.deref_mut v)), wideGet, wideNew,
    (fun b v => .ok (if b then some v else none)), ?_, ?_, fun _ _ => rfl⟩
  · exact {
      shared := shared
      carry := addModelHolds
      borrow := subModelHolds
      intoIter := fun _ => rfl
      iterCmp := fun _ _ _ _ _ => rfl
      orderingEq := fun _ _ => rfl
      view := MeanFinish.possible
      nonzero := nonzero
    }
  · exact ⟨DecimalPadding.model DivisionSpec.coefficientValue DivisionCorePremises.encode256,
      DecimalPadding.model_removesZeros _ _ DivisionCorePremises.coefficientValue_lt
        (fun _ => DivisionCorePremises.coefficientValue_encode256),
      shared.absDiff, shared.fromU32⟩

#print axioms jointlySatisfiable

end Feelite.SampleRatioLeaves
