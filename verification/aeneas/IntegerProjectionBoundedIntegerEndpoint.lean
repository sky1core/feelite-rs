import IntegerProjectionFixedI64

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result
open IntegerProjectionSpec
open feelite_decnum

theorem iterationEndpoint_holds : Feelite.IntegerProjectionFinalStatementTypes.iterationEndpoint := by
  intro contracts x
  obtain ⟨op, hop, _⟩ := operand_correct contracts x
  have fixedRun := fixedI64_holds contracts x
  change (do
    let r ← operand x
    fixed_index.fixed_i64 r) = .ok (requiredFixedI64 x) at fixedRun
  rw [hop, bind_tc_ok] at fixedRun
  change ∃ result, (do
    let r ← operand x
    fixed_index.bounded_integer_endpoint r) = .ok result ∧ _
  rw [hop, bind_tc_ok, fixed_index.bounded_integer_endpoint, fixedRun, Std.bind_ok]
  let q := exactValue x
  by_cases fractional : q.den ≠ 1
  · have bad : requiredFixedI64 x = .Fractional := by
      unfold requiredFixedI64
      exact ite_eq_left fractional
    rw [bad]
    exact ⟨.Err .Fractional, rfl, fractional⟩
  have integral : q.den = 1 := not_ne_iff.mp fractional
  by_cases fits : -(2 ^ 63 : Int) ≤ q.num ∧ q.num < (2 ^ 63 : Int)
  · let n := I64.ofIntCore q.num fits
    have nv : n.val = q.num := I64.ofInt_val_eq fits
    have integer : requiredFixedI64 x = .Integer n := by
      unfold requiredFixedI64
      dsimp only
      rw [ite_eq_right fractional, dite_eq_left fits]
    rw [integer]
    let cap := fixed_index.bounded_integer_endpoint.LIMIT
    have cv : cap.val = 10 ^ 18 := by
      unfold cap fixed_index.bounded_integer_endpoint.LIMIT
      rfl
    have valid : cap ≠ IScalar.min .I64 := by scalar_tac
    obtain ⟨lo, negated, lv⟩ := ok_of_spec (IScalar.neg_step cap valid)
    change ∃ result, Std.bind (IScalar.neg cap) _ = .ok result ∧ _
    rw [negated, Std.bind_ok]
    by_cases above : lo < n
    · rw [ite_eq_left above]
      change lo.val < n.val at above
      by_cases below : n < cap
      · rw [ite_eq_left below]
        change n.val < cap.val at below
        refine ⟨_, rfl, ?_, by omega, by omega⟩
        change (n.val : ℚ) = q
        rw [nv, ← Rat.num_div_den q, integral]
        simp
      · rw [ite_eq_right below]
        change ¬ n.val < cap.val at below
        exact ⟨_, rfl, integral, .inr (by change (10 ^ 18 : Int) ≤ q.num; omega)⟩
    · rw [ite_eq_right above]
      change ¬ lo.val < n.val at above
      exact ⟨_, rfl, integral, .inl (by change q.num ≤ -(10 ^ 18 : Int); omega)⟩
  · have range : requiredFixedI64 x = .Range := by
      unfold requiredFixedI64
      dsimp only
      rw [ite_eq_right fractional, dite_eq_right fits]
    rw [range]
    exact ⟨_, rfl, integral, by
      change q.num ≤ -(10 ^ 18 : Int) ∨ (10 ^ 18 : Int) ≤ q.num
      omega⟩

end Feelite.IntegerProjectionProofs

#check Feelite.IntegerProjectionProofs.iterationEndpoint_holds
#print axioms Feelite.IntegerProjectionProofs.iterationEndpoint_holds

namespace Feelite.IntegerProjectionMapOrDischarged
open Aeneas Aeneas.Std

open Feelite.IntegerProjectionPremises
open Feelite.IntegerProjectionSpec (operand)
open Feelite.ExactComparisonPremiseModels Feelite.IntegerProjectionProofs

structure RemainingPremises : Prop where
  rPositionHolds : RPositionPremise extractedRPosition
  intrinsicHolds : IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  firstMutHolds : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut
  divWordHolds : DivWordPremise feelite_decnum.div_word.div_word_in_place

theorem mapOrHolds : MapOrPremise feelite_decnum.core.option.Option.map_or :=
  fun _ value _ _ => by cases value <;> rfl

theorem complete (p : RemainingPremises) : Contracts :=
  { mapOrHolds := mapOrHolds
    rPositionHolds := p.rPositionHolds
    intrinsicHolds := p.intrinsicHolds
    firstMutHolds := p.firstMutHolds
    divWordHolds := p.divWordHolds
  }

theorem remaining_iff_contracts : RemainingPremises ↔ Contracts :=
  ⟨complete, fun c =>
    ⟨c.rPositionHolds,
      c.intrinsicHolds,
      c.firstMutHolds,
      c.divWordHolds⟩⟩

theorem fixedI64 (p : RemainingPremises) :
    Feelite.IntegerProjectionFinalStatementTypes.FixedI64Target (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.fixed_i64 r) :=
  fixedI64_holds (complete p)

#print axioms fixedI64

theorem iterationEndpoint (p : RemainingPremises) :
    Feelite.IntegerProjectionFinalStatementTypes.IterationEndpointTarget (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.bounded_integer_endpoint r) :=
  iterationEndpoint_holds (complete p)

#print axioms iterationEndpoint

#print axioms mapOrHolds

end Feelite.IntegerProjectionMapOrDischarged
