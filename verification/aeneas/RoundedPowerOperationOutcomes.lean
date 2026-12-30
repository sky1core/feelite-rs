import RoundedPowerOperationCoherence

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open feelite.eval.numeric (PowerDomainError)
open RoundedPowerDriver (Overflows Rounded)
open RestatementView (StoredValue stored ValidSlots)
open feelite.number (WideSlots)

inductive DomainRejection (base exponent : Option Number) : PowerDomainError → Prop where
  | fractional {ev : StoredValue} (e : Number) (exp : exponent = some e) (re : RestatementView.stored e = ev) (noninteger : ∀ k : ℤ, value ev ≠ (k : ℚ)) :
      DomainRejection base exponent .InvalidExponent
  | outOfRange {ev : StoredValue} (e : Number) (k : ℤ) (exp : exponent = some e) (re : RestatementView.stored e = ev) (integer : value ev = (k : ℚ))
      (large : 999999999 < |k|) : DomainRejection base exponent .InvalidExponent
  | zeroZero {bv ev : StoredValue} (b e : Number) (bas : base = some b) (rb : RestatementView.stored b = bv) (exp : exponent = some e) (re : RestatementView.stored e = ev)
      (baseZero : value bv = 0) (exponentZero : value ev = 0) :
      DomainRejection base exponent .ZeroZero
  | zeroNegative {bv ev : StoredValue} (b e : Number) (k : ℤ) (bas : base = some b) (rb : RestatementView.stored b = bv) (exp : exponent = some e) (re : RestatementView.stored e = ev)
      (baseZero : value bv = 0) (integer : value ev = (k : ℚ)) (inRange : |k| ≤ 999999999)
      (negative : k < 0) : DomainRejection base exponent .ZeroNegative

inductive ObservedFailure (base exponent : Option Number) (scale : DecimalScale)
    (span : Span) (f : Failure) : Prop where
  | domain (err : PowerDomainError) (why : DomainRejection base exponent err)
      (diagnostic : feelite.eval.numeric.PowerDomainError.failure err span = .ok f) :
      ObservedFailure base exponent scale span f
  | overflow {bv ev : StoredValue} (b e : Number) (k : ℤ) (bas : base = some b) (rb : RestatementView.stored b = bv) (exp : exponent = some e) (re : RestatementView.stored e = ev)
      (integer : value ev = (k : ℚ)) (inRange : |k| ≤ 999999999)
      (valid : value bv ≠ 0 ∨ 0 < k) (exceeds : Overflows scale.val (value bv ^ k))
      (diagnostic : feelite.eval.numeric.range_overflow span (toStr "**") = .ok f) :
      ObservedFailure base exponent scale span f

def CutoffInputs (base exponent : Option Number) : Prop :=
  ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
    base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧
    value ev = (k : ℚ) ∧ |k| ≤ 999999999 ∧ value bv ≠ 0 ∧ k ≠ 0


private noncomputable def rejected (span : Span) (err : PowerDomainError) (remaining : Usize)
    (slots : WideSlots) : Result ((Ended × Usize) × WideSlots) := do
  let diagnostic ← feelite.eval.numeric.PowerDomainError.failure err span
  .ok ((.failure diagnostic, remaining), slots)

private noncomputable def rejectedOverflow (span : Span) (remaining : Usize)
    (slots : WideSlots) : Result ((Ended × Usize) × WideSlots) := do
  let diagnostic ← feelite.eval.numeric.range_overflow span (toStr "**")
  .ok ((.failure diagnostic, remaining), slots)

private inductive Dispatch (base exponent : Option Number) (span : Span)
    (remaining : Usize) (slots : WideSlots) (result : Result ((Ended × Usize) × WideSlots)) : Prop where
  | missing (why : NullInputs base exponent) (eq : result = .ok ((.value none, remaining), slots)) :
      Dispatch base exponent span remaining slots result
  | reject (err : PowerDomainError) (why : DomainRejection base exponent err)
      (eq : result = rejected span err remaining slots) :
      Dispatch base exponent span remaining slots result
  | immediate (n : Number) (eq : result = .ok ((.value (some n), remaining), slots)) :
      Dispatch base exponent span remaining slots result
  | overflow (b e : Number) (k : ℤ) (bas : base = some b) (exp : exponent = some e)
      (integer : value (stored e) = (k : ℚ)) (inRange : |k| ≤ 999999999)
      (baseNonzero : value (stored b) ≠ 0)
      (eq : result = rejectedOverflow span remaining slots) : Dispatch base exponent span remaining slots result
  | certified (b e : Number) (k : ℤ) (bas : base = some b) (exp : exponent = some e)
      (integer : value (stored e) = (k : ℚ)) (inRange : |k| ≤ 999999999)
      (baseNonzero : value (stored b) ≠ 0) (exponentNonzero : k ≠ 0)
      (loop : RoundedPowerDriver.DriverResult)
      (eq : result = lifted loop) : Dispatch base exponent span remaining slots result

private theorem dispatch (target : OperationTarget)
    {slots : WideSlots} {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining : Usize}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20) :
    Dispatch base exponent span remaining slots (operate slots stops span base exponent scale remaining) := by
  obtain ⟨null, casesExponent⟩ := target slots stops span base exponent scale remaining hs hr
  cases exponent with
  | none => exact .missing (Or.inl rfl) (null rfl)
  | some e =>
    obtain ⟨fraction, large, domain⟩ := casesExponent e rfl trivial
    by_cases isInteger : ∃ k : ℤ, value (stored e) = (k : ℚ)
    · obtain ⟨k, integral⟩ := isInteger
      by_cases inRange : |k| ≤ 999999999
      · obtain ⟨nullBase, casesBase⟩ := domain k integral inRange
        cases base with
        | none =>
          exact .missing (Or.inr ⟨e, stored e, k, rfl, rfl, rfl, integral, inRange⟩) (nullBase rfl)
        | some b =>
          obtain ⟨zerozero, zeroNeg, zeroPos, exponentZero, general⟩ := casesBase b rfl trivial
          by_cases zero : value (stored b) = 0
          · rcases lt_trichotomy k 0 with neg | z | pos
            · exact .reject .ZeroNegative (.zeroNegative b e k rfl rfl rfl rfl zero integral inRange neg)
                (zeroNeg zero neg)
            · exact .reject .ZeroZero
                (.zeroZero b e rfl rfl rfl rfl zero (by simpa only [z, Int.cast_zero] using integral))
                (zerozero zero z)
            · obtain ⟨n, eq, _⟩ := zeroPos zero pos
              exact .immediate n eq
          · by_cases z : k = 0
            · obtain ⟨n, eq, _⟩ := exponentZero zero z
              exact .immediate n eq
            · rcases general zero z with ⟨_, _, eq, _⟩ | ⟨_, _, ⟨_, eq⟩ | ⟨_, n, eq, _⟩⟩
              · exact .certified b e k rfl rfl integral inRange zero z _ eq
              · exact .overflow b e k rfl rfl integral inRange zero eq
              · exact .immediate n eq
      · have gt := lt_of_not_ge inRange
        exact .reject .InvalidExponent (.outOfRange e k rfl rfl integral gt) (large k integral gt)
    · have noninteger : ∀ k : ℤ, value (stored e) ≠ (k : ℚ) := fun k eq => isInteger ⟨k, eq⟩
      exact .reject .InvalidExponent (.fractional e rfl rfl noninteger) (fraction noninteger)

private theorem rejected_observed {span : Span} {err : PowerDomainError}
    {remaining left : Usize} {slots out : WideSlots} {outcome : Ended}
    (observed : rejected span err remaining slots = .ok ((outcome, left), out)) :
    ∃ f, outcome = .failure f ∧ out = slots ∧
      feelite.eval.numeric.PowerDomainError.failure err span = .ok f := by
  unfold rejected at observed
  obtain ⟨f, ran, result⟩ := NumberStorageProof.bind_returned observed
  cases Result.ok_injective result
  exact ⟨f, rfl, rfl, ran⟩

private theorem rejected_overflow_observed {span : Span}
    {remaining left : Usize} {slots out : WideSlots} {outcome : Ended}
    (observed : rejectedOverflow span remaining slots = .ok ((outcome, left), out)) :
    ∃ f, outcome = .failure f := by
  unfold rejectedOverflow at observed
  obtain ⟨f, _, result⟩ := NumberStorageProof.bind_returned observed
  cases Result.ok_injective result
  exact ⟨f, rfl⟩

private theorem lifted_not_null {loop : RoundedPowerDriver.DriverResult} {left : Usize} {out : WideSlots} :
    lifted loop ≠ .ok ((.value none, left), out) := by
  intro observed
  unfold lifted at observed
  obtain ⟨⟨⟨e, _⟩, _⟩, _, ret⟩ := NumberStorageProof.bind_returned observed
  have impossible := congrArg (fun x : (Ended × Usize) × WideSlots => x.1.1) (Result.ok_injective ret)
  cases e <;> cases impossible

theorem operate_null_iff (target : OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining : Usize}
    (validSlots : ValidSlots slots)
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20) :
  (∃ left out, operate slots stops span base exponent scale remaining = .ok ((.value none, left), out) ∧ ValidSlots out) ↔
      NullInputs base exponent := by
  constructor
  · rintro ⟨left, out, observed, _⟩
    cases dispatch target (stops := stops) (span := span) (slots := slots)
      (base := base) (exponent := exponent) hs hr with
    | missing why _ => exact why
    | reject _ _ eq =>
      obtain ⟨_, impossible, _, _⟩ := rejected_observed (eq.symm.trans observed)
      cases impossible
    | immediate _ eq => cases Result.ok_injective (eq.symm.trans observed)
    | overflow _ _ _ _ _ _ _ _ eq =>
      obtain ⟨_, impossible⟩ := rejected_overflow_observed (eq.symm.trans observed)
      cases impossible
    | certified _ _ _ _ _ _ _ _ _ _ eq => exact False.elim (lifted_not_null (eq.symm.trans observed))
  · intro why
    obtain ⟨null, casesExponent⟩ := target slots stops span base exponent scale remaining hs hr
    rcases why with absent | ⟨e, ev, k, bas, exp, re, integer, inRange⟩
    · exact ⟨remaining, slots, null absent, validSlots⟩
    · obtain ⟨_, _, domain⟩ := casesExponent e exp trivial
      exact ⟨remaining, slots, (domain k (by rwa [re]) inRange).1 bas, validSlots⟩

theorem operate_observed_failure (target : OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {f : Failure}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (observed : operate slots stops span base exponent scale remaining = .ok ((.failure f, left), out)) :
  ValidSlots out ∧ (ObservedFailure base exponent scale span f) := by
  cases dispatch target (stops := stops) (span := span) (slots := slots)
    (base := base) (exponent := exponent) hs hr with
  | missing _ eq => cases Result.ok_injective (eq.symm.trans observed)
  | reject err why eq =>
    obtain ⟨_, same, outEq, diagnostic⟩ := rejected_observed (eq.symm.trans observed)
    cases same
    exact ⟨outEq.symm ▸ validSlots, .domain err why diagnostic⟩
  | immediate _ eq => cases Result.ok_injective (eq.symm.trans observed)
  | overflow b e k bas exp integer inRange nz _
  | certified b e k bas exp integer inRange nz _ _ _ =>
    have valid : value (stored b) ≠ 0 ∨ 0 < k := Or.inl nz
    rw [bas, exp] at observed
    obtain ⟨validOut, exceeds, diagnostic⟩ :=
      operate_allowed_failure target rfl rfl hs hr integer inRange valid validSlots observed
    exact ⟨validOut, .overflow b e k bas rfl exp rfl integer inRange valid exceeds diagnostic⟩

theorem operate_observed_cutoff (target : OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {outcome : Ended}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (observed : operate slots stops span base exponent scale remaining = .ok ((outcome, left), out))
    (cutoff : outcome = .stopped ∨ outcome = .limit) :
  ValidSlots out ∧ (CutoffInputs base exponent) := by
  refine ⟨operate_preserves_slots validSlots observed, ?_⟩
  cases dispatch target (stops := stops) (span := span) (slots := slots)
    (base := base) (exponent := exponent) hs hr with
  | missing _ eq =>
    rcases cutoff with rfl | rfl <;> cases Result.ok_injective (eq.symm.trans observed)
  | reject _ _ eq =>
    obtain ⟨_, impossible, _, _⟩ := rejected_observed (eq.symm.trans observed)
    rcases cutoff with rfl | rfl <;> cases impossible
  | immediate _ eq =>
    rcases cutoff with rfl | rfl <;> cases Result.ok_injective (eq.symm.trans observed)
  | overflow _ _ _ _ _ _ _ _ eq =>
    obtain ⟨_, impossible⟩ := rejected_overflow_observed (eq.symm.trans observed)
    rcases cutoff with rfl | rfl <;> cases impossible
  | certified b e k bas exp integer inRange nz kn _ _ =>
    exact ⟨b, e, stored b, stored e, k, bas, exp, rfl, rfl, integer, inRange, nz, kn⟩

theorem operate_observed_outcomes (target : OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {outcome : Ended}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (observed : operate slots stops span base exponent scale remaining = .ok ((outcome, left), out)) :
  ValidSlots out ∧ (match outcome with
    | .value none => NullInputs base exponent
    | .value (some n) =>
      ∃ nv, RestatementView.stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
        |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧ Rounded scale.val (value bv ^ k) (value nv) ∧
        ¬ Overflows scale.val (value bv ^ k) ∧ Classified nv
    | .failure f => ObservedFailure base exponent scale span f
    | .stopped | .limit => CutoffInputs base exponent) := by
  cases outcome with
  | value opt =>
    cases opt with
    | none =>
      have validOut := operate_preserves_slots validSlots observed
      exact ⟨validOut, (operate_null_iff target validSlots hs hr).1 ⟨left, out, observed, validOut⟩⟩
    | some n => exact operate_returned_number target hs hr validSlots observed
  | failure f => exact operate_observed_failure target hs hr validSlots observed
  | stopped => exact operate_observed_cutoff target hs hr validSlots observed (Or.inl rfl)
  | limit => exact operate_observed_cutoff target hs hr validSlots observed (Or.inr rfl)

#print axioms operate_null_iff
#print axioms operate_observed_failure
#print axioms operate_observed_cutoff
#print axioms operate_observed_outcomes

end Feelite.PowerOperation
