import RoundedPowerOperationOutcomes
import RoundedPowerPublication

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (stored ValidSlots)
open feelite.number (WideSlots)
open RoundedPowerDriver (Rounded Overflows rounded_existsUnique rounded_unique operate_number_publication)
open feelite.eval.numeric (PowerDomainError)

private def valueFromNumber (n : Number) : ℚ := value (stored n)

private inductive LogicalPower
  | null
  | reject (err : PowerDomainError)
  | quantity (q : ℚ)

private def integerPower (base : Option ℚ) (k : ℤ) : LogicalPower :=
  if |k| ≤ 999999999 then
    match base with
    | none => .null
    | some x =>
      if x = 0 ∧ k = 0 then .reject .ZeroZero
      else if x = 0 ∧ k < 0 then .reject .ZeroNegative
      else .quantity (x ^ k)
  else .reject .InvalidExponent

private noncomputable def logicalPower (base exponent : Option ℚ) : LogicalPower :=
  match exponent with
  | none => .null
  | some y => by
    classical
    exact if h : ∃ k : ℤ, y = (k : ℚ) then integerPower base (Classical.choose h)
      else .reject .InvalidExponent

private theorem logical_integer (base : Option ℚ) {y : ℚ} {k : ℤ}
    (integer : y = (k : ℚ)) : logicalPower base (some y) = integerPower base k := by
  classical
  have h : ∃ j : ℤ, y = (j : ℚ) := ⟨k, integer⟩
  have eq : Classical.choose h = k := by
    exact_mod_cast (Classical.choose_spec h).symm.trans integer
  simp only [logicalPower, dite_eq_left h, eq]

private theorem logical_null {base exponent : Option Number} (why : NullInputs base exponent) :
    logicalPower (base.map valueFromNumber) (exponent.map valueFromNumber) = .null := by
  rcases why with absent | ⟨e, ev, k, bas, exp, read, integral, inRange⟩
  · simp [absent, logicalPower]
  · cases read
    change value (stored e) = (k : ℚ) at integral
    simp only [bas, exp, Option.map_none, Option.map_some, valueFromNumber,
      logical_integer none integral, integerPower, inRange, ite_true]

private theorem logical_rejection {base exponent : Option Number} {err : PowerDomainError}
    (why : DomainRejection base exponent err) :
    logicalPower (base.map valueFromNumber) (exponent.map valueFromNumber) = .reject err := by
  classical
  cases why with
  | fractional e exp read noninteger =>
    cases read
    rw [exp, Option.map_some, valueFromNumber]
    have bad : ¬ ∃ k : ℤ, value (stored e) = (k : ℚ) := fun ⟨k, eq⟩ => noninteger k eq
    simp [logicalPower, bad]
  | outOfRange e k exp read integral large =>
    cases read
    rw [exp, Option.map_some, valueFromNumber, logical_integer _ integral]
    simp [integerPower, not_le.mpr large]
  | zeroZero b e bas rb exp re bz ez =>
    cases rb
    cases re
    have ez' : value (stored e) = ((0 : ℤ) : ℚ) := by simpa using ez
    simp only [bas, exp, Option.map_some, valueFromNumber, logical_integer _ ez']
    simp [integerPower, bz]
  | zeroNegative b e k bas rb exp re bz integral inRange neg =>
    cases rb
    cases re
    simp only [bas, exp, Option.map_some, valueFromNumber, logical_integer _ integral]
    simp [integerPower, bz, inRange, neg, ne_of_lt neg]

private theorem logical_quantity {base exponent : Option Number} {b e : Number} {k : ℤ}
    (bas : base = some b) (exp : exponent = some e) (integral : value (stored e) = (k : ℚ))
    (inRange : |k| ≤ 999999999) (valid : value (stored b) ≠ 0 ∨ 0 < k) :
    logicalPower (base.map valueFromNumber) (exponent.map valueFromNumber) = .quantity (value (stored b) ^ k) := by
  simp only [bas, exp, Option.map_some, valueFromNumber, logical_integer _ integral]
  rcases valid with nz | pos
  · simp [integerPower, inRange, nz]
  · simp [integerPower, inRange, ne_of_gt pos, not_lt.mpr pos.le]

private theorem rounded_exists (s : ℕ) (q : ℚ) : ∃ r, Rounded s q r := by
  obtain ⟨r, rounds, _⟩ := rounded_existsUnique s q
  exact ⟨r, rounds⟩

private noncomputable def logicalResult (span : Span) (s : ℕ) :
    LogicalPower → Result (Option ℚ ⊕ Failure)
  | .null => .ok (.inl none)
  | .reject err => do
    let f ← feelite.eval.numeric.PowerDomainError.failure err span
    .ok (.inr f)
  | .quantity q => by
    classical
    exact if Overflows s q then do
        let f ← feelite.eval.numeric.range_overflow span (toStr "**")
        .ok (.inr f)
      else .ok (.inl (some (Classical.choose (rounded_exists s q))))

private def toLogicalOutcome : Ended → Option (Option ℚ ⊕ Failure)
  | .value n => some (.inl (n.map valueFromNumber))
  | .failure f => some (.inr f)
  | .stopped | .limit => none

private theorem logical_result_of_observed (target : OperationTarget)
    {slots out : WideSlots} {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {outcome : Ended}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    (validSlots : ValidSlots slots)
    (run : operate slots stops span base exponent scale remaining = .ok ((outcome, left), out))
    (settled : Settled outcome) :
    ∃ observed, toLogicalOutcome outcome = some observed ∧
      logicalResult span scale.val (logicalPower (base.map valueFromNumber) (exponent.map valueFromNumber)) = .ok observed := by
  classical
  have proof := (operate_observed_outcomes target hs hr validSlots run).2
  cases outcome with
  | stopped => exact False.elim settled
  | limit => exact False.elim settled
  | value opt =>
    cases opt with
    | none => exact ⟨.inl none, rfl, by rw [logical_null proof]; rfl⟩
    | some n =>
      obtain ⟨nv, rn, b, e, bv, ev, k, bas, exp, rb, re, integral, inRange, valid, rounds, within, _⟩ := proof
      cases rn
      cases rb
      cases re
      refine ⟨.inl (some (value (stored n))), rfl, ?_⟩
      rw [logical_quantity bas exp integral inRange valid]
      simp only [logicalResult, ite_eq_right within,
        rounded_unique (Classical.choose_spec (rounded_exists scale.val (value (stored b) ^ k))) rounds]
  | failure f =>
    change ObservedFailure base exponent scale span f at proof
    refine ⟨.inr f, rfl, ?_⟩
    cases proof with
    | domain err why diagnostic =>
      rw [logical_rejection why]
      simp only [logicalResult, diagnostic, Std.bind_ok]
    | overflow b e k bas rb exp re integral inRange valid exceeds diagnostic =>
      cases rb
      cases re
      rw [logical_quantity bas exp integral inRange valid]
      simp only [logicalResult, ite_eq_left exceeds, diagnostic, Std.bind_ok]

def RepresentationAgreement (first second : Ended) : Prop :=
  (first = .value none ∧ second = .value none) ∨
  (∃ a b, first = .value (some a) ∧ second = .value (some b) ∧
    numberValue (stored a) = numberValue (stored b)) ∨
  (∃ f, first = .failure f ∧ second = .failure f)

private theorem agreement_of_logical_outcomes {first second : Ended}
    (sf : Settled first) (ss : Settled second)
    (same : toLogicalOutcome first = toLogicalOutcome second) :
    RepresentationAgreement first second := by
  cases first with
  | stopped => exact False.elim sf
  | limit => exact False.elim sf
  | failure f =>
    cases second with
    | stopped => exact False.elim ss
    | limit => exact False.elim ss
    | value b => simp [toLogicalOutcome] at same
    | failure g =>
      have eq : f = g := Sum.inr.inj (Option.some.inj same)
      exact Or.inr (Or.inr ⟨f, rfl, congrArg Ended.failure eq.symm⟩)
  | value a =>
    cases second with
    | stopped => exact False.elim ss
    | limit => exact False.elim ss
    | failure g => simp [toLogicalOutcome] at same
    | value b =>
      have eq : a.map valueFromNumber = b.map valueFromNumber := Sum.inl.inj (Option.some.inj same)
      cases a <;> cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · simp at eq
      · simp at eq
      · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, Option.some.inj eq⟩)

def RepresentationTarget (run : WideSlots → (ℕ → Bool) → Span → Option Number →
    Option Number → DecimalScale → Usize → Result ((Ended × Usize) × WideSlots)) : Prop :=
  ∀ slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ first second out₁ out₂,
    ValidSlots slots₁ → ValidSlots slots₂ →
    scale₁.val ≤ 38 → scale₂.val ≤ 38 →
    remaining₁.val ≤ 2 ^ 20 → remaining₂.val ≤ 2 ^ 20 →
    SameOptionValue base₁ base₂ → SameOptionValue exponent₁ exponent₂ →
    scale₁.val = scale₂.val →
    run slots₁ stops₁ span base₁ exponent₁ scale₁ remaining₁ = .ok ((first, left₁), out₁) →
    run slots₂ stops₂ span base₂ exponent₂ scale₂ remaining₂ = .ok ((second, left₂), out₂) →
    Settled first → Settled second →
    RepresentationAgreement first second

theorem operate_representation_agreement : OperationTarget → RepresentationTarget operate := by
  intro target slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ first second out₁ out₂ valid₁ valid₂ hs₁ hs₂ hr₁ hr₂
    base exponent scale run₁ run₂ settled₁ settled₂
  obtain ⟨a, va, ra⟩ := logical_result_of_observed target hs₁ hr₁ valid₁ run₁ settled₁
  obtain ⟨b, vb, rb⟩ := logical_result_of_observed target hs₂ hr₂ valid₂ run₂ settled₂
  change base₁.map valueFromNumber = base₂.map valueFromNumber at base
  change exponent₁.map valueFromNumber = exponent₂.map valueFromNumber at exponent
  rw [base, exponent, scale] at ra
  have eq : a = b := Result.ok_injective (ra.symm.trans rb)
  exact agreement_of_logical_outcomes settled₁ settled₂ (va.trans ((congrArg some eq).trans vb.symm))

def PublicationEquivalenceTarget (run : WideSlots → (ℕ → Bool) → Span → Option Number →
    Option Number → DecimalScale → Usize → Result ((Ended × Usize) × WideSlots)) : Prop :=
  ∀ slots₁ slots₂ stops₁ stops₂ span₁ span₂ base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ a b out₁ out₂,
    ValidSlots slots₁ → ValidSlots slots₂ →
    scale₁.val ≤ 38 → scale₂.val ≤ 38 →
    remaining₁.val ≤ 2 ^ 20 → remaining₂.val ≤ 2 ^ 20 →
    run slots₁ stops₁ span₁ base₁ exponent₁ scale₁ remaining₁ = .ok ((.value (some a), left₁), out₁) →
    run slots₂ stops₂ span₂ base₂ exponent₂ scale₂ remaining₂ = .ok ((.value (some b), left₂), out₂) →
    ValidSlots out₁ ∧ ValidSlots out₂ ∧
      (numberValue (stored a) = numberValue (stored b) → ((stored a).2 = .Ok () ↔ (stored b).2 = .Ok ()))

theorem returned_number_publication_equiv :
    OperationTarget → PublicationEquivalenceTarget operate := by
  intro target slots₁ slots₂ stops₁ stops₂ span₁ span₂ base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ a b out₁ out₂ valid₁ valid₂ hs₁ hs₂ hr₁ hr₂ run₁ run₂
  obtain ⟨validOut₁, v, read₁, _, _, _, ha⟩ := operate_number_publication target hs₁ hr₁ valid₁ run₁
  obtain ⟨validOut₂, w, read₂, _, _, _, hb⟩ := operate_number_publication target hs₂ hr₂ valid₂ run₂
  cases read₁
  cases read₂
  refine ⟨validOut₁, validOut₂, fun same => ?_⟩
  change value (stored a) = value (stored b) at same
  rw [same] at ha
  exact ha.trans hb.symm

end Feelite.PowerOperation

#print axioms Feelite.PowerOperation.operate_representation_agreement
#print axioms Feelite.PowerOperation.returned_number_publication_equiv
