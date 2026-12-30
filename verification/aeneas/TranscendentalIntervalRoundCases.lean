import TranscendentalIntervalRound
import RoundedIntervalStore

namespace Feelite.TranscendentalIntervalRoundCases

open Aeneas Aeneas.Std
open DivisionCorePremises (capacity)
open DivisionSpec (coefficientValue)
open TranscendentalIntervalKernelSpec
open feelite_decnum feelite_decnum.fixed_exp_log

def RoundExpCases : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted →
  SignedSumAccumulatorSpec.Comparison →
  ∀ (lower : W7) (decade : I128) (scale : I32) (positive : Bool),
    0 ≤ scale.val → scale.val ≤ 38 → -64 ≤ decade.val → decade.val ≤ 60 →
    let tick := halfEven (V lower) (10 ^ (100 - decade.val - scale.val).toNat)
    (positive = true → 10 ^ (38 + scale.val).toNat ≤ tick →
      round_exp lower decade scale positive = .ok (.Err .MagnitudeOverflow)) ∧
    (¬ (positive = true ∧ 10 ^ (38 + scale.val).toNat ≤ tick) →
      tick < capacity →
      ∃ stored, coefficientValue stored.coefficient = tick ∧
        stored.exponent.val = (if tick = 0 then 0 else -scale.val) ∧ stored.negative = false ∧
        round_exp lower decade scale positive =
          Std.bind (fixed_exact.normalized.FixedExactDecimal.without_padding stored)
            (fun y => .ok (.Ok y)))

theorem roundExpCases : RoundExpCases := by
  intro discard scaling comparison lower decade scale positive hs0 hs38 hd64 hd60
  dsimp only
  obtain ⟨tick, tickValue, run⟩ :=
    TranscendentalIntervalRound.roundExp discard scaling comparison lower decade scale positive hs0 hs38 hd64 hd60
  rw [tickValue] at run
  constructor
  · intro isPositive reachesLimit
    exact run.trans (ite_eq_left ⟨isPositive, reachesLimit⟩)
  · intro noOverflow fits
    obtain ⟨stored, storeRun, coeff, exponent, sign⟩ :=
      RoundedIntervalStore.stored_correct tick scale false (by decide) (tickValue ▸ fits)
    rw [tickValue] at coeff exponent
    exact ⟨stored, coeff, exponent, sign.trans (Bool.and_false _),
      by rw [run, ite_eq_right noOverflow, storeRun, Std.bind_ok]⟩

open private discardedPlaces from TranscendentalIntervalRound

theorem roundLogStore (discard : AggregateDecimalDownshiftSpec.Contracts)
    (value : Interval) (scale : I32) (negative : Bool) (hs0 : 0 ≤ scale.val)
    (hs38 : scale.val ≤ 38) :
    let tick := halfEven (V value.lo) (10 ^ (100 - scale.val).toNat)
    tick < capacity →
    ∃ stored,
      (do
        let discarded ← discarded_places 0#i128 scale
        let rounded ← rounded_lower value.lo discarded
        let fed ← store_rounded_interval rounded scale negative
        fixed_exact.normalized.FixedExactDecimal.without_padding fed) =
          fixed_exact.normalized.FixedExactDecimal.without_padding stored ∧
      coefficientValue stored.coefficient = tick ∧
      stored.exponent.val = (if tick = 0 then 0 else -scale.val) ∧
      stored.negative = (decide (tick ≠ 0) && negative) := by
  dsimp only
  intro fits
  obtain ⟨d, discardRun, dValue⟩ := discardedPlaces 0#i128 scale hs0 hs38 (by decide) (by decide)
  have places : d.val = (100 - scale.val).toNat := by
    simpa only [show (0#i128).val = 0 from rfl, sub_zero] using dValue
  have hd : 2 ≤ d.val := by rw [places]; omega
  obtain ⟨rounded, roundedRun, roundedValue⟩ := TranscendentalIntervalRound.roundedLower discard value.lo d hd
  rw [places] at roundedValue
  obtain ⟨stored, storeRun, coeff, exponent, sign⟩ :=
    RoundedIntervalStore.stored_correct rounded scale negative (by decide) (roundedValue ▸ fits)
  rw [roundedValue] at coeff exponent sign
  refine ⟨stored, ?_, coeff, exponent, sign⟩
  change Std.bind (discarded_places 0#i128 scale) (fun places =>
    Std.bind (rounded_lower value.lo places) (fun tick =>
      Std.bind (store_rounded_interval tick scale negative)
        fixed_exact.normalized.FixedExactDecimal.without_padding)) = _
  rw [discardRun, Std.bind_ok, roundedRun, Std.bind_ok, storeRun, Std.bind_ok]

#print axioms roundLogStore

#print axioms roundExpCases

end Feelite.TranscendentalIntervalRoundCases
