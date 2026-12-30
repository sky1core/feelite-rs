import DecimalQuantizationDiscard
import DecimalQuantizationSpec

namespace Feelite.DecimalQuantizationProof

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Feelite.DecimalQuantizationPremises Feelite.DecimalQuantizationSpec feelite_decnum
open feelite_decnum.fixed_exact.normalized

private def halfOfDigits (top : Nat) (below : Bool) : Ordering :=
  if top < 5 then .lt else if top = 5 ∧ below = false then .eq else .gt

private theorem increment_from_digits (mode : quantize.RoundingMode) (negative : Bool)
    (lower : Nat) (top : U64) (below : Bool) :
    ∃ inc, quantize.quantize_increment mode negative (decide (lower % 2 = 1)) top below =
      .ok inc ∧ (if inc then lower + 1 else lower) =
        selectMagnitude mode negative lower (decide (top.val ≠ 0) || below)
          (halfOfDigits top.val below) := by
  by_cases hz : top.val = 0
  · have h : top = 0#u64 := UScalar.eq_of_val_eq hz
    subst top
    cases mode <;> cases below <;> cases negative <;>
      simp [quantize.quantize_increment, round.half_even_increment, selectMagnitude,
        halfOfDigits, Std.bind_ok]
  · have h : top ≠ 0#u64 := fun h => hz (congrArg UScalar.val h)
    by_cases hlt : top.val < 5
    · have hgt' : ¬ top > 5#u64 := by change ¬ 5 < top.val; omega
      have heq' : ¬ top = 5#u64 := fun he => by rw [he] at hlt; exact (by decide : ¬ (5#u64).val < 5) hlt
      cases mode <;> cases below <;> cases negative <;>
        simp [quantize.quantize_increment, round.half_even_increment, selectMagnitude,
          halfOfDigits, Std.bind_ok, h, hz, hlt, hgt', heq']
    · by_cases heq : top.val = 5
      · have h' : top = 5#u64 := UScalar.eq_of_val_eq heq
        subst top
        cases mode <;> cases below <;> cases negative <;>
          simp [quantize.quantize_increment, round.half_even_increment, selectMagnitude,
            halfOfDigits, Std.bind_ok]
      · have hgt : top > 5#u64 := by change 5 < top.val; omega
        have heq' : ¬ top = 5#u64 := fun he => heq (congrArg UScalar.val he)
        cases mode <;> cases below <;> cases negative <;>
          simp [quantize.quantize_increment, round.half_even_increment, selectMagnitude,
            halfOfDigits, Std.bind_ok, h, hz, hlt, heq, hgt, heq']

theorem roundedUnits_from_summary (mode : quantize.RoundingMode) (negative : Bool)
    {original gap lower : Nat} {top : U64} {below : Bool}
    (hGap : 1 ≤ gap) (hSummary : DiscardSummary original gap lower top.val below) :
    ∃ inc, quantize.quantize_increment mode negative (decide (lower % 2 = 1)) top below =
      .ok inc ∧ (if inc then lower + 1 else lower) =
        roundedUnits mode negative original (10 ^ gap) (Nat.pow_pos (by decide)) := by
  obtain ⟨inc, hInc, hSelect⟩ := increment_from_digits mode negative lower top below
  refine ⟨inc, hInc, hSelect.trans ?_⟩
  obtain ⟨low, hn, ht, hl, hb⟩ := hSummary
  let base := 10 ^ (gap - 1)
  let digits := top.val
  let remainder := digits * base + low
  have hbpos : 0 < base := Nat.pow_pos (by decide)
  have hpow : (10 : Nat)^gap = base * 10 := by
    change 10 ^ gap = 10 ^ (gap - 1) * 10
    rw [← pow_succ, show gap - 1 + 1 = gap by omega]
  change low < base at hl
  change digits < 10 at ht
  have hr : ∀ k : Nat, digits < k → remainder < base * k := by
    intro k hk
    calc
      _ < digits * base + base := Nat.add_lt_add_left hl _
      _ = (digits + 1) * base := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := by rw [Nat.mul_comm base k]; exact Nat.mul_le_mul_right _ (by omega)
  have hn' : original = (base * 10) * lower + remainder := by
    rw [hn]
    dsimp only [base, digits, remainder]
    ring
  have hHasRemainder : (remainder != 0) = (decide (digits ≠ 0) || below) := by
    change (!(remainder == 0)) = _
    rw [Bool.beq_eq_decide_eq, hb, ← Bool.decide_or]
    simp [remainder, Nat.add_eq_zero_iff, Nat.ne_of_gt hbpos, Bool.or_comm]
  have hCompare : compare (2 * remainder) (base * 10) = halfOfDigits digits below := by
    unfold halfOfDigits
    split
    · rename_i h
      exact Nat.compare_eq_lt.mpr (by have hk := hr 5 h; omega)
    · rename_i h
      split
      · rename_i he
        have hz : low = 0 := by simpa [hb] using he.2
        apply Nat.compare_eq_eq.mpr
        simp [remainder, he.1, hz]
        omega
      · rename_i he
        apply Nat.compare_eq_gt.mpr
        by_cases hd : digits = 5
        · have hlow : low ≠ 0 := by
            intro hl0
            exact he ⟨hd, by simp [hb, hl0]⟩
          rw [show remainder = 5 * base + low by simp [remainder, hd]]
          omega
        · have h6 : 6 * base ≤ digits * base := Nat.mul_le_mul_right _ (by omega)
          change base * 10 < 2 * (digits * base + low)
          omega
  rw [roundedUnits, hpow, hn', Nat.mul_add_div (by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt (hr 10 ht), Nat.mod_eq_of_lt (hr 10 ht), Nat.add_zero,
    hHasRemainder, hCompare]

theorem requiredResult_on_rounding (n : Nat) (source target : Int) (mode : quantize.RoundingMode)
    (negative : Bool) (hn : n ≠ 0) (h : source < target) :
    requiredResult n source target mode negative =
      exactValue (roundedUnits mode negative n (10 ^ (target - source).toNat)
        (Nat.pow_pos (by decide))) target negative := by
  unfold requiredResult
  simp only [ite_eq_right hn, ite_eq_right (not_le_of_gt h)]
  split
  · rename_i hfar
    generalize hg : (target - source).toNat = gap at *
    have hnSmall : n < (10 : Nat) ^ (gap - 1) :=
      (Nat.lt_pow_succ_log_self (b := 10) (by decide) n).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have he : (10 : Nat) ^ gap = 10 ^ (gap - 1) * 10 := by
      rw [← pow_succ, show gap - 1 + 1 = gap by omega]
    have hr : 2 * n < (10 : Nat) ^ gap := by rw [he]; omega
    have hr' : n < (10 : Nat) ^ gap := by omega
    rw [roundedUnits, Nat.div_eq_of_lt hr', Nat.mod_eq_of_lt hr',
      Nat.compare_eq_lt.mpr hr]
    have hNonzero : (n != 0) = true := bne_iff_ne.mpr hn
    rw [hNonzero]
  · rfl

private theorem exactValue_as_power (n : Nat) (e : Int) (negative : Bool) :
    exactValue n e negative =
      (if negative then -(n : ℚ) else (n : ℚ)) * (10 : ℚ) ^ e := by
  have powers : (10 : ℚ) ^ e = (10 : ℚ) ^ e.toNat / (10 : ℚ) ^ (-e).toNat := by
    rcases le_or_gt 0 e with nonneg | neg
    · have zero : (-e).toNat = 0 := by omega
      rw [zero, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg nonneg]
    · have zero : e.toNat = 0 := by omega
      have opposite : -e = ((-e).toNat : Int) := (Int.toNat_of_nonneg (by omega)).symm
      rw [zero, pow_zero, one_div, ← zpow_natCast, ← opposite, ← zpow_neg, neg_neg]
  by_cases hn : n = 0
  · subst n
    cases negative <;> simp [exactValue]
  · rw [exactValue, ite_eq_right hn, powers]
    cases negative <;> push_cast <;> simp [div_eq_mul_inv, mul_assoc]

private theorem exactValue_strip (c k : Nat) (e : Int) (negative : Bool) :
    exactValue c (e + k) negative = exactValue (c * 10 ^ k) e negative := by
  rw [exactValue_as_power, exactValue_as_power, zpow_add₀ (by decide : (10 : ℚ) ≠ 0),
    zpow_natCast]
  cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring

private theorem exponent_gap {source target : I64} (h : source.val ≤ target.val) :
    ∃ delta : I128,
      (core.convert.num.FromI128I64.from target - core.convert.num.FromI128I64.from source :
        Result I128) = .ok delta ∧ delta.val = target.val - source.val := by
  have hs := core.convert.num.FromI128I64.from_val_eq source
  have ht := core.convert.num.FromI128I64.from_val_eq target
  obtain ⟨delta, run, value⟩ := result_witness
    (IScalar.sub_spec (x := core.convert.num.FromI128I64.from target)
      (y := core.convert.num.FromI128I64.from source)
      (by rw [ht, hs]; scalar_tac) (by rw [ht, hs]; scalar_tac))
  exact ⟨delta, run, by rwa [ht, hs] at value⟩

private theorem quantize_store_correct {C : Type}
    (contracts : Contracts) (inst : Coefficient C) (value : C → Nat) (maxZeros : Nat)
    (strip : StripPaddingPremise value maxZeros inst.strip_padding)
    (store : ∀ c e neg, ∃ result, inst.into_decimal c e neg = .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = exactValue (value c) e.val neg)
    (c : C) (base : I64) (negative : Bool) :
    ∃ result,
      Std.bind (core.convert.num.FromI128I64.from core.num.I64.MAX -
        core.convert.num.FromI128I64.from base) (fun delta =>
        Std.bind (inst.strip_padding c (IScalar.hcast .U64 delta))
          (Std.uncurry fun reduced removed =>
            Std.bind (I64.Insts.CoreConvertFromU32.from removed) (fun increment =>
              inst.into_decimal reduced (core.num.I64.saturating_add base increment) negative))) =
        .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = exactValue (value c) base.val negative := by
  have max64 : core.num.I64.MAX.val = IScalar.max .I64 := by
    simp only [core.num.I64.MAX, IScalar.ofInt, IScalar.ofInt_val_eq, IScalar.max, I64.rMax,
      IScalarTy.numBits]
    decide
  have baseRange := base.hBounds
  obtain ⟨delta, deltaRun, deltaValue⟩ := exponent_gap
    (source := base) (target := core.num.I64.MAX) (by rw [max64]; scalar_tac)
  have inBounds : 0 ≤ delta.val ∧ delta.val ≤ UScalar.max .U64 := by
    rw [deltaValue, max64]
    scalar_tac
  obtain ⟨limit, limitRun, limitValue⟩ := result_witness
    (IScalar.hcast_inBounds_spec .U64 delta inBounds)
  obtain ⟨reduced, removed, stripRun, removedLe, _, coefficient, _, _⟩ := strip c limit
  have widen : FromU32Premise I64.Insts.CoreConvertFromU32.from := contracts.fromU32Holds
  obtain ⟨increment, incrementRun, incrementValue⟩ := widen removed
  let e := core.num.I64.saturating_add base increment
  have exponent : e.val = base.val + removed.val := by
    have upper : base.val + increment.val ≤ IScalar.max .I64 := by omega
    have lower : IScalar.min .I64 ≤ base.val + increment.val := by scalar_tac
    change (IScalar.saturating_add base increment).val = _
    unfold IScalar.saturating_add
    rw [min_eq_right upper, max_eq_right lower]
    change (BitVec.ofInt 64 (base.val + increment.val)).toInt = _
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by simpa [IScalar.min, I64.min, I64.numBits, IScalarTy.numBits] using lower) (by scalar_tac), incrementValue]
  obtain ⟨result, run, exact⟩ := store reduced e negative
  refine ⟨result, ?_, ?_⟩
  · have cast : IScalar.hcast .U64 delta = limit := Result.ok_injective limitRun
    simp only [Std.bind_ok, deltaRun, cast, stripRun, Std.uncurry_apply_pair, incrementRun]
    exact run
  · rw [exact, exponent, exactValue_strip, ← coefficient]

theorem quantize_nonzero {C : Type} (contracts : Contracts)
    (inst : decimal_discard.DiscardCoefficient C) (value : C → Nat)
    (modulus maxZeros : Nat) (wideEnough : 10 < modulus)
    (bounds : ∀ c, value c < modulus)
    (discard : ∀ c (places : U128), 1 ≤ places.val → value c ≠ 0 →
      ∃ retained discarded top below,
        inst.discard c places = .ok (retained, discarded) ∧
        discarded.top = .ok top ∧ discarded.below_top = .ok below ∧
        DiscardSummary (value c) places.val (value retained) top.val below)
    (odd : ∀ c, inst.is_odd c = .ok (decide (value c % 2 = 1)))
    (addOne : AddOnePremise value modulus inst.add_one)
    (strip : StripPaddingPremise value maxZeros inst.fixed_exactnormalizedCoefficientInst.strip_padding)
    (store : ∀ c e neg, ∃ result,
      inst.fixed_exactnormalizedCoefficientInst.into_decimal c e neg = .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = exactValue (value c) e.val neg)
    (words : Slice U64) (source target : I64) (mode : quantize.RoundingMode) (negative : Bool)
    (c : C) (read : inst.fixed_exactnormalizedCoefficientInst.read words = .ok c)
    (hNonzero : value c ≠ 0) :
    ∃ result, quantize.quantize inst words source target mode negative = .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = requiredResult (value c) source.val target.val mode negative := by
  unfold quantize.quantize
  rw [read, Std.bind_ok]
  by_cases coarser : source < target
  · rw [ite_eq_left coarser]
    have sourceLt : source.val < target.val := coarser
    obtain ⟨delta, deltaRun, deltaValue⟩ := exponent_gap (Int.le_of_lt sourceLt)
    obtain ⟨places, placesRun, placesVal⟩ := result_witness
      (IScalar.hcast_inBounds_spec .U128 delta (by rw [deltaValue]; scalar_tac))
    have cast : IScalar.hcast .U128 delta = places := Result.ok_injective placesRun
    have gap : places.val = (target.val - source.val).toNat := by omega
    obtain ⟨retained, discarded, top, below, discardRun, topRun, belowRun, summary⟩ :=
      discard c places (by omega) hNonzero
    obtain ⟨increase, increaseRun, units⟩ := roundedUnits_from_summary (mode := mode)
      (negative := negative) (hGap := by omega) (hSummary := summary)
    simp only [Std.lift, Std.bind_ok, deltaRun, cast, discardRun, Std.uncurry_apply_pair, odd, topRun, belowRun, increaseRun]
    have req : requiredResult (value c) source.val target.val mode negative =
        exactValue (if increase then value retained + 1 else value retained) target.val negative := by
      rw [requiredResult_on_rounding _ _ _ _ _ hNonzero sourceLt, ← gap, ← units]
    by_cases up : increase = true
    · have fits : value retained ≤ (modulus - 1) / 10 := by
        obtain ⟨low, eq, _, _, _⟩ := summary
        have le := Nat.le_mul_of_pos_right (value retained * 10 + top.val)
          (Nat.pow_pos (a := 10) (n := places.val - 1) (by decide))
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by have := bounds c; omega)
      obtain ⟨sum, carry, addRun, sumVal, _⟩ := addOne retained fits
      have sumFits : value retained + 1 < modulus := by omega
      rw [ite_eq_left up]
      simp! only [addRun, Std.bind_ok, Std.uncurry_apply_pair]
      obtain ⟨result, run, correct⟩ := quantize_store_correct contracts
        inst.fixed_exactnormalizedCoefficientInst value maxZeros strip store sum target negative
      refine ⟨result, run, ?_⟩
      rw [correct, sumVal, Nat.mod_eq_of_lt sumFits, req, ite_eq_left up]
    · rw [ite_eq_right up]
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      obtain ⟨result, run, correct⟩ := quantize_store_correct contracts
        inst.fixed_exactnormalizedCoefficientInst value maxZeros strip store retained target negative
      exact ⟨result, run,
        by rw [correct, req, ite_eq_right up]⟩
  · rw [ite_eq_right coarser, Std.bind_ok]
    obtain ⟨result, run, correct⟩ := quantize_store_correct contracts
      inst.fixed_exactnormalizedCoefficientInst value maxZeros strip store c source negative
    refine ⟨result, by simpa! only [Std.lift, Std.bind_ok, Std.uncurry_apply_pair] using run, ?_⟩
    rw [correct, requiredResult, ite_eq_right hNonzero, ite_eq_left (by exact Int.le_of_not_gt coarser)]

private theorem narrow_coefficient (n : NarrowDecimal) :
    coefficientValue (toFixed (.Narrow n)).coefficient = n.coefficient.val := by
  simp only [toFixed, coefficientValue, Array.make_val, List.foldr_cons, List.foldr_nil]
  have nBound := U128.lt_succ_max n.coefficient
  change n.coefficient.val < 2 ^ 128 at nBound
  have h : n.coefficient.val / 2 ^ 64 < 2 ^ 64 := by omega
  change n.coefficient.val % 2 ^ 64 % 2 ^ 64 +
    2 ^ 64 * (n.coefficient.val / 2 ^ 64 % 2 ^ 64 + 2 ^ 64 * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0))) =
      n.coefficient.val
  rw [Nat.mod_mod, Nat.mod_eq_of_lt h]
  simpa only [Nat.mul_zero, Nat.add_zero] using Nat.mod_add_div n.coefficient.val (2 ^ 64)

private def storedValue : StoredCoefficient → Nat
  | .Narrow c => c.val
  | .Wide c => coefficientValue c

set_option linter.unusedTactic false in
private theorem decimal_value (coefficient : StoredCoefficient) (exponent : I64) (negative : Bool) :
    ∃ out, StoredCoefficient.decimal coefficient exponent negative = .ok out ∧
      exactValue (coefficientValue (toFixed out).coefficient) (toFixed out).exponent.val
        (toFixed out).negative = exactValue (storedValue coefficient) exponent.val negative := by
  cases coefficient with
  | Wide c => exact ⟨.Wide ⟨c, exponent, negative⟩, rfl, rfl⟩
  | Narrow c =>
    by_cases zero : c = 0#u128
    · subst c
      refine ⟨.Narrow ⟨0#u128, 0#i64, false⟩, by with_unfolding_all rfl, ?_⟩
      rw [narrow_coefficient]
      rfl
    · refine ⟨.Narrow ⟨c, exponent, negative⟩, ?_, ?_⟩
      · unfold StoredCoefficient.decimal
        try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
        dsimp only
        split
        · exact (zero rfl).elim
        · rfl
      · rw [narrow_coefficient]
        rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem stored_from_wide (c : Uint256) :
    ∃ sc, StoredCoefficient.from_wide c = .ok sc ∧ storedValue sc = coefficientValue c := by
  obtain ⟨low, high, a, b, shape⟩ := List.length_eq_four.mp c.property
  unfold StoredCoefficient.from_wide
  try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide
  simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  split
  · split
    · obtain ⟨packed, run, value⟩ := coefficient_u128_correct low high
      refine ⟨.Narrow packed, ?_, ?_⟩
      · first
        | rw [run, Std.bind_ok]
        | have packedRun : _root_.feelite_decnum.decimal_limb.coefficient_u128 low high = .ok packed := by
            with_unfolding_all exact run
          rw [packedRun, Std.bind_ok]
      · rw [coefficientValue, shape]
        change packed.val = low.val + radix * (high.val + radix * (0 + radix * (0 + radix * 0)))
        simpa only [Nat.mul_zero, Nat.add_zero] using value
    · exact ⟨.Wide c, rfl, rfl⟩
  · exact ⟨.Wide c, rfl, rfl⟩

private theorem into_decimal64 (c : U64) (e : I64) (negative : Bool) :
    ∃ result, U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_decimal c e negative =
      .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = exactValue c.val e.val negative := by
  let widened := core.convert.num.FromU128U64.from c
  obtain ⟨out, run, value⟩ := decimal_value (.Narrow widened) e negative
  refine ⟨out, ?_, ?_⟩
  · change Std.bind (U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored c)
      (fun sc => StoredCoefficient.decimal sc e negative) = .ok out
    simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, Std.bind_ok]
    exact run
  · simpa only [storedValue, show widened.val = c.val from U64.cast_U128_val_eq c] using value

private theorem into_decimal128 (c : U128) (e : I64) (negative : Bool) :
    ∃ result, U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_decimal c e negative =
      .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = exactValue c.val e.val negative := by
  obtain ⟨out, run, value⟩ := decimal_value (.Narrow c) e negative
  refine ⟨out, ?_, value⟩
  change Std.bind (U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored c)
    (fun sc => StoredCoefficient.decimal sc e negative) = .ok out
  simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, Std.bind_ok]
  exact run

private theorem into_decimal256 (c : Uint256) (e : I64) (negative : Bool) :
    ∃ result, Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_decimal c e negative =
      .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative = exactValue (coefficientValue c) e.val negative := by
  obtain ⟨stored, make, magnitude⟩ := stored_from_wide c
  obtain ⟨out, run, value⟩ := decimal_value stored e negative
  refine ⟨out, ?_, value.trans (congrArg (fun n => exactValue n e.val negative) magnitude)⟩
  change Std.bind (StoredCoefficient.from_wide c) (fun sc => StoredCoefficient.decimal sc e negative) = .ok out
  rw [make, Std.bind_ok, run]

private theorem masked_odd {ty : UScalarTy} (c one zero : UScalar ty)
    (hOne : one.val = 1) (hZero : zero.val = 0) :
    (c &&& one != zero) = decide (c.val % 2 = 1) := by
  have eqZero : (c &&& one) = zero ↔ c.val % 2 = 0 := by
    rw [UScalar.eq_equiv, UScalar.val_and, hOne, hZero, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one c.val with even | odd
  · simp [eqZero.mpr even, even]
  · have ne : (c &&& one) ≠ zero := by simp [eqZero, odd]
    simp [ne, odd]

private theorem odd64 (c : U64) :
    U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd c =
      .ok (decide (c.val % 2 = 1)) := by
  simp only [U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd,
    Std.lift, Std.bind_ok, masked_odd c 1#u64 0#u64 rfl rfl]

private theorem odd128 (c : U128) :
    U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd c =
      .ok (decide (c.val % 2 = 1)) := by
  simp only [U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd,
    Std.lift, Std.bind_ok, masked_odd c 1#u128 0#u128 rfl rfl]

private theorem odd256 (c : Uint256) :
    Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd c =
      .ok (decide (coefficientValue c % 2 = 1)) := by
  obtain ⟨a, b, d, e, shape⟩ := List.length_eq_four.mp c.property
  simp! only [Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd,
    quantize.retained_coefficient_is_odd, Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, Std.lift, Std.bind_ok,
    masked_odd a 1#u64 0#u64 rfl rfl]
  have parity : coefficientValue c % 2 = a.val % 2 := by
    simp only [coefficientValue, shape, List.foldr_cons]
    rw [Nat.add_mod, Nat.mul_mod]
    simp
  rw [parity]

private theorem discard256 (contracts : Contracts) :
    DiscardPremise (fun c : Uint256 => coefficientValue c)
      Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard := by
  intro c places positive nonzero
  have contentsIn : c.to_slice.val = c.val := by simp [Array.to_slice]
  obtain ⟨⟨discarded, words⟩, run, width, top, below, topRun, belowRun, summary⟩ :=
    result_witness (discard_correct contracts c.to_slice places (contentsIn ▸ c.property)
      positive (contentsIn ▸ nonzero))
  have contents := Array.from_slice_val c words width
  refine ⟨Array.from_slice c words, discarded, top, below, ?_, topRun, belowRun, ?_⟩
  · simp only [Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard,
      Array.to_slice_mut, Std.lift, Std.bind_ok, Std.uncurry_apply_pair, run]
  · change DiscardSummary (wordsValue c.val) places.val
      (wordsValue (Array.from_slice c words).val) top.val below
    rw [contents]
    simpa only [contentsIn] using summary

theorem quantize_ref_correct (contracts : Contracts)
    (input : ExactDecimalRef) (target : I64) (mode : quantize.RoundingMode)
    (fits : input.coefficient.val.length ≤ 4)
    (zero : input.coefficient.val.length = 0 ↔ wordsValue input.coefficient.val = 0) :
    ∃ result, quantize.quantize_fixed input target mode = .ok result ∧
      exactValue (coefficientValue (toFixed result).coefficient) (toFixed result).exponent.val
        (toFixed result).negative =
        requiredResult (wordsValue input.coefficient.val) input.exponent.val target.val mode input.negative := by
  unfold quantize.quantize_fixed
  simp only [ExactDecimalRef.parts, Std.bind_ok, Std.uncurry_apply_pair]
  generalize width : input.coefficient.val.length = n
  have len : (Slice.len input.coefficient).val = n := width
  rw [len]
  match n with
  | 0 =>
    refine ⟨ExactDecimal.ZERO, rfl, ?_⟩
    rw [zero.mp width]
    with_unfolding_all rfl
  | 1 =>
    obtain ⟨c, read, value⟩ := read_u64_correct input.coefficient width
    obtain ⟨out, run, result⟩ := quantize_nonzero contracts
      U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient (fun c => c.val)
      radix 19 (by decide) (fun c => U64.lt_succ_max c)
      contracts.discard64 odd64 contracts.addOne64 contracts.stripPadding64 into_decimal64
      input.coefficient input.exponent target mode input.negative c read
      (by rw [value]; exact fun h => by have := zero.mpr h; omega)
    exact ⟨out, run, by simpa only [value] using result⟩
  | 2 =>
    obtain ⟨c, read, value⟩ := read_u128_correct input.coefficient width
    obtain ⟨out, run, result⟩ := quantize_nonzero contracts
      U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient (fun c => c.val)
      (radix ^ 2) 38 (by decide) (fun c => U128.lt_succ_max c)
      contracts.discard128 odd128 contracts.addOne128 contracts.stripPadding128 into_decimal128
      input.coefficient input.exponent target mode input.negative c read
      (by rw [value]; exact fun h => by have := zero.mpr h; omega)
    exact ⟨out, run, by simpa only [value] using result⟩
  | n + 3 =>
    obtain ⟨c, read, value⟩ := read_uint256_correct input.coefficient (by omega)
    obtain ⟨out, run, result⟩ := quantize_nonzero contracts
      Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient coefficientValue
      (radix ^ 4) 77 (by decide) (fun c => by
        have h := wordsValue_lt_radix c.val
        rw [c.property] at h
        exact h)
      (discard256 contracts) odd256 contracts.addOne256 contracts.stripPadding256 into_decimal256
      input.coefficient input.exponent target mode input.negative c read
      (by change wordsValue c.val ≠ 0; rw [value]; exact fun h => by omega)
    exact ⟨out, run, by simpa only [show coefficientValue c = wordsValue c.val from rfl, value]
      using result⟩

end Feelite.DecimalQuantizationProof
