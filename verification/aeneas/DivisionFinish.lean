import DivisionWordOperations
import DivisionCarry
import DivisionIncrement
import DivisionQuantumArithmetic

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division

def NormalizationTrace (value : ℚ) (r : RawDivisionResult) : Prop :=
  ∃ n : Uint256, ∃ e : I128, ∃ negative : Bool,
    ExponentInNormalizeDomain e.val ∧ normalizationValue n e negative = value ∧
    wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e negative = .ok r

def RoundedResultFor (value : ℚ) (r : RawDivisionResult) : Prop :=
  ResultForValue value (resultView r) ∧ (∀ stored, r = .Ok stored → NormalizationTrace value r)

theorem roundedResultAtNormalize (c : Contracts) (n : Uint256) (e : I128) (negative : Bool)
    (h : ExponentInNormalizeDomain e.val) (v : ℚ) (hv : normalizationValue n e negative = v) :
    ∃ r, wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e negative = .ok r ∧ RoundedResultFor v r := by
  obtain ⟨r, hr, result⟩ := result_correct c n e negative h
  exact ⟨r, hr, hv ▸ result, fun _ _ => ⟨n, e, negative, h, hv, hr⟩⟩

theorem roundedResultError (value : ℚ) (h : ¬ FitsStorage value) :
    RoundedResultFor value (.Err .Unrepresentable) :=
  ⟨h, fun _ eq => by cases eq⟩

private theorem last_coefficient :
    wordsValue round.automatic_coefficient_fits.MAX_76_DIGIT_COEFFICIENT.to_slice.val =
      10 ^ 76 - 1 := by
  unfold round.automatic_coefficient_fits.MAX_76_DIGIT_COEFFICIENT
  rfl

theorem automatic_coefficient_correct (s : Slice U64) (inc : Bool)
    {used : Usize} (hu : payload.integer_words s = .ok used)
    (ht : Trimmed s.val used.val)
    (cmp : ∀ a b : Slice U64, a.val.length = 4 → b.val.length = 4 →
      payload.compare_equal_width core.cmp.OrdU64 a b =
        .ok (compare (wordsValue a.val) (wordsValue b.val))) :
    round.automatic_coefficient_fits s inc =
      .ok (decide (wordsValue s.val + inc.toNat < 10 ^ 76)) := by
  unfold round.automatic_coefficient_fits
  rw [hu, Std.bind_ok]
  have bit : inc.toNat ≤ 1 := by cases inc <;> decide
  by_cases h : used = 4#usize
  · subst used
    have range : 4#usize ≤ s.length := ht.1
    obtain ⟨part, read, eq, _⟩ := checked
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨4#usize⟩ s range)
    change part.val = s.val.slice 0 (4#usize).val at eq
    rw [List.slice_zero_j] at eq
    have idx : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U64) s ⟨4#usize⟩ = ok part := read
    have hv : wordsValue part.val = wordsValue s.val := by rw [eq]; exact ht.value
    have len : part.val.length = 4 := by rw [eq, List.length_take, min_eq_left ht.1]; rfl
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, idx, Std.lift,
      Std.bind_ok, cmp _ _ len (uint256_slice_length _), hv, last_coefficient]
    cases rel : compare (wordsValue s.val) (10 ^ 76 - 1) with
    | lt =>
      have := compare_lt_iff_lt.mp rel
      have yes : wordsValue s.val + inc.toNat < 10 ^ 76 := by omega
      simp only [decide_eq_true yes]
    | eq =>
      have := compare_eq_iff_eq.mp rel
      cases inc <;> simp [this]
    | gt =>
      have := compare_gt_iff_gt.mp rel
      have no : ¬ wordsValue s.val + inc.toNat < 10 ^ 76 := by omega
      simp only [decide_eq_false no]
  · have ne : used.val ≠ 4 := fun h' => h ((UScalar.eq_equiv ..).mpr h')
    simp only [bne_iff_ne, h, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases small : used.val < 4
    · have bound := wordsValue_lt (s.val.take used.val)
      rw [ht.value, List.length_take, min_eq_left ht.1] at bound
      have power : radix ^ used.val ≤ radix ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have cap : radix ^ 3 + 1 < 10 ^ 76 := by decide
      rw [decide_eq_true (show used < 4#usize from small),
        decide_eq_true (by omega)]
    · have big := trimmed_wide ht (by omega)
      have cap : 10 ^ 76 < capacity := by decide
      rw [decide_eq_false (show ¬ used < 4#usize from small), decide_eq_false (by omega)]

theorem automatic_array (c : Contracts) (n : Uint256) (inc : Bool) :
    round.automatic_coefficient_fits n.to_slice inc =
      .ok (decide (coefficientValue n + inc.toNat < 10 ^ 76)) := by
  obtain ⟨_,hu,ht⟩ := integer_words_correct c n.to_slice (.inl (uint256_slice_length n))
  rw [automatic_coefficient_correct _ _ hu ht (compare_correct c), slice_array_val, coefficient_words]

def packetIncrement (value : wide.QuantumQuotient Uint256) (mode : wide.QuantumRounding) : Bool :=
  roundingIncrement mode value.inexact value.midpoint (coefficientValue value.coefficient % 2 != 0)

def withinLimit (mode : wide.QuantumRounding) (inexact : Bool) (ticks : Nat) : Bool :=
  match mode with
  | .HalfEven => !inexact || decide (ticks < 10 ^ 76)
  | _ => true

private theorem low_word_parity (n : Uint256) :
    ∃ w, Array.index_usize n 0#usize = .ok w ∧
      w.val % 2 = coefficientValue n % 2 := by
  obtain ⟨a,b,c,d,hw⟩ := four_words n.val n.property
  have step : Array.index_usize n 0#usize = .ok a := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hw,
      show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
  refine ⟨a, step, ?_⟩
  symm
  rw [coefficient_words, hw, words_cons, Nat.add_mod, Nat.mul_mod]
  norm_num [radix]

private noncomputable def addThenNormalize (value : wide.QuantumQuotient Uint256) (negative : Bool) :
    Result RawDivisionResult := do
  let (next, overflow) ← Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
    value.coefficient
  if overflow then .ok (.Err .Unrepresentable)
  else
    wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      next value.exponent negative

theorem finish_packet_equation (c : Contracts)
    (value : wide.QuantumQuotient Uint256) (mode : wide.QuantumRounding)
    (negative : Bool) :
    wide.finish_rounded_quantum Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient value mode negative =
      (if withinLimit mode value.inexact
        (coefficientValue value.coefficient + (packetIncrement value mode).toNat) then
        if packetIncrement value mode then addThenNormalize value negative
        else wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient value.coefficient value.exponent negative
      else .ok (.Err .Unrepresentable)) := by
  obtain ⟨word, rword, parity⟩ := low_word_parity value.coefficient
  have odd : (word &&& 1#u64 != 0#u64) = (coefficientValue value.coefficient % 2 == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp [parity]
  unfold wide.finish_rounded_quantum
  cases hx : value.inexact <;> cases mode <;> cases hm : value.midpoint <;>
    simp [hx, hm, rword, odd, packetIncrement, roundingIncrement, withinLimit,
      automatic_array c, round.half_even_increment, addThenNormalize, Std.lift,
      Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient,
      Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.automatic_fits,
      Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient,
      Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd,
      quantize.retained_coefficient_is_odd]

theorem finish_accepted (c : Contracts) (packet : wide.QuantumQuotient Uint256)
    (mode : wide.QuantumRounding) (negative : Bool)
    (domain : ExponentInNormalizeDomain packet.exponent.val)
    (accepted : withinLimit mode packet.inexact
      (coefficientValue packet.coefficient + (packetIncrement packet mode).toNat) = true)
    (target : ℚ)
    (value : target = decimalValue (signedCoefficient
      (coefficientValue packet.coefficient + (packetIncrement packet mode).toNat) negative)
      packet.exponent.val) :
    ∃ r, wide.finish_rounded_quantum Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient packet mode negative = .ok r ∧
      RoundedResultFor target r := by
  rw [finish_packet_equation c, ite_eq_left accepted]
  cases hi : packetIncrement packet mode with
  | false =>
    rw [ite_eq_right (by decide)]
    apply roundedResultAtNormalize c _ _ _ domain
    rw [value, hi]
    rfl
  | true =>
    rw [ite_eq_left rfl]
    let n := packet.coefficient
    obtain ⟨overflow, modified, hrun, hlen, harith⟩ :=
      increment_correct c n.to_slice (uint256_slice_length n)
    let out := Array.from_slice n modified
    have hlo : coefficientValue out = wordsValue modified.val := by
      rw [coefficient_words, Array.from_slice_val _ _ hlen]
    have eq : coefficientValue out + (if overflow then capacity else 0) = coefficientValue n + 1 :=
      by rw [hlo, coefficient_words, ← slice_array_val]; exact harith
    have added : Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one n =
        .ok (out, overflow) := by
      unfold Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
      simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
      change Std.bind (radix_carry.add_one n.to_slice) _ = _
      rw [hrun, Std.bind_ok]
      rfl
    unfold addThenNormalize
    change ∃ r, Std.bind (Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one n)
      _ = .ok r ∧ _
    rw [added, Std.bind_ok]
    cases overflow with
    | false =>
      change ∃ r, wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient out packet.exponent negative = .ok r ∧ _
      apply roundedResultAtNormalize c _ _ _ domain
      rw [value, hi]
      simp only [normalizationValue, Bool.toNat_true]
      congr 2
    | true =>
      have bound := coefficientValue_lt n
      have he : coefficientValue n + 1 = capacity := by
        change coefficientValue out + capacity = _ at eq
        omega
      refine ⟨.Err .Unrepresentable, rfl, roundedResultError _ ?_⟩
      rw [value, hi]
      change ¬ FitsStorage (decimalValue (signedCoefficient (coefficientValue n + 1) negative)
        packet.exponent.val)
      rw [he]
      apply cannot_store_wide_prefix (cut := 0)
      · decide
      · decide

end Feelite.DivisionProof
