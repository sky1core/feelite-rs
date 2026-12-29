import DivisionWordProofs

namespace Feelite.DivisionProof
open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises DivisionSpec
open feelite_decnum

private def factorWord : decimal_factors.DecimalFactor → U64
  | .Two => 2#u64
  | .Five => 5#u64

def factorValue (factor : decimal_factors.DecimalFactor) : Nat := (factorWord factor).val

theorem factorValue_ge (factor : decimal_factors.DecimalFactor) :
    2 ≤ factorValue factor := by cases factor <;> decide

theorem factor_divide_correct (hw : DivWordPremise div_word.div_word_in_place) (a : Uint256)
    (factor : decimal_factors.DecimalFactor) :
    ∃ q r, decimal_factors.DecimalFactor.divide factor a = .ok (q, r) ∧
      coefficientValue a = coefficientValue q * factorValue factor + r.val ∧
      r.val < factorValue factor := by
  let d := factorWord factor
  obtain ⟨r, q, hr, hq, hv, hlim⟩ :=
    hw a.to_slice d (uint256_slice_length a) (by
      cases factor with
      | Two => exact Or.inl rfl
      | Five => exact Or.inr rfl)
  change div_word.div_word_in_place a.to_slice d = _ at hr
  have run : decimal_factors.DecimalFactor.divide factor a = decimal_limb.Uint256.div_word a d := by
    cases factor <;> rfl
  rw [run]
  unfold decimal_limb.Uint256.div_word
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ q r, (Std.bind (div_word.div_word_in_place a.to_slice d)
    (fun (r, s) => .ok (Array.from_slice a s, r))) = .ok (q, r) ∧ _
  rw [hr, Std.bind_ok]
  refine ⟨_, _, rfl, ?_, hlim⟩
  simp only [coefficient_words, Array.from_slice_val a q hq]
  change wordsValue a.val = wordsValue q.val * d.val + r.val
  simpa only [slice_array_val] using hv

theorem min_u64_correct (x y : U64) :
    (core.cmp.impls.OrdU64.min x y).val = min x.val y.val := by
  exact core.cmp.impls.OrdU64.min_val x y

private abbrev RemoveState :=
  core.ops.range.Range U64 × Uint256 × U32

theorem remove_factors_correct (hw : DivWordPremise div_word.div_word_in_place) (a : Uint256)
    (factor : decimal_factors.DecimalFactor) (limit : U64)
    (ha : coefficientValue a ≠ 0) :
    ∃ reduced removed, decimal_factors.remove_factors a factor limit = .ok (reduced, removed) ∧
      removed.val ≤ limit.val ∧ coefficientValue reduced ≠ 0 ∧
      coefficientValue a = coefficientValue reduced * factorValue factor ^ removed.val ∧
      (removed.val < limit.val → coefficientValue reduced % factorValue factor ≠ 0) := by
  let base := factorValue factor
  have hbase : 2 ≤ base := factorValue_ge factor
  unfold decimal_factors.remove_factors
  simp only [Std.lift, Std.bind_ok]
  let stop := core.cmp.impls.OrdU64.min limit 255#u64
  have hl : stop.val = min limit.val 255 := min_u64_correct _ _
  let inv (s : RemoveState) : Prop :=
    s.1.end = stop ∧ s.1.start.val = s.2.2.val ∧ s.2.2.val ≤ stop.val ∧
    coefficientValue s.2.1 ≠ 0 ∧
    coefficientValue a = coefficientValue s.2.1 * base ^ s.2.2.val
  let post (z : Uint256 × U32) : Prop :=
    z.2.val ≤ limit.val ∧ coefficientValue z.1 ≠ 0 ∧
    coefficientValue a = coefficientValue z.1 * base ^ z.2.val ∧
    (z.2.val < limit.val → coefficientValue z.1 % base ≠ 0)
  change ∃ reduced removed, decimal_factors.remove_factors_loop ⟨0#u64, stop⟩ a factor
    0#u32 = .ok (reduced, removed) ∧ post (reduced, removed)
  unfold decimal_factors.remove_factors_loop
  have he : stop.val ≤ 255 := by omega
  have hlim : stop.val ≤ limit.val := by omega
  have hloop : (loop
      (fun (it, x, n) => decimal_factors.remove_factors_loop.body factor it x n)
      (⟨0#u64, stop⟩, a, 0#u32)) ⦃ post ⦄ := by
    apply loop.spec_decr_nat (fun s : RemoveState => stop.val - s.1.start.val) inv post
    ·
      rintro ⟨range, x, count⟩ ⟨hrange, hstart, hcount, hx, hrel⟩
      dsimp only at hrange hstart hcount hx hrel ⊢
      have hend : range.end.val = stop.val := congrArg UScalar.val hrange
      unfold decimal_factors.remove_factors_loop.body
      by_cases hnext : range.start.val < range.end.val
      · obtain ⟨⟨_, range'⟩, hrun, hopt, hstart', hend'⟩ :=
          checked (core.iter.range.IteratorRange.next_U64_some_spec range hnext)
        rw [hrun, Std.bind_ok, hopt]
        obtain ⟨q, r, hd, heq, hrem⟩ := factor_divide_correct hw x factor
        change coefficientValue x = coefficientValue q * base + r.val at heq
        change r.val < base at hrem
        simp only [hd, Std.bind_ok]
        change (if (r != 0#u64) = true then ok (done (x, count))
          else Std.bind (count + 1#u32) (fun n => ok (cont (range', q, n)))) ⦃ _ ⦄
        by_cases hz : r = 0#u64
        · have hz' : ¬(r != 0#u64) = true := by simp [hz]
          rw [ite_eq_right hz']
          apply WP.spec_bind (U32.add_spec (x := count) (y := 1#u32) (by scalar_tac))
          intro count' hc'
          rw [WP.spec_ok]
          change (range'.end = stop ∧ range'.start.val = count'.val ∧ count'.val ≤ stop.val ∧
            coefficientValue q ≠ 0 ∧ coefficientValue a = coefficientValue q * base ^ count'.val) ∧
            stop.val - range'.start.val < stop.val - range.start.val
          have hv : r.val = 0 := by rw [hz]; rfl
          change count'.val = count.val + 1 at hc'
          have hq : coefficientValue q ≠ 0 := by
            intro hq
            apply hx
            simp [heq, hq, hv]
          refine ⟨⟨hend'.trans hrange, by omega, by omega, hq, ?_⟩, by omega⟩
          rw [hc', pow_succ', ← mul_assoc, ← (show coefficientValue x = coefficientValue q * base by omega), hrel]
        · have hz' : (r != 0#u64) = true := by simpa only [bne_iff_ne] using hz
          rw [ite_eq_left hz', WP.spec_ok]
          have hr : r.val ≠ 0 := fun h => hz ((UScalar.eq_equiv ..).mpr h)
          change count.val ≤ limit.val ∧ coefficientValue x ≠ 0 ∧ _
          have hmod : coefficientValue x % base = r.val := by
            rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
          exact ⟨by omega, hx, hrel, fun _ => by rwa [hmod]⟩
      · obtain ⟨⟨_, _⟩, hrun, hopt, _⟩ :=
          checked (core.iter.range.IteratorRange.next_U64_none_spec range (by omega))
        rw [hrun, Std.bind_ok, hopt]
        change (.ok (.done (x, count)) : Result (ControlFlow RemoveState (Uint256 × U32))) ⦃ _ ⦄
        rw [WP.spec_ok]
        change count.val ≤ limit.val ∧ coefficientValue x ≠ 0 ∧ _
        refine ⟨by omega, hx, hrel, fun h => ?_⟩
        have hs : count.val = 255 := by
          change count.val < limit.val at h
          omega
        have hb := coefficient_bound a
        rw [hs] at hrel
        have hpow : capacity ≤ base ^ 255 * base := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_left hbase 256
        have hsmall : coefficientValue x < base := by
          by_contra! h
          have hm := Nat.mul_le_mul_right (base ^ 255) h
          rw [Nat.mul_comm base] at hm
          omega
        rw [Nat.mod_eq_of_lt hsmall]
        exact hx
    · exact ⟨rfl, rfl, Nat.zero_le _, ha, by simp⟩
  obtain ⟨⟨q, n⟩, h, hpost⟩ := checked hloop
  exact ⟨q, n, h, hpost⟩

theorem remove_all_factors (hw : DivWordPremise div_word.div_word_in_place) (a : Uint256)
    (factor : decimal_factors.DecimalFactor) (ha : coefficientValue a ≠ 0) :
    ∃ reduced count, decimal_factors.remove_factors a factor 255#u64 = .ok (reduced, count) ∧
      count.val ≤ 255 ∧ coefficientValue reduced ≠ 0 ∧
      coefficientValue a = coefficientValue reduced * factorValue factor ^ count.val ∧
      coefficientValue reduced % factorValue factor ≠ 0 := by
  obtain ⟨q, n, h, hn, hq, heq, hnmod⟩ := remove_factors_correct hw a factor 255#u64 ha
  refine ⟨q, n, h, hn, hq, heq, ?_⟩
  by_cases hs : n.val < 255
  · exact hnmod hs
  · have hcount : n.val = 255 := by change n.val ≤ 255 at hn; omega
    rw [hcount] at heq
    have hpow : capacity ≤ factorValue factor ^ 255 * factorValue factor := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_left (factorValue_ge factor) 256
    have hb := coefficient_bound a
    have hr : coefficientValue q < factorValue factor := by
      by_contra! h
      have hm := Nat.mul_le_mul_right (factorValue factor ^ 255) h
      rw [Nat.mul_comm (factorValue factor)] at hm
      omega
    rwa [Nat.mod_eq_of_lt hr]

theorem valuation_correct (c : Contracts) (a : Uint256)
    (factor : decimal_factors.DecimalFactor) (ha : coefficientValue a ≠ 0) :
    ∃ reduced count, fixed_division.wide.factor_valuation a factor = .ok (reduced, count) ∧
      count.val ≤ 255 ∧ coefficientValue reduced ≠ 0 ∧
      coefficientValue a = coefficientValue reduced * factorValue factor ^ count.val ∧
      coefficientValue reduced % factorValue factor ≠ 0 := by
  obtain ⟨q, n, h, rest⟩ := remove_all_factors c.2.divWord a factor ha
  refine ⟨q, n, ?_, rest⟩
  simp only [fixed_division.wide.factor_valuation, h, Std.bind_ok]
  rfl

private abbrev RemovesFactor {C : Type} (value : C → Nat)
    (run : Result (C × U32)) (input : C) (factor limit : Nat) : Prop :=
  ∃ reduced count, run = .ok (reduced, count) ∧
    count.val ≤ limit ∧ value reduced ≠ 0 ∧
    value input = value reduced * factor ^ count.val ∧
    (count.val < limit → value reduced % factor ≠ 0)

private theorem remove_twos_scalar {ty : UScalarTy} (a : UScalar ty) (limit : U32)
    (z : U32) (ha : a.val ≠ 0) (hz : TrailingZeros ty.numBits a.val z.val) :
    RemovesFactor UScalar.val
      (.ok (UScalar.wrapping_shr a (core.cmp.impls.OrdU32.min z limit),
        core.cmp.impls.OrdU32.min z limit)) a 2 limit.val := by
  let count := core.cmp.impls.OrdU32.min z limit
  have hc : count.val = min z.val limit.val := core.cmp.impls.OrdU32.min_val _ _
  obtain ⟨divides, maximal⟩ := hz.2 ha
  have bound : z.val < ty.numBits := by
    by_contra! h
    exact (not_le_of_gt a.hBounds) ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) divides))
  have leZ : count.val ≤ z.val := hc ▸ min_le_left ..
  have dvd : 2 ^ count.val ∣ a.val :=
    (pow_dvd_pow 2 leZ).trans divides
  have hv : (UScalar.wrapping_shr a count).val = a.val / 2 ^ count.val := by
    change (UScalar.wrapping_shr a count).bv.toNat = _
    rw [UScalar.wrapping_shr_bv_eq]
    change (a.bv >>> (count.val % ty.numBits)).toNat = _
    rw [BitVec.toNat_ushiftRight,
      Nat.mod_eq_of_lt (leZ.trans_lt bound), Nat.shiftRight_eq_div_pow]
    rfl
  have relation := Nat.div_mul_cancel dvd
  refine ⟨_, count, rfl, hc ▸ min_le_right .., ?_, ?_, ?_⟩
  · rw [hv]
    intro h
    exact ha (by simpa [h] using relation.symm)
  · rw [hv]
    exact relation.symm
  · intro hcut hmod
    have eq : count.val = z.val := by omega
    have bigger : 2 ^ (count.val + 1) ∣ a.val := by
      rw [← relation, pow_succ]
      have hd := Nat.mul_dvd_mul_left (2 ^ count.val) (Nat.dvd_of_mod_eq_zero (hv ▸ hmod))
      rwa [Nat.mul_comm (2 ^ count.val) (a.val / 2 ^ count.val)] at hd
    have := maximal _ bigger
    omega

private def removeFivesStep {ty : UScalarTy} (five : UScalar ty) (limit : U32)
    (x : UScalar ty) (count : U32) : Result (ControlFlow (UScalar ty × U32) (UScalar ty × U32)) := do
  if count < limit then
    let b ← UScalar.is_multiple_of x five
    if b then
      let q ← x / five
      let next ← count + 1#u32
      ok (cont (q, next))
    else ok (done (x, count))
  else ok (done (x, count))

private theorem remove_fives_scalar {ty : UScalarTy} (a five : UScalar ty) (limit : U32)
    (hf : five.val = 5) (ha : a.val ≠ 0) :
    RemovesFactor UScalar.val
      (loop (fun s => removeFivesStep five limit s.1 s.2) (a, 0#u32)) a 5 limit.val := by
  let inv (s : UScalar ty × U32) : Prop :=
    s.2.val ≤ limit.val ∧ s.1.val ≠ 0 ∧ a.val = s.1.val * 5 ^ s.2.val
  let post (s : UScalar ty × U32) : Prop :=
    inv s ∧ (s.2.val < limit.val → s.1.val % 5 ≠ 0)
  have hloop : (loop (fun s => removeFivesStep five limit s.1 s.2) (a, 0#u32)) ⦃ post ⦄ := by
    apply loop.spec_decr_nat (fun s : UScalar ty × U32 => limit.val - s.2.val) inv post
    · rintro ⟨x, count⟩ ⟨hlimit, hnonzero, hvalue⟩
      change count.val ≤ limit.val at hlimit
      change x.val ≠ 0 at hnonzero
      change a.val = x.val * 5 ^ count.val at hvalue
      unfold removeFivesStep
      by_cases hlt : count.val < limit.val
      · have lt : count < limit := hlt
        simp only [ite_eq_left lt, UScalar.is_multiple_of, hf, Std.bind_ok]
        by_cases hmod : x.val % 5 = 0
        · have yes : ((x.val % 5 == 0) = true) := by simp [hmod]
          rw [ite_eq_left yes]
          obtain ⟨q, hq, hv⟩ := UScalar.div_spec x (by omega : five.val ≠ 0)
          obtain ⟨next, hnext, hn⟩ := checked
            (U32.add_spec (x := count) (y := 1#u32) (by scalar_tac))
          have repr : x.val = q.val * 5 := by rw [hv, hf]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
          rw [hq, Std.bind_ok, hnext, Std.bind_ok, WP.spec_ok]
          change next.val = count.val + 1 at hn
          refine ⟨⟨by change next.val ≤ limit.val; omega, ?_, ?_⟩,
            by change limit.val - next.val < limit.val - count.val; omega⟩
          · intro eq
            exact hnonzero (by simp [repr, eq])
          · change a.val = q.val * 5 ^ next.val
            rw [hvalue, repr, hn, pow_succ', ← mul_assoc]
        · have no : ¬ ((x.val % 5 == 0) = true) := by simpa using hmod
          rw [ite_eq_right no, WP.spec_ok]
          exact ⟨⟨hlimit, hnonzero, hvalue⟩, fun _ => hmod⟩
      · have no : ¬count < limit := hlt
        rw [ite_eq_right no, WP.spec_ok]
        exact ⟨⟨hlimit, hnonzero, hvalue⟩, fun lt => False.elim (hlt lt)⟩
    · exact ⟨Nat.zero_le _, ha, by simp⟩
  obtain ⟨⟨q, count⟩, hr, ⟨hlimit, hq, hvalue⟩, hmax⟩ := checked hloop
  exact ⟨q, count, hr, hlimit, hq, hvalue, hmax⟩

theorem remove_factor_word (c : Contracts) (a : U64)
    (factor : decimal_factors.DecimalFactor) (limit : U32) (ha : a.val ≠ 0) :
    RemovesFactor UScalar.val
      (U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor a factor limit)
      a (factorValue factor) limit.val := by
  unfold U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor
  have no : ¬ core.num.U64.BITS > 64#u32 := by decide
  cases factor
  · rw [decimal_factors.remove_u64_factors.eq_1]
    obtain ⟨z, hz, spec⟩ := c.1.trailingZeros64 a
    change feelite_decnum.core.num.U64.trailing_zeros a = .ok z at hz
    simp only [ite_eq_right no, hz, Std.bind_ok, Std.lift]
    exact remove_twos_scalar a limit z ha spec
  · rw [decimal_factors.remove_u64_factors.eq_2, ite_eq_right no]
    exact remove_fives_scalar a 5#u64 limit rfl ha

theorem remove_factor_double (c : Contracts) (a : U128)
    (factor : decimal_factors.DecimalFactor) (limit : U32) (ha : a.val ≠ 0) :
    RemovesFactor UScalar.val
      (U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor a factor limit)
      a (factorValue factor) limit.val := by
  unfold U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor
    decimal_factors.remove_u128_factors
  have yes : core.num.U128.BITS > 64#u32 := by decide
  rw [ite_eq_left yes]
  simp only [Std.lift, Std.bind_ok]
  change RemovesFactor UScalar.val (if a.val ≤ 18446744073709551615 then _ else _) a _ _
  by_cases small : a.val < 2 ^ 64
  · rw [ite_eq_left (show a.val ≤ 18446744073709551615 by omega)]
    let low := UScalar.cast .U64 a
    have vl : low.val = a.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 _ small
    obtain ⟨q, count, hr, hlimit, hq, hval, hmax⟩ :=
      remove_factor_word c low factor limit (by rwa [vl])
    change decimal_factors.remove_u64_factors low factor limit = .ok (q, count) at hr
    have vq : (UScalar.cast .U128 q).val = q.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U128 _ (by scalar_tac)
    change RemovesFactor UScalar.val (Std.bind (decimal_factors.remove_u64_factors low factor limit) _) a _ _
    rw [hr, Std.bind_ok]
    exact ⟨_, count, rfl, hlimit, by rwa [vq], by rwa [vq, ← vl], by simpa only [vq]⟩
  · rw [ite_eq_right (show ¬a.val ≤ 18446744073709551615 by omega)]
    cases factor
    · obtain ⟨z, hz, spec⟩ := c.1.trailingZeros128 a
      change feelite_decnum.core.num.U128.trailing_zeros a = .ok z at hz
      simp only [hz, Std.bind_ok]
      exact remove_twos_scalar a limit z ha spec
    · exact remove_fives_scalar a 5#u128 limit rfl ha

theorem pack_words_correct (low high : U64) :
    ∃ packed, decimal_limb.coefficient_u128 low high = .ok packed ∧
      packed.val = low.val + radix * high.val := by
  let hi := core.convert.num.FromU128U64.from high
  let lo := core.convert.num.FromU128U64.from low
  obtain ⟨shifted, run, value, _⟩ := checked
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have lowBound : low.val < radix := U64.lt_succ_max low
  have highBound : high.val < radix := U64.lt_succ_max high
  change shifted.val = (hi.val <<< 64) % U128.size at value
  have fits : high.val <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    change high.val * radix < radix * radix
    exact Nat.mul_lt_mul_of_pos_right highBound (by decide)
  rw [show hi.val = high.val from U64.cast_U128_val_eq high, Nat.mod_eq_of_lt fits] at value
  refine ⟨shifted ||| lo, ?_, ?_⟩
  · unfold decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (hi <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
  · rw [UScalar.val_or, value, show lo.val = low.val from U64.cast_U128_val_eq low,
      ← Nat.shiftLeft_add_eq_or_of_lt lowBound, Nat.shiftLeft_eq]
    change high.val * radix + low.val = low.val + radix * high.val
    rw [Nat.mul_comm high.val radix, Nat.add_comm]

theorem wide_of_double_correct (a : U128) :
    ∃ out, U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide a = .ok out ∧
      coefficientValue out = a.val := by
  obtain ⟨high, run, hv, _⟩ := checked
    (U128.ShiftRight_IScalar_spec a 64#i32 (by decide) (by decide))
  change high.val = a.val >>> 64 at hv
  rw [Nat.shiftRight_eq_div_pow] at hv
  have small : high.val < 2 ^ 64 := by
    rw [hv, Nat.div_lt_iff_lt_mul (by decide)]
    exact U128.lt_succ_max a
  let lowWord := UScalar.cast .U64 a
  let highWord := UScalar.cast .U64 high
  have vl : lowWord.val = a.val % radix := rfl
  have vh : highWord.val = high.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 _ small
  refine ⟨Array.make 4#usize [lowWord, highWord, 0#u64, 0#u64], ?_, ?_⟩
  · unfold U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (a >>> 64#i32) _ = _
    rw [run, Std.bind_ok]
    rfl
  · rw [coefficient_words]
    change wordsValue [lowWord, highWord, 0#u64, 0#u64] = _
    simp only [words_cons, words_nil, show (0#u64).val = 0 from rfl,
      Nat.mul_zero, Nat.add_zero, vl, vh, hv]
    exact Nat.mod_add_div _ _

theorem wide_of_word_correct (a : U64) :
    ∃ out, U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide a = .ok out ∧
      coefficientValue out = a.val := by
  let a128 := core.convert.num.FromU128U64.from a
  obtain ⟨out, run, hv⟩ := wide_of_double_correct a128
  exact ⟨out, run, hv.trans (U64.cast_U128_val_eq a)⟩

private theorem scalar_valuation_of_removal {C : Type} (value : C → Nat)
    (run : Result (C × U32)) (a : C) (factor bound : Nat)
    (hbase : 2 ≤ factor) (hbound : value a < 2 ^ (bound + 1))
    (h : RemovesFactor value run a factor bound) :
    ∃ reduced count, run = .ok (reduced, count) ∧ count.val ≤ bound ∧
      value reduced ≠ 0 ∧ value a = value reduced * factor ^ count.val ∧
      value reduced % factor ≠ 0 := by
  obtain ⟨q, count, hr, hc, hq, hv, hmax⟩ := h
  refine ⟨q, count, hr, hc, hq, hv, ?_⟩
  by_cases small : count.val < bound
  · exact hmax small
  · have eq : count.val = bound := by omega
    have smaller : value q < factor := by
      by_contra! large
      rw [eq] at hv
      apply not_le_of_gt hbound
      calc
        2 ^ (bound + 1) ≤ factor ^ (bound + 1) := Nat.pow_le_pow_left hbase _
        _ = factor * factor ^ bound := pow_succ' _ _
        _ ≤ value a := hv ▸ Nat.mul_le_mul_right _ large
    rwa [Nat.mod_eq_of_lt smaller]

theorem valuation_word (c : Contracts) (a : U64)
    (factor : decimal_factors.DecimalFactor) (ha : a.val ≠ 0) :
    ∃ reduced count,
      U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation a factor =
        .ok (reduced, count) ∧ count.val ≤ 255 ∧ reduced.val ≠ 0 ∧
      a.val = reduced.val * factorValue factor ^ count.val ∧ reduced.val % factorValue factor ≠ 0 := by
  obtain ⟨q, count, run, hc, hq, hv, hmax⟩ := scalar_valuation_of_removal
    UScalar.val _ a (factorValue factor) 63 (factorValue_ge factor) (U64.lt_succ_max a)
    (remove_factor_word c a factor 63#u32 ha)
  refine ⟨q, count, ?_, by omega, hq, hv, hmax⟩
  unfold U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation
  rw [show (core.num.U64.BITS - 1#u32 : Result U32) = .ok 63#u32 from rfl, Std.bind_ok, run]

theorem valuation_double (c : Contracts) (a : U128)
    (factor : decimal_factors.DecimalFactor) (ha : a.val ≠ 0) :
    ∃ reduced count,
      U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation a factor =
        .ok (reduced, count) ∧ count.val ≤ 255 ∧ reduced.val ≠ 0 ∧
      a.val = reduced.val * factorValue factor ^ count.val ∧ reduced.val % factorValue factor ≠ 0 := by
  obtain ⟨q, count, run, hc, hq, hv, hmax⟩ := scalar_valuation_of_removal
    UScalar.val _ a (factorValue factor) 127 (factorValue_ge factor) (U128.lt_succ_max a)
    (remove_factor_double c a factor 127#u32 ha)
  refine ⟨q, count, ?_, by omega, hq, hv, hmax⟩
  unfold U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation
  rw [show (core.num.U128.BITS - 1#u32 : Result U32) = .ok 127#u32 from rfl, Std.bind_ok, run]

theorem low_word_pair (a : Uint256) (w0 w1 w2 w3 : U64)
    (shape : a.val = [w0, w1, w2, w3]) :
    ∃ low, Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.low_double_word a = .ok low ∧
      low.val = w0.val + radix * w1.val := by
  obtain ⟨low, run, hv⟩ := pack_words_correct w0 w1
  refine ⟨low, ?_, hv⟩
  unfold Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.low_double_word
    payload.read_u128
  simp only [Std.lift, Std.bind_ok]
  have len : ¬ a.to_slice.len = 1#usize := by
    intro eq
    have hv := congrArg UScalar.val eq
    change a.to_slice.val.length = 1 at hv
    rw [uint256_slice_length] at hv
    contradiction
  rw [ite_eq_right len]
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, slice_array_val, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, run]

theorem remove_factor_wide (c : Contracts) (a : Uint256)
    (factor : decimal_factors.DecimalFactor) (limit : U32) (ha : coefficientValue a ≠ 0) :
    RemovesFactor coefficientValue
      (Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor a factor limit)
      a (factorValue factor) limit.val := by
  unfold Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor
  by_cases zero : limit = 0#u32
  · subst limit
    exact ⟨a, 0#u32, rfl, le_rfl, ha, by simp, fun h => False.elim (Nat.lt_irrefl _ h)⟩
  rw [ite_eq_right zero]
  obtain ⟨w0,w1,w2,w3,shape⟩ := four_words a.val a.property
  have fallback : RemovesFactor coefficientValue
      (decimal_factors.remove_factors a factor (core.convert.num.FromU64U32.from limit))
      a (factorValue factor) limit.val := by
    unfold RemovesFactor
    simpa only [show (core.convert.num.FromU64U32.from limit).val = limit.val from rfl] using
      remove_factors_correct c.2.divWord a factor (core.convert.num.FromU64U32.from limit) ha
  have word (h1 : w1 = 0#u64) (h2 : w2 = 0#u64) (h3 : w3 = 0#u64) :
      RemovesFactor coefficientValue (Std.bind
        (U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor w0 factor limit)
        (fun (q, n) => Std.bind
          (U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide q)
          (fun out => .ok (out, n)))) a (factorValue factor) limit.val := by
    have v : coefficientValue a = w0.val := by
      simp [coefficient_words, shape, h1, h2, h3]
    obtain ⟨q,n,run,hn,hq,hv,hm⟩ := remove_factor_word c w0 factor limit (by rwa [← v])
    obtain ⟨out, wRun, wv⟩ := wide_of_word_correct q
    simp only [run, Std.bind_ok, wRun]
    exact ⟨out,n,rfl,hn,by rwa [wv],by rwa [wv,v],by simpa only [wv]⟩
  have double (h2 : w2 = 0#u64) (h3 : w3 = 0#u64) :
      RemovesFactor coefficientValue
        (Std.bind (Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.low_double_word a)
          (fun low => Std.bind
            (U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor low factor limit)
            (fun (q, n) => Std.bind
              (U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide q)
              (fun out => .ok (out, n))))) a (factorValue factor) limit.val := by
    obtain ⟨low, read, vl⟩ := low_word_pair a w0 w1 w2 w3 shape
    have v : coefficientValue a = low.val := by
      simp [coefficient_words, shape, h2, h3, vl]
    obtain ⟨q,n,run,hn,hq,hv,hm⟩ := remove_factor_double c low factor limit (by rwa [← v])
    obtain ⟨out, wRun, wv⟩ := wide_of_double_correct q
    simp only [read, run, Std.bind_ok, wRun]
    exact ⟨out,n,rfl,hn,by rwa [wv],by rwa [wv,v],by simpa only [wv]⟩
  simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  repeat first
    | solve | exact word rfl rfl rfl | exact double rfl rfl
      | simpa only [Std.lift, Std.bind_ok] using fallback
    | split

theorem valuation_wide (c : Contracts) (a : Uint256)
    (factor : decimal_factors.DecimalFactor) (ha : coefficientValue a ≠ 0) :
    ∃ reduced count,
      Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation a factor =
        .ok (reduced, count) ∧ count.val ≤ 255 ∧ coefficientValue reduced ≠ 0 ∧
      coefficientValue a = coefficientValue reduced * factorValue factor ^ count.val ∧
      coefficientValue reduced % factorValue factor ≠ 0 := by
  unfold Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation
  obtain ⟨w0,w1,w2,w3,shape⟩ := four_words a.val a.property
  have old : ∃ reduced count, (do
      let (residual, count) ← fixed_division.wide.factor_valuation a factor
      let out ← fixed_division.NonzeroDivisor.value residual
      ok (out, count)) = .ok (reduced, count) ∧ count.val ≤ 255 ∧
      coefficientValue reduced ≠ 0 ∧
      coefficientValue a = coefficientValue reduced * factorValue factor ^ count.val ∧
      coefficientValue reduced % factorValue factor ≠ 0 := by
    obtain ⟨q,n,run,post⟩ := valuation_correct c a factor ha
    exact ⟨q,n,by simp only [run, Std.bind_tc_eq, Std.bind_ok,
      fixed_division.NonzeroDivisor.value],post⟩
  simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  split
  · split
    · rw [show (Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.BITS -
          1#u32 : Result U32) = .ok 255#u32 by
            unfold Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.BITS
            rfl, Std.bind_ok]
      exact scalar_valuation_of_removal coefficientValue _ a (factorValue factor) 255
        (factorValue_ge factor) (coefficientValue_lt a) (remove_factor_wide c a factor 255#u32 ha)
    · exact old
  · exact old

end Feelite.DivisionProof
