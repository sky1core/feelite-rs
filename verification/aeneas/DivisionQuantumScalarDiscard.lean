import DivisionQuantumScalarPadding

namespace Feelite.QuantumModelNarrow

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open feelite_decnum feelite_decnum.fixed_division
open Feelite.AggregateDecimalDownshiftSpec (Leading Summary)
open Feelite.QuantumPrimitiveContracts (small_power10_correct)
open private scalar_div_rem power10_u128_correct from DivisionQuantumModelNarrow

private theorem divPair {ty : UScalarTy} (n d : UScalar ty) (positive : 0 < d.val) :
    ∃ q r, (do
      let q ← n / d
      let multiple ← q * d
      let r ← n - multiple
      ok (q, r)) = .ok (q, r) ∧ q.val = n.val / d.val ∧ r.val = n.val % d.val := by
  obtain ⟨q, r, run, qVal, rVal⟩ := scalar_div_rem n d positive
  let project : core.result.Result (UScalar ty × UScalar ty) CompactDivisionError →
      Result (UScalar ty × UScalar ty)
    | .Ok pair => .ok pair
    | .Err _ => .ok (q, r)
  have effect := congrArg (fun m => Std.bind m project) run
  refine ⟨q, r, ?_, qVal, rVal⟩
  simpa only [Std.bind_assoc, Std.bind_ok, Std.bind_tc_eq, project] using effect

private def retainedWords (bits zeroBits : U32) : Result Usize := do
  let total ← bits + 63#u32
  let significant ← total - zeroBits
  let rounded ← significant >>> 6#i32
  ok (UScalar.cast .Usize rounded)

private theorem retainedWordsReturns (bits zeroBits : U32) (small : bits.val ≤ 128)
    (zeroBound : zeroBits.val ≤ bits.val) : ∃ used, retainedWords bits zeroBits = .ok used := by
  obtain ⟨total, totalRun, totalVal⟩ := checked
    (U32.add_spec (x := bits) (y := 63#u32) (by scalar_tac))
  obtain ⟨significant, subRun, _, _⟩ := checked
    (U32.sub_spec (x := total) (y := zeroBits) (by scalar_tac))
  obtain ⟨rounded, roundedRun, _, _⟩ := checked
    (U32.ShiftRight_IScalar_spec significant 6#i32 (by decide) (by decide))
  exact ⟨UScalar.cast .Usize rounded, by
    simp only [retainedWords, totalRun, subRun, roundedRun, Std.bind_ok]⟩

private theorem zeros_le_width {ty : UScalarTy} (x : UScalar ty) :
    (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat ≤ ty.numBits := by
  rw [BitVec.toNat_ofNat]
  unfold BitVec.leadingZeros
  split
  · exact Nat.mod_le _ _
  · exact (Nat.mod_le _ _).trans (Nat.sub_le .. |>.trans (Nat.sub_le ..))

private theorem two_digits_leading (k u : Nat) (positive : 0 < k) (small : u < 10 ^ k) :
    let divisor := 10 ^ (k - 2)
    let digit := u / divisor
    let pair := digit * (if k = 1 then 10 else 1)
    pair < 100 ∧ Leading k u pair (u != digit * divisor) := by
  by_cases one : k = 1
  · subst k
    change u < 10 at small
    refine ⟨by simp; omega, ⟨0, ?_, by decide, ?_⟩⟩
    · simp
      omega
    · simp
  · have split : 10 ^ k = 10 ^ (k - 2) * 100 := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add, show (10 : Nat) ^ 2 = 100 by decide]
    have fit : u / 10 ^ (k - 2) < 100 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
      (by rwa [Nat.mul_comm, ← split])
    simp only [one, ite_false, Nat.mul_one]
    refine ⟨fit, ⟨100 * (u % 10 ^ (k - 2)), ?_, ?_, ?_⟩⟩
    · have balance := Nat.mod_add_div u (10 ^ (k - 2))
      calc
        100 * u = 100 * (u % 10 ^ (k - 2) + 10 ^ (k - 2) * (u / 10 ^ (k - 2))) :=
          congrArg (100 * ·) balance.symm
        _ = u / 10 ^ (k - 2) * 10 ^ k + 100 * (u % 10 ^ (k - 2)) := by rw [split]; ring
    · rw [split, Nat.mul_comm (10 ^ (k - 2)) 100]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt u (Nat.pow_pos (by decide : 0 < (10 : Nat))))
        (by decide : 0 < (100 : Nat))
    · have balance := Nat.mod_add_div u (10 ^ (k - 2))
      rw [Nat.mul_comm (10 ^ (k - 2))] at balance
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne]
      omega

private def discardTail {ty : UScalarTy} (power : U32 → Result (UScalar ty))
    (castWord : UScalar ty → U64) (used : UScalar ty → Result Usize)
    (places : U128) (q r : UScalar ty) : Result (UScalar ty × decimal_discard.Discard) := do
  let divisor ← power (core.num.U32.saturating_sub (UScalar.cast .U32 places) 2#u32)
  let leading ← r / divisor
  let length ← used q
  let multiplier ← if places = 1#u128 then ok 10#u64 else ok 1#u64
  let pair ← castWord leading * multiplier
  let leadingPart ← leading * divisor
  ok (q, ⟨length, pair, r != leadingPart⟩)

private theorem discard_tail_correct {ty : UScalarTy}
    (power : U32 → Result (UScalar ty)) (limit : Nat) (limitBound : limit ≤ 38)
    (powerCorrect : ∀ k : U32, k.val ≤ limit → ∃ factor, power k = .ok factor ∧ factor.val = 10 ^ k.val)
    (castWord : UScalar ty → U64) (castValue : ∀ x, x.val < 100 → (castWord x).val = x.val)
    (used : UScalar ty → Result Usize) (usedReturns : ∀ x, ∃ len, used x = .ok len)
    (places : U128) (q r : UScalar ty) (positive : 0 < places.val) (bound : places.val ≤ limit + 2)
    (remainder : r.val < 10 ^ places.val) :
    ∃ dropped, discardTail power castWord used places q r = .ok (q, dropped) ∧
      Leading places.val r.val dropped.leading_two.val dropped.sticky := by
  let places32 := UScalar.cast .U32 places
  have placesVal : places32.val = places.val := by
    change (UScalar.cast .U32 places).val = places.val
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change places.val < 4294967296; omega)
  let split := core.num.U32.saturating_sub places32 2#u32
  have splitVal : split.val = places.val - 2 := by
    change (BitVec.ofNat 32 (places32.val - 2)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : places32.val - 2 < 2 ^ 32), placesVal]
  obtain ⟨divisor, divisorRun, divisorVal⟩ := powerCorrect split (by omega)
  have posD : 0 < divisor.val := by rw [divisorVal]; positivity
  obtain ⟨lead, leadRun, leadVal⟩ := UScalar.div_spec r (y := divisor) posD.ne'
  let multiplier := if places = 1#u128 then 10#u64 else 1#u64
  have multiplierVal : multiplier.val = if places.val = 1 then 10 else 1 := by
    simp only [multiplier, UScalar.eq_equiv, show (1#u128).val = 1 from rfl]
    split <;> rfl
  have leadSpec := two_digits_leading places.val r.val positive remainder
  have leadValue : lead.val = r.val / 10 ^ (places.val - 2) := by rw [leadVal, divisorVal, splitVal]
  have metrics : lead.val * multiplier.val < 100 ∧
      Leading places.val r.val (lead.val * multiplier.val) (r.val != lead.val * divisor.val) := by
    simpa only [leadValue, multiplierVal, divisorVal, splitVal] using leadSpec
  have leadBound : lead.val < 100 := by
    have multiplierPositive : 0 < multiplier.val := by rw [multiplierVal]; split <;> decide
    exact (Nat.le_mul_of_pos_right _ multiplierPositive).trans_lt metrics.1
  have casted := castValue lead leadBound
  obtain ⟨len, lenRun⟩ := usedReturns q
  obtain ⟨pair, pairRun, pairVal⟩ := checked (U64.mul_spec (x := castWord lead) (y := multiplier)
    (by rw [casted]; have := metrics.1; scalar_tac))
  have leadingFits : lead.val * divisor.val ≤ UScalar.max ty := by
    rw [leadVal, UScalar.max_def]
    have within := Nat.div_mul_le_self r.val divisor.val
    have := r.hBounds
    omega
  obtain ⟨part, partRun, partVal⟩ := checked (UScalar.mul_spec (x := lead) (y := divisor) leadingFits)
  refine ⟨⟨len, pair, r != part⟩, ?_, ?_⟩
  · unfold discardTail
    have multRun : (if places = 1#u128 then ok 10#u64 else ok 1#u64) = ok multiplier := by
      unfold multiplier
      split <;> rfl
    simp only [← show split = core.num.U32.saturating_sub (UScalar.cast .U32 places) 2#u32 from rfl,
      divisorRun, Std.bind_ok, leadRun, lenRun, multRun, pairRun, partRun]
  · have sticky : (r != part) = (r.val != lead.val * divisor.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      rw [← partVal]
      exact not_congr (UScalar.eq_equiv r part)
    simpa only [pairVal, casted, sticky] using metrics.2

private def discardCore {ty : UScalarTy} (zero : UScalar ty)
    (power : U32 → Result (UScalar ty)) (castWord : UScalar ty → U64)
    (used : UScalar ty → Result Usize) (self : UScalar ty) (places : U128)
    (digits : U128) : Result (UScalar ty × decimal_discard.Discard) := do
  let extreme ← digits + 2#u128
  if self = zero ∨ places > extreme then ok (zero, ⟨0#usize, 0#u64, self != zero⟩)
  else
    let (q, r) ← if places ≤ digits then do
        let factor ← power (UScalar.cast .U32 places)
        let q ← self / factor
        let product ← q * factor
        let r ← self - product
        ok (q, r)
      else ok (zero, self)
    discardTail power castWord used places q r

private theorem discard_core_correct {ty : UScalarTy} (limit : Nat) (zero : UScalar ty)
    (zeroVal : zero.val = 0) (low : limit ≤ 38) (high : 2 ^ ty.numBits ≤ 10 ^ (limit + 1))
    (power : U32 → Result (UScalar ty))
    (powerCorrect : ∀ k : U32, k.val ≤ limit → ∃ factor, power k = .ok factor ∧ factor.val = 10 ^ k.val)
    (castWord : UScalar ty → U64) (castValue : ∀ x, x.val < 100 → (castWord x).val = x.val)
    (used : UScalar ty → Result Usize) (usedReturns : ∀ x, ∃ len, used x = .ok len)
    (self : UScalar ty) (places digits : U128) (digitsVal : digits.val = limit)
    (positive : 0 < places.val) :
    ∃ q dropped, discardCore zero power castWord used self places digits = .ok (q, dropped) ∧
      Summary self.val places.val q.val dropped.leading_two.val dropped.sticky := by
  obtain ⟨extreme, extremeRun, extremeVal⟩ := checked (U128.add_spec (x := digits) (y := 2#u128) (by scalar_tac))
  change extreme.val = digits.val + 2 at extremeVal
  unfold discardCore
  rw [extremeRun, Std.bind_ok]
  by_cases all : self = zero ∨ places > extreme
  · rw [ite_eq_left all]
    have bound : 100 * self.val < 10 ^ places.val := by
      rcases all with none | large
      · rw [none, zeroVal, Nat.mul_zero]; positivity
      · have h : limit + 3 ≤ places.val := by change extreme.val < places.val at large; omega
        have limited : self.val < 10 ^ (limit + 1) := self.hBounds.trans_le high
        calc
          _ < 100 * 10 ^ (limit + 1) := Nat.mul_lt_mul_of_pos_left limited (by decide)
          _ = 10 ^ (limit + 3) := by
            conv_rhs => rw [show limit + 3 = 2 + (limit + 1) by omega, pow_add,
              show (10 : Nat) ^ 2 = 100 by decide]
          _ ≤ _ := Nat.pow_le_pow_right (by decide) h
    refine ⟨zero, ⟨0#usize, 0#u64, self != zero⟩, rfl, self.val, ?_, ?_, ?_⟩
    · simp [zeroVal]
    · omega
    · refine ⟨100 * self.val, by simp, bound, ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne, UScalar.eq_equiv, zeroVal]
  · rw [ite_eq_right all]
    have fit : places.val ≤ limit + 2 := by
      have le : ¬ places > extreme := fun h => all (Or.inr h)
      change ¬ extreme.val < places.val at le
      omega
    have split : ∃ q r, (if places ≤ digits then do
          let factor ← power (UScalar.cast .U32 places)
          let q ← self / factor
          let product ← q * factor
          let r ← self - product
          ok (q, r)
        else ok (zero, self)) = .ok (q, r) ∧
        self.val = q.val * 10 ^ places.val + r.val ∧ r.val < 10 ^ places.val := by
      by_cases contained : places ≤ digits
      · rw [ite_eq_left contained]
        let cast := UScalar.cast .U32 places
        have cv : cast.val = places.val := by
          change (UScalar.cast .U32 places).val = places.val
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by change places.val < 4294967296; omega)
        obtain ⟨factor, factorRun, factorVal⟩ := powerCorrect cast (by
          change places.val ≤ digits.val at contained
          omega)
        have factorPos : 0 < factor.val := by rw [factorVal]; positivity
        obtain ⟨q, r, run, qVal, rVal⟩ := divPair self factor factorPos
        rw [factorVal, cv] at qVal rVal
        refine ⟨q, r, ?_, ?_, by rw [rVal]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        · rw [show power (UScalar.cast .U32 places) = .ok factor from factorRun, Std.bind_ok]
          exact run
        · rw [qVal, rVal, Nat.mul_comm, Nat.div_add_mod]
      · rw [ite_eq_right contained]
        have permissive : limit + 1 ≤ places.val := by
          change ¬ places.val ≤ digits.val at contained
          omega
        exact ⟨zero, self, rfl, by simp [zeroVal], self.hBounds.trans_le
          (high.trans (Nat.pow_le_pow_right (by decide) permissive))⟩
    obtain ⟨q, r, run, balance, rest⟩ := split
    obtain ⟨out, tail, lead⟩ := discard_tail_correct power limit low powerCorrect castWord castValue used usedReturns
      places q r positive fit rest
    exact ⟨q, out, by rw [run, Std.bind_ok]; exact tail, r.val, balance, rest, lead⟩

private theorem discard_word_summary (self : U64) (places : U128) (positive : 0 < places.val) :
    ∃ q dropped, U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard self places =
      .ok (q, dropped) ∧ Summary self.val places.val q.val dropped.leading_two.val dropped.sticky := by
  let used (q : U64) := retainedWords core.num.U64.BITS (core.num.U64.leading_zeros q)
  have usedReturns : ∀ q, ∃ len, used q = .ok len := fun q =>
    retainedWordsReturns _ _ (by decide) (zeros_le_width q)
  obtain ⟨q, dropped, coreRun, summary⟩ := discard_core_correct 19 (0#u64) rfl (by decide)
    (by decide) decimal_limb.small_power10 small_power10_correct id (fun _ _ => rfl)
    used usedReturns self places 19#u128 rfl positive
  refine ⟨q, dropped, ?_, summary⟩
  have shiftNonzero : places ≠ 0#u128 := fun eq => by rw [eq] at positive; contradiction
  have placesBne : (places != 0#u128) = true := bne_iff_ne.mpr shiftNonzero
  have cap : (19#u128 + 2#u128 : Result U128) = .ok 21#u128 := by
    obtain ⟨r, run, value⟩ := checked (U128.add_spec (x := 19#u128) (y := 2#u128) (by scalar_tac))
    rw [run]; exact congrArg Result.ok (UScalar.eq_of_val_eq value)
  simp only [discardCore, cap, Std.bind_ok] at coreRun
  unfold U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
  by_cases zero : self = 0#u64
  · simpa only [shiftNonzero, ite_false, zero, ite_true, true_or, Std.bind_ok, placesBne,
      bne_self_eq_false] using coreRun
  · by_cases large : places > 21#u128
    · simpa only [shiftNonzero, zero, large, ite_false, ite_true, false_or,
        cap, Std.bind_ok, placesBne] using coreRun
    · simp only [shiftNonzero, zero, large, ite_false, cap, Std.bind_ok]
      simp only [zero, large, false_or, ite_false, discardTail, used, retainedWords, id,
        Std.bind_assoc, Std.lift, Std.bind_ok] at coreRun ⊢
      convert coreRun using 1

private theorem discard_double_word_summary (self : U128) (places : U128) (positive : 0 < places.val) :
    ∃ q dropped, U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard self places =
      .ok (q, dropped) ∧ Summary self.val places.val q.val dropped.leading_two.val dropped.sticky := by
  let used (q : U128) := retainedWords core.num.U128.BITS (core.num.U128.leading_zeros q)
  have usedReturns : ∀ q, ∃ len, used q = .ok len := fun q =>
    retainedWordsReturns _ _ (by decide) (zeros_le_width q)
  have castValue (q : U128) (bound : q.val < 100) : (UScalar.cast .U64 q).val = q.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (bound.trans (by decide))
  obtain ⟨q, dropped, coreRun, summary⟩ := discard_core_correct 38 (0#u128) rfl (by decide)
    (by decide) decimal_limb.power10_u128 power10_u128_correct (UScalar.cast .U64) castValue
    used usedReturns self places 38#u128 rfl positive
  refine ⟨q, dropped, ?_, summary⟩
  have shiftNonzero : places ≠ 0#u128 := fun eq => by rw [eq] at positive; contradiction
  have placesBne : (places != 0#u128) = true := bne_iff_ne.mpr shiftNonzero
  have cap : (38#u128 + 2#u128 : Result U128) = .ok 40#u128 := by
    obtain ⟨r, run, value⟩ := checked (U128.add_spec (x := 38#u128) (y := 2#u128) (by scalar_tac))
    rw [run]; exact congrArg Result.ok (UScalar.eq_of_val_eq value)
  simp only [discardCore, cap, Std.bind_ok] at coreRun
  unfold U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
  by_cases zero : self = 0#u128
  · simpa only [shiftNonzero, ite_false, zero, ite_true, true_or, Std.bind_ok, placesBne,
      bne_self_eq_false] using coreRun
  · by_cases large : places > 40#u128
    · simpa only [shiftNonzero, zero, large, ite_false, ite_true, false_or,
        cap, Std.bind_ok, placesBne] using coreRun
    · simp only [shiftNonzero, zero, large, ite_false, cap, Std.bind_ok]
      simp only [zero, large, false_or, ite_false, discardTail, used, retainedWords,
        Std.bind_assoc, Std.lift, Std.bind_ok] at coreRun ⊢
      convert coreRun using 1

private theorem scalar_quantum_negative {ty : UScalarTy}
    (inst : wide.DivisionCoefficient (UScalar ty)) (n d : UScalar ty) (delta quantum : I128)
    (domain : InScalarQuantumDomain ty.numBits n.val d.val delta.val quantum.val)
    (negative : delta.val < quantum.val)
    (division : ∃ q r, inst.div_rem n d = .ok (.Ok (q, r)) ∧
      q.val = n.val / d.val ∧ r.val = n.val % d.val)
    (discard : ∀ r places, 0 < places.val →
      ∃ q out, inst.decimal_discardDiscardCoefficientInst.discard r places = .ok (q, out) ∧
        Summary r.val places.val q.val out.leading_two.val out.sticky)
    (isZero : ∀ r, inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero
      r = .ok (decide (r.val = 0))) :
    ∃ result, wide.quantum_quotient inst n d delta quantum = .ok result ∧
      ScalarQuantumResultMatches (fun n : UScalar ty => n.val)
        (scalarQuantumFields ty.numBits n.val d.val delta.val quantum.val) result := by
  obtain ⟨_, hd, dl, dh, ql, qh, _, _, _⟩ := domain
  have bounds : I128.min < delta.val - quantum.val ∧ delta.val - quantum.val ≤ I128.max := by
    rw [I128.min_eq, I128.max_eq]
    omega
  obtain ⟨shift, shiftRun, shiftVal⟩ := checked (I128.sub_spec (x := delta) (y := quantum) bounds.1.le bounds.2)
  have shifted : shift < 0#i128 := by change shift.val < 0; omega
  have hmin : shift.val ≠ IScalar.min .I128 := by rw [IScalar.min_IScalarTy_I128_eq]; omega
  obtain ⟨positiveShift, negRun, negVal⟩ := checked (IScalar.neg_step shift hmin)
  let places := IScalar.hcast .U128 positiveShift
  have placesVal : places.val = (quantum.val - delta.val).toNat := by
    have h := (WP.spec_ok places).mp (IScalar.hcast_inBounds_spec .U128 positiveShift (by scalar_tac))
    omega
  have placesPos : 0 < places.val := by omega
  obtain ⟨pre, rem, divRun, preVal, remVal⟩ := division
  obtain ⟨q, out, discRun, tail, divSummary, tailBound, leading⟩ := discard pre places placesPos
  have divBalance : n.val = pre.val * d.val + rem.val := by
    rw [preVal, remVal, Nat.mul_comm, Nat.div_add_mod]
  have remBound : rem.val < d.val := remVal.symm ▸ Nat.mod_lt _ hd
  obtain ⟨qVal, rVal⟩ := Feelite.QuantumNegativeShift.two_divisions n.val d.val pre.val rem.val
    q.val tail places.val divBalance remBound divSummary tailBound
  have midpoint := Feelite.AggregateDecimalDownshift.midpoint out places.val tail d.val rem.val placesPos tailBound remBound leading
  have more := Feelite.AggregateDecimalDownshift.nonzeroFromLeading leading
  let den := d.val * 10 ^ places.val
  let r := n.val % den
  have midpointRun : out.midpoint (!decide (rem.val = 0)) = .ok (compare (2 * r) den) := by
    rw [show (!decide (rem.val = 0)) = decide (rem.val ≠ 0) by simp]
    rw [show compare (2 * r) den = compare (2 * (d.val * tail + rem.val)) den by dsimp [r, den]; rw [rVal]]
    exact midpoint
  have nonzeroTail : (if decide (tail ≠ 0) then true else !decide (rem.val = 0)) = (r != 0) := by
    change (if decide (tail ≠ 0) then true else !decide (rem.val = 0)) =
      (n.val % (d.val * 10 ^ places.val) != 0)
    rw [rVal]
    by_cases t : tail = 0 <;> by_cases nz : rem.val = 0 <;>
      simp [t, nz, hd.ne', Nat.add_eq_zero_iff]
  let packet := wide.QuantumQuotient.mk q quantum (compare (2 * r) den) (r != 0)
  refine ⟨.Ok packet, ?_, ?_⟩
  · unfold wide.quantum_quotient
    simp only [shiftRun, Std.bind_ok, shifted, ite_true, divRun, core.result.Result.Insts.CoreOpsTry.branch,
      Std.uncurry_apply_pair]
    rw [show (-.shift : Result I128) = .ok positiveShift from negRun, Std.bind_ok]
    simp only [Std.lift, Std.bind_ok, ← show places = IScalar.hcast .U128 positiveShift from rfl,
      discRun, Std.uncurry_apply_pair, isZero, more]
    have eqNot : decide (¬ (decide (rem.val = 0)) = true) = !decide (rem.val = 0) := by simp
    simp only [eqNot, midpointRun, Std.bind_ok]
    have assembled := congrArg (fun b : Bool => (Result.ok (.Ok
      (wide.QuantumQuotient.mk q quantum (compare (2 * r) den) b)) : Result (ScalarQuantumResult (UScalar ty))))
      nonzeroTail
    cases flag : decide (tail ≠ 0) <;>
      simpa only [flag, Bool.false_eq_true, ite_false, ite_true, packet] using assembled
  · have fit : n.val / den < 2 ^ ty.numBits := (Nat.div_le_self ..).trans_lt n.hBounds
    have fields : quantumFields n.val d.val delta.val quantum.val =
        some ⟨n.val / den, quantum.val, compare (2 * r) den, r != 0⟩ := by
      simp [quantumFields, negative, ← placesVal, den, r]
    simp only [scalarQuantumFields, fields, Option.filter, fit, decide_true, ite_true,
      ScalarQuantumResultMatches, packet]
    exact ⟨le_rfl, by simpa [den] using qVal.symm, fun _ => trivial, trivial, trivial⟩

theorem word_quantum_contract (c : StandardLibraryContracts extracted) :
    ScalarQuantumPremise 64 (fun n : U64 => n.val)
      (wide.quantum_quotient U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient) := by
  intro n d delta quantum domain
  by_cases negative : delta.val < quantum.val
  · apply scalar_quantum_negative _ n d delta quantum domain negative
      (word_div_rem_correct n d domain.2.1) discard_word_summary
    intro r
    change Result.ok (decide (r = 0#u64)) = Result.ok (decide (r.val = 0))
    simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  · exact word_quantum_nonnegative c n d delta quantum domain (Int.le_of_not_gt negative)

theorem double_word_quantum_contract (c : StandardLibraryContracts extracted) :
    ScalarQuantumPremise 128 (fun n : U128 => n.val)
      (wide.quantum_quotient U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient) := by
  intro n d delta quantum domain
  by_cases negative : delta.val < quantum.val
  · apply scalar_quantum_negative _ n d delta quantum domain negative
      (double_word_div_rem_correct n d domain.2.1) discard_double_word_summary
    intro r
    change Result.ok (decide (r = 0#u128)) = Result.ok (decide (r.val = 0))
    simp only [UScalar.eq_equiv, show (0#u128).val = 0 from rfl]
  · exact double_word_quantum_nonnegative c n d delta quantum domain (Int.le_of_not_gt negative)

end Feelite.QuantumModelNarrow
