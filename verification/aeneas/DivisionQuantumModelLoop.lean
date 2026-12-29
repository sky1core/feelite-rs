import DivisionQuantumModelInvariant
import DivisionQuantumModelAppend
import DivisionLimbQuotientNarrow
import DivisionQuantumPrimitiveContracts

namespace Feelite.QuantumModelLoop

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open Feelite.QuantumControl Feelite.QuantumModelArithmetic Feelite.QuantumModelInvariant
open Feelite.QuantumPrimitiveContracts Feelite.QuantumModelAppend
open Feelite.DivisionLimbQuotientNarrow (Primitives division_correct_narrow integer_words_correct_narrow)
open feelite_decnum feelite_decnum.fixed_division feelite_decnum.fixed_division.wide
open feelite_decnum.Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient (scaled_div_rem_loop)

def LoopInv (n d : Nat) (delta : Int) (quantum : I128) (s : LoopState) : Prop :=
  ∃ i, InvAt n d (delta-quantum.val).toNat i (delta - quantum.val) s

def measure (s : LoopState) : Nat := s.2.2.val.toNat

noncomputable section

abbrev WidenPlaces : Prop :=
  ∀ x : U32, ∃ y, I128.Insts.CoreConvertFromU32.from x = .ok y ∧ y.val = (x.val : Int)

abbrev ScaledLoopResult := core.result.Result LoopState CompactDivisionError
private abbrev Step := Result (ControlFlow LoopState ScaledLoopResult)

private theorem chunk_length (widen : WidenPlaces) (place : I128) (hq : 0 < place.val) :
    ∃ k : U32, (do
      let bound ← I128.Insts.CoreConvertFromU32.from decimal_limb.POWER10_CHUNK_DIGITS
      let amount ← lift (core.cmp.impls.OrdI128.min place bound)
      lift (IScalar.hcast .U32 amount)) = .ok k ∧
      k.val = min place.val.toNat 19 := by
  obtain ⟨cap, capRun, capValue⟩ := widen decimal_limb.POWER10_CHUNK_DIGITS
  let amount := core.cmp.impls.OrdI128.min place cap
  have capVal : cap.val = 19 := capValue.trans (by decide +kernel)
  have amountVal : amount.val = min place.val 19 := by
    rw [core.cmp.impls.OrdI128.min_val, capVal]
  have castRange : 0 ≤ amount.val ∧ amount.val ≤ (UScalar.max .U32 : Int) := by
    rw [amountVal]
    rw [show (UScalar.max .U32 : Nat) = 4294967295 by rw [UScalar.max]; decide]
    omega
  obtain ⟨k, cast, castVal⟩ := checked (IScalar.hcast_inBounds_spec .U32 amount castRange)
  refine ⟨k, ?_, ?_⟩
  · simpa only [capRun, Std.bind_tc_eq, Std.bind_ok, Std.lift, amount] using cast
  · rw [amountVal] at castVal
    omega

private def scaleRemainder (r : Uint256) (places : U32) : Result (Array U64 5#usize) := do
  let a ← Array.index_usize r 0#usize
  let b ← Array.index_usize r 1#usize
  let c ← Array.index_usize r 2#usize
  let d ← Array.index_usize r 3#usize
  let (s, back) ← lift (Array.to_slice_mut (Array.make 5#usize [a,b,c,d,0#u64]))
  let used ← payload.integer_words r.to_slice
  let (_, out) ← decimal_limb.scale_words s used (core.convert.num.FromU64U32.from places)
  ok (back out)

private theorem scale_remainder (c : Primitives) (mul : CarryMulAdd)
    (first : FirstWordMut)
    (r : Uint256) (nonzero : coefficientValue r ≠ 0) (places : U32) (pos : 0 < places.val) (bound : places.val ≤ 19) :
    ∃ scaled, scaleRemainder r places = .ok scaled ∧
      wordsValue scaled.val = coefficientValue r * 10^places.val := by
  obtain ⟨u, used, trim⟩ := integer_words_correct_narrow c r.to_slice
    (Or.inl (uint256_slice_length r))
  rw [slice_array_val] at trim
  obtain ⟨a,b,e,f,rVal⟩ := four_words r.val (uint256_length r)
  let input : Array U64 5#usize := Array.make 5#usize [a,b,e,f,0#u64]
  let width := core.convert.num.FromU64U32.from places
  have wVal : width.val = places.val := core.convert.num.FromU64U32.from_val_eq _
  have inputVal : input.val = r.val ++ [0#u64] := by rw [rVal]; rfl
  have lowVal : wordsValue input.val = coefficientValue r := by
    rw [inputVal, words_append, words_cons, words_nil, ← coefficient_words]
    simp
  have tailZero : wordsValue (input.to_slice.val.drop u.val) = 0 := by
    rw [slice_array_val, inputVal, List.drop_append_of_le_length trim.1, trim.2.1]
    simp [words_append]
  have fits : wordsValue input.to_slice.val * 10^width.val < radix^input.to_slice.val.length := by
    rw [slice_array_val, lowVal, wVal, input.property]
    have upper : 10^places.val < radix :=
      (Nat.pow_le_pow_right (by decide) bound).trans_lt (by decide)
    change coefficientValue r * 10^places.val < radix ^ 5
    exact Nat.mul_lt_mul_of_lt_of_le (coefficientValue_lt r) upper.le
      (show 0 < radix by decide)
  have usedPositive : 0 < u.val := by
    by_contra! zero
    have value := trim.value
    rw [show u.val = 0 by omega, List.take_zero, words_nil, ← coefficient_words] at value
    exact nonzero value.symm
  obtain ⟨counts, out, run, len, value⟩ :=
    scale_chunk mul first input.to_slice u width
      (by rw [slice_array_val, input.property]; change u.val ≤ 5; exact trim.1.trans (by rw [uint256_length]; decide))
      usedPositive (by rw [slice_array_val, input.property]; decide)
      (by rwa [wVal]) (by rwa [wVal]) tailZero fits
  refine ⟨Array.from_slice input out, ?_, ?_⟩
  · unfold scaleRemainder
    simp only [Array.index_usize, Array.getElem?_Usize_eq, rVal,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.lift, Std.bind_ok]
    change Std.bind (payload.integer_words r.to_slice) _ = _
    rw [used, Std.bind_ok]
    change Std.bind (decimal_limb.scale_words input.to_slice u width) _ = _
    rw [run, Std.bind_ok]
    rfl
  · rw [Array.from_slice_val _ _ (len.trans input.property), value, slice_array_val, lowVal, wVal]

private def appendChunk (q next : Uint256) (place : I128) (k : U32) (digits : U64) : Step := do
  let (s, back) ← lift (Array.to_slice_mut q)
  let factor ← decimal_limb.small_power10 k
  let (carry, out) ← radix_carry.multiply_add s factor digits
  if carry != 0#u64 then ok (.done (.Err .Unrepresentable))
  else
    let gap ← I128.Insts.CoreConvertFromU32.from k
    let p ← place - gap
    ok (.cont (back out, next, p))

private theorem append_chunk (widen : WidenPlaces) (mul : CarryMulAdd) (q next : Uint256) (place : I128)
    (k : U32) (digits : U64) (bound : k.val ≤ 19)
    (limit : I128.min ≤ place.val - (k.val : Int)) :
    let total := coefficientValue q * 10^k.val + digits.val
    if total < capacity then
      ∃ out p, appendChunk q next place k digits = .ok (.cont (out, next, p)) ∧
        coefficientValue out = total ∧ p.val = place.val - (k.val : Int)
    else appendChunk q next place k digits = .ok (.done (.Err .Unrepresentable)) := by
  obtain ⟨factor, factorRun, fv⟩ := small_power10_correct k bound
  obtain ⟨carry, out, run, len, eq⟩ := multiply_add_correct mul q.to_slice factor digits
  have width : out.val.length = 4 := len.trans (uint256_slice_length q)
  let output := Array.from_slice q out
  have total : coefficientValue output + carry.val * capacity =
      coefficientValue q * 10^k.val + digits.val := by
    rw [coefficient_words, Array.from_slice_val _ _ width]
    rw [uint256_slice_length, slice_array_val, ← coefficient_words, fv] at eq
    exact eq
  have fit : carry = 0#u64 ↔ coefficientValue q * 10^k.val + digits.val < capacity := by
    constructor
    · intro h
      rw [h, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] at total
      rw [← total]
      exact coefficientValue_lt _
    · intro h
      apply UScalar.eq_of_val_eq
      change carry.val = 0
      by_contra hn
      have large := Nat.mul_le_mul_right capacity (Nat.pos_of_ne_zero hn)
      rw [Nat.one_mul] at large
      omega
  by_cases h : carry = 0#u64
  · rw [ite_eq_left (fit.mp h)]
    obtain ⟨gap, gapRun, gv⟩ := widen k
    obtain ⟨p, sub, pv⟩ := checked (I128.sub_spec (x := place) (y := gap)
      (by rwa [gv]) (by
        have h := place.hBounds.2
        change place.val < 170141183460469231731687303715884105728 at h
        rw [I128.max_eq, gv]
        omega))
    have hv := total
    rw [h, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hv
    refine ⟨output, p, ?_, hv, by rwa [gv] at pv⟩
    simp only [appendChunk, Std.lift, Std.bind_ok, factorRun, output]
    change Std.bind (radix_carry.multiply_add q.to_slice factor digits) _ = _
    rw [run, Std.bind_ok]
    simp [h, gapRun, sub]
  · rw [ite_eq_right (mt fit.mpr h)]
    simp only [appendChunk, Std.lift, Std.bind_ok, factorRun]
    change Std.bind (radix_carry.multiply_add q.to_slice factor digits) _ = _
    rw [run, Std.bind_ok]
    have hn : carry.val ≠ 0 := fun v => h (UScalar.eq_of_val_eq v)
    simp [hn]

private theorem low_word {w : Usize} (a : Array U64 w) (room : 0 < a.val.length)
    (small : wordsValue a.val < radix) :
    ∃ x, Array.index_usize a 0#usize = .ok x ∧ x.val = wordsValue a.val := by
  obtain ⟨x, run, value⟩ := checked (Array.index_usize_spec a 0#usize room)
  refine ⟨x, run, ?_⟩
  cases h : a.val with
  | nil => simp [h] at room
  | cons head rest =>
    have hx : x = head := by
      have hrun := run
      rw [Array.index_usize, Array.getElem?_Usize_eq, h] at hrun
      exact (Result.ok_injective hrun).symm
    have equation : wordsValue a.val = x.val + radix * wordsValue rest := by
      rw [h, hx, words_cons]
    have zero : wordsValue rest = 0 := by
      by_contra z
      have bound := Nat.mul_le_mul_left radix (Nat.pos_of_ne_zero z)
      rw [Nat.mul_one] at bound
      omega
    rw [← h, equation, zero, Nat.mul_zero, Nat.add_zero]

def ScaledLoopMatches (n d : Nat) (delta : Int) (quantum : I128) : ScaledLoopResult → Prop
  | .Ok state => ∃ i, InvAt n d (delta - quantum.val).toNat i (delta - quantum.val) state ∧
      (i = (delta - quantum.val).toNat ∨ coefficientValue state.2.1 = 0)
  | .Err .Unrepresentable => quantumFields n d delta quantum.val = none
  | .Err _ => False

private def StepSpec (n d : Nat) (delta : Int) (quantum : I128) (s : LoopState) :
    ControlFlow LoopState ScaledLoopResult → Prop
  | .done r => ScaledLoopMatches n d delta quantum r
  | .cont t => LoopInv n d delta quantum t ∧ measure t < measure s

private theorem complete_chunk (widen : WidenPlaces) (mul : CarryMulAdd) (n : Nat) (divisor : Uint256)
    (delta : Int) (quantum : I128) (s : LoopState) (i : Nat)
    (hq : quantum.val ≤ delta) (inv : InvAt n (coefficientValue divisor)
      (delta-quantum.val).toNat i (delta - quantum.val) s)
    (next : Uint256) (nextBound : coefficientValue next < coefficientValue divisor)
    (p : U32) (digit : U64) (pos : 0 < p.val) (bound : p.val ≤ 19)
    (room : i+p.val ≤ (delta-quantum.val).toNat)
    (balance : coefficientValue s.2.1 * 10^p.val =
      digit.val * coefficientValue divisor + coefficientValue next)
    (last : coefficientValue next ≠ 0 ∨ digit.val % 10 ≠ 0) :
    appendChunk s.1 next s.2.2 p digit ⦃ StepSpec n (coefficientValue divisor) delta quantum s ⦄ := by
  let d := coefficientValue divisor
  let k := p.val
  let total := coefficientValue s.1 * 10^k + digit.val
  have hd : 0 < d := by omega
  have hqdiff := Int.toNat_of_nonneg (show 0 ≤ delta-quantum.val by omega)
  have eq := balance
  rw [inv.remainder] at eq
  obtain ⟨prefixVal, rem⟩ := chunk_divmod n d i k digit.val (coefficientValue next)
    hd nextBound eq
  have past := nonzero_before_chunk_end hd pos nextBound eq last
  have hp := inv.place
  have lbound : I128.min ≤ s.2.2.val - (p.val : Int) := by
    rw [I128.min_eq]
    omega
  have app := append_chunk widen mul s.1 next s.2.2 p digit bound lbound
  by_cases fits : total < capacity
  · rw [ite_eq_left fits] at app
    obtain ⟨out, loc, run, val, locVal⟩ := app
    rw [run, WP.spec_ok]
    change LoopInv n d delta quantum (out,next,loc) ∧ _
    refine ⟨⟨i+k, room, ?_, ?_, rem.symm, past⟩, ?_⟩
    · change loc.val = delta - quantum.val - ((i+k : Nat) : Int)
      omega
    · rw [prefixVal, ← inv.coefficient]
      exact val
    · unfold measure
      change loc.val.toNat < s.2.2.val.toNat
      omega
  · rw [ite_eq_right fits] at app
    rw [app, WP.spec_ok]
    have overflow : capacity ≤ quotientPrefix n d (i+k) := by
      rw [prefixVal, ← inv.coefficient]
      exact Nat.le_of_not_gt fits
    exact fields_reject_chunk_overflow n d (i+k) hq room past overflow

theorem loop_step (c : Primitives) (mul : CarryMulAdd)
    (first : FirstWordMut) (widen : WidenPlaces)
    (n : Nat) (divisor : Uint256) (delta : Int) (quantum : I128)
    (hq : quantum.val ≤ delta)
    (hd : 0 < coefficientValue divisor) (s : LoopState)
    (hInv : LoopInv n (coefficientValue divisor) delta quantum s) :
    scaled_div_rem_loop.body divisor s.1 s.2.1 s.2.2
      ⦃ StepSpec n (coefficientValue divisor) delta quantum s ⦄ := by
  let d := coefficientValue divisor
  let r := s.2.1
  let place := s.2.2
  obtain ⟨i, inv⟩ := hInv
  have steps := Int.toNat_of_nonneg (show 0 ≤ delta-quantum.val by omega)
  have loc : place.val = delta - quantum.val - (i : Int) := inv.place
  have remainderIsZero := is_zero_correct r
  have hi := inv.index
  have hrlt : coefficientValue r < d := inv.remainder.symm ▸ Nat.mod_lt _ hd
  by_cases active : place > 0#i128
  · have hgt : 0 < place.val := active
    by_cases zero : coefficientValue r = 0
    · unfold scaled_div_rem_loop.body
      rw [ite_eq_left active]
      nth_rewrite 1 [remainderIsZero]
      simp only [zero, decide_true, Std.bind_ok, ite_true]
      rw [WP.spec_ok]
      exact ⟨i, inv, Or.inr zero⟩
    · obtain ⟨k, lengthRun, kVal⟩ := chunk_length widen place hgt
      have positive : 0 < k.val := by omega
      have maxChunk : k.val ≤ 19 := by omega
      have room : i+k.val ≤ (delta-quantum.val).toNat := by omega
      obtain ⟨scaled, scaleRun, scaledVal⟩ := scale_remainder c mul first r zero k positive maxChunk
      obtain ⟨raw, next, divRun, rem, divEq⟩ := division_correct_narrow c scaled divisor hd
        (Or.inr (Or.inl scaled.property))
      have qBound : wordsValue raw.val < radix := by
        have powerBound : (10 : Nat)^k.val < radix :=
          (Nat.pow_le_pow_right (by decide) maxChunk).trans_lt (by decide)
        have upper : wordsValue scaled.val < radix * d := by
          rw [scaledVal, Nat.mul_comm radix]
          exact Nat.mul_lt_mul_of_lt_of_le hrlt powerBound.le (Nat.pow_pos (by decide))
        by_contra! tooLarge
        have lower := Nat.mul_le_mul_right d tooLarge
        change wordsValue scaled.val < radix * coefficientValue divisor at upper
        rw [divEq] at upper
        change radix * coefficientValue divisor ≤ wordsValue raw.val * coefficientValue divisor at lower
        omega
      obtain ⟨digits, digitRun, digitVal⟩ := low_word raw (by rw [raw.property]; decide) qBound
      have equation : coefficientValue r * 10^k.val = digits.val * d + coefficientValue next := by
        rw [digitVal, ← scaledVal]
        exact divEq
      unfold scaled_div_rem_loop.body
      rw [ite_eq_left active, remainderIsZero]
      simp only [zero, decide_false, Std.bind_ok, Bool.false_eq_true, ite_false]
      let finish (count : U32) (digits : U64) (next : Uint256) : Step := do
        let exactTail ← Uint256.is_zero next
        let (p, z) ←
          if exactTail then do
            let (stripped, removed) ← decimal_factors.strip_word_trailing_zeros digits
            let shorter ← count - removed
            ok (shorter, stripped)
          else ok (count, digits)
        appendChunk s.1 next place p z
      let afterScale (count : U32) (scaled : Array U64 5#usize) : Step := do
        let (q, next) ← fixed_division.fixed_limb_div_rem scaled divisor
        let digits ← Array.index_usize q 0#usize
        finish count digits next
      let resume (count : U32) : Step := Std.bind (scaleRemainder r count) (afterScale count)
      have lengthBind : (do
        let cap ← I128.Insts.CoreConvertFromU32.from decimal_limb.POWER10_CHUNK_DIGITS
        let amount ← lift (core.cmp.impls.OrdI128.min place cap)
        let count ← lift (IScalar.hcast .U32 amount)
        resume count) = resume k := by
        have eq := congrArg (fun m => Std.bind m resume) lengthRun
        simpa only [Std.bind_tc_eq, Std.bind_ok, Std.bind_assoc, Std.lift] using eq
      let q := s.1
      let activeBody : Step := do
        let i1 ←
          I128.Insts.CoreConvertFromU32.from decimal_limb.POWER10_CHUNK_DIGITS
        let i2 ← lift (core.cmp.impls.OrdI128.min place i1)
        let places ← lift (IScalar.hcast .U32 i2)
        let a ← Array.index_usize r 0#usize
        let b1 ← Array.index_usize r 1#usize
        let c ← Array.index_usize r 2#usize
        let d ← Array.index_usize r 3#usize
        let (s, to_slice_mut_back) ←
          lift (Array.to_slice_mut (Array.make 5#usize [ a, b1, c, d, 0#u64 ]))
        let s1 ← lift (Array.to_slice r)
        let i3 ← payload.integer_words s1
        let i4 ← lift (core.convert.num.FromU64U32.from places)
        let (_, s2) ← decimal_limb.scale_words s i3 i4
        let scaled := to_slice_mut_back s2
        let (a1, next) ← fixed_division.fixed_limb_div_rem scaled divisor
        let digits ← Array.index_usize a1 0#usize
        let b2 ← Uint256.is_zero next
        let (places1, digits1) ←
          if b2
          then
            do
            let (stripped, removed) ←
              decimal_factors.strip_word_trailing_zeros digits
            let places2 ← places - removed
            ok (places2, stripped)
          else ok (places, digits)
        let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut q)
        let i5 ← decimal_limb.small_power10 places1
        let (i6, s4) ← radix_carry.multiply_add s3 i5 digits1
        if i6 != 0#u64
        then
          ok (done (core.result.Result.Err
            CompactDivisionError.Unrepresentable))
        else
          let i7 ← I128.Insts.CoreConvertFromU32.from places1
          let place1 ← place - i7
          let a2 := to_slice_mut_back1 s4
          ok (cont (a2, next, place1))
      have factoring : activeBody = (do
        let cap ← I128.Insts.CoreConvertFromU32.from decimal_limb.POWER10_CHUNK_DIGITS
        let amount ← lift (core.cmp.impls.OrdI128.min place cap)
        let count ← lift (IScalar.hcast .U32 amount)
        resume count) := by
        simp only [activeBody, resume, scaleRemainder, afterScale, finish, appendChunk, q,
          Std.bind_assoc, Std.bind_ok, Std.lift, Array.to_slice_mut, Std.uncurry]
        rfl
      change activeBody ⦃ _ ⦄
      rw [factoring, lengthBind]
      unfold resume afterScale finish
      rw [scaleRun, Std.bind_ok, divRun, Std.bind_ok]
      change Std.bind (Array.index_usize raw 0#usize) _ ⦃ _ ⦄
      rw [digitRun, Std.bind_ok, is_zero_correct, Std.bind_ok]
      by_cases exactTail : coefficientValue next = 0
      · obtain ⟨z, removed, p, trim, shorter, ppos, plen, terminal, trimmedEq⟩ :=
          trim_correct (coefficientValue r) d (Nat.pos_of_ne_zero zero) hrlt k digits maxChunk
            (by simpa only [exactTail, Nat.add_zero] using equation)
        simp only [exactTail, decide_true, ite_true, trim, shorter, Std.bind_ok, Std.uncurry_apply_pair]
        apply complete_chunk widen mul n divisor delta quantum s i hq inv next rem p z
          ppos (plen.trans maxChunk) (by omega)
        · simpa only [exactTail, Nat.add_zero] using trimmedEq
        · exact Or.inr terminal
      · simp only [exactTail, decide_false, Bool.false_eq_true, ite_false, Std.bind_ok, Std.uncurry_apply_pair]
        exact complete_chunk widen mul n divisor delta quantum s i hq inv next rem k digits
          positive maxChunk room equation (Or.inl exactTail)
  · have nonpositive : place.val ≤ 0 := by
      change ¬ 0 < place.val at active
      exact Int.le_of_not_gt active
    have final : i = (delta-quantum.val).toNat := by omega
    unfold scaled_div_rem_loop.body
    rw [ite_eq_right active, WP.spec_ok]
    exact ⟨i, inv, Or.inl final⟩

theorem loop_correct (c : Primitives) (mul : CarryMulAdd)
    (first : FirstWordMut) (widen : WidenPlaces)
    (n : Nat) (d : Uint256) (delta : Int) (quantum : I128)
    (hq : quantum.val ≤ delta)
    (hd : 0 < coefficientValue d) (s : LoopState)
    (inv : LoopInv n (coefficientValue d) delta quantum s) :
    scaled_div_rem_loop d s.1 s.2.1 s.2.2 ⦃ ScaledLoopMatches n (coefficientValue d) delta quantum ⦄ := by
  unfold scaled_div_rem_loop
  apply loop.spec_decr_nat measure (LoopInv n (coefficientValue d) delta quantum)
  · rintro ⟨q,r,p⟩ h
    dsimp only
    apply WP.spec_mono (loop_step c mul first widen n d delta quantum hq hd (q,r,p) h)
    intro result post
    cases result <;> exact post
  · exact inv

end

#print axioms loop_correct
end Feelite.QuantumModelLoop
