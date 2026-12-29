import DivisionLimbQuotient

namespace Feelite.QuantumPrimitiveContracts

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open feelite_decnum

abbrev CarryMulAdd : Prop :=
  ∀ a b c : U64, ∃ low high,
    feelite_decnum.core.num.U64.carrying_mul_add a b c 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = a.val * b.val + c.val

/-- The addition-mode primitive for arbitrary four-word operands. The
    narrow +1 quantization premise does not quantify this domain. -/
def CombineAddPremise (f : CombineFn) : Prop :=
  ∀ left right, left.val.length = 4 → right.val.length = 4 →
    let total := wordsValue left.val + wordsValue right.val
    ∃ carry low, f left right .Add = .ok (carry, low) ∧
      low.val.length = 4 ∧ wordsValue low.val = total % capacity ∧
      carry = decide (capacity ≤ total)

theorem add_with_status_correct (h : CombineAddPremise radix_carry.combine_equal_width.byOp)
    (a b : Uint256) :
    ∃ out carry, radix_carry.combine a b .Add = .ok (out, carry) ∧
      (!carry) = decide (coefficientValue a + coefficientValue b < capacity) ∧
      (carry = false → coefficientValue out = coefficientValue a + coefficientValue b) := by
  obtain ⟨carry, low, hrun, hlen, hval, hc⟩ :=
    h a.to_slice b.to_slice (uint256_slice_length a) (uint256_slice_length b)
  rw [slice_array_val, slice_array_val, ← coefficient_words, ← coefficient_words] at hval hc
  refine ⟨Array.from_slice a low, carry, ?_, ?_, ?_⟩
  · simp only [radix_carry.combine, Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (radix_carry.combine_equal_width.byOp a.to_slice b.to_slice .Add)
      (fun (carry, low) => .ok (Array.from_slice a low, carry)) = _
    rw [hrun, Std.bind_ok]
  · rw [hc]
    by_cases ht : coefficientValue a + coefficientValue b < capacity
    · simp [ht, Nat.not_le.mpr ht]
    · simp [ht, Nat.le_of_not_gt ht]
  · intro hf
    have ht : coefficientValue a + coefficientValue b < capacity := by
      by_contra hn
      simp [hc, Nat.le_of_not_gt hn] at hf
    rw [coefficient_words, Array.from_slice_val a low hlen, hval, Nat.mod_eq_of_lt ht]

private theorem chunk_value (d : U64) :
    (UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
      (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))).val =
      min d.val 19 := by
  let k := core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS)
  have hk : k.val = min d.val 19 := by
    unfold k
    rw [core.cmp.impls.OrdU64.min_val, decimal_limb.POWER10_CHUNK_DIGITS,
      core.convert.num.FromU64U32.from_val_eq]
    rfl
  change (UScalar.cast .U32 k).val = _
  rw [UScalar.cast_val_eq, hk, Nat.mod_eq_of_lt]
  change min d.val 19 < 4294967296
  omega

theorem small_power10_correct (k : U32) (hk : k.val ≤ 19) :
    ∃ factor, decimal_limb.small_power10 k = .ok factor ∧ factor.val = 10 ^ k.val := by
  obtain ⟨index, hcast, hval⟩ := DivisionProof.checked
    (UScalar.cast_inBounds_spec .Usize k (by scalar_tac))
  change index.val = k.val at hval
  simp only [decimal_limb.small_power10, decimal_limb.WORD_POWERS10, hcast, Std.bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, Array.make_val, hval]
  interval_cases hp : k.val <;> simp

abbrev FirstWordMut : Prop :=
  ∀ (s : Slice U64) (x : U64) (xs : List U64), s.val.length ≤ 4 → s.val = x :: xs →
    ∃ put, feelite_decnum.core.slice.Slice.first_mut s = .ok (some x, put) ∧
      ∀ y : U64, (put (some y)).val = y :: xs

private theorem scaleStep (mul : CarryMulAdd)
    (first : FirstWordMut)
    (s : Slice U64) (u : Usize) (d : U64) (room : u.val ≤ s.val.length)
    (usedPositive : 0 < u.val) (size : s.val.length ≤ 5)
    (pos : 0 < d.val) (zeroTail : wordsValue (s.val.drop u.val) = 0)
    (stepFits : wordsValue s.val * 10 ^ min d.val 19 < radix ^ s.val.length) :
    ∃ (t : Slice U64) (v : Usize) (r : U64),
      decimal_limb.scale_words_loop.body s u d = .ok (ControlFlow.cont (t, v, r)) ∧
      t.val.length = s.val.length ∧ v.val ≤ t.val.length ∧ r.val = d.val - min d.val 19 ∧
      wordsValue (t.val.drop v.val) = 0 ∧ wordsValue t.val = wordsValue s.val * 10 ^ min d.val 19 := by
  have hd : d ≠ 0#u64 := fun e => by rw [e] at pos; exact Nat.lt_irrefl 0 pos
  let k := UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))
  have hk : k.val = min d.val 19 := chunk_value d
  have bound : u ≤ s.length := room
  obtain ⟨⟨⟨pre, tail⟩, back⟩, splitRun, preLen, tailLen, preVal, tailVal, backVal⟩ :=
    checked (core.slice.Slice.split_at_mut.spec s u bound)
  change pre.val.length = u.val at preLen
  change tail.val.length = s.val.length - u.val at tailLen
  change pre.val = s.val.take u.val at preVal
  change tail.val = s.val.drop u.val at tailVal
  have tailZero : wordsValue tail.val = 0 := by simpa only [tailVal] using zeroTail
  have preWhole : wordsValue pre.val = wordsValue s.val := by
    have h := congrArg wordsValue (List.take_append_drop u.val s.val)
    rw [← preVal, ← tailVal, words_append, tailZero, Nat.mul_zero, Nat.add_zero] at h
    exact h
  obtain ⟨factor, factorRun, factorVal⟩ :=
    small_power10_correct k (hk.trans_le (Nat.min_le_right _ _))
  obtain ⟨carry, out, mulRun, outLen, prod⟩ :=
    multiply_add_correct mul pre factor 0#u64
  have len : out.val.length = u.val := outLen.trans preLen
  rw [preLen, preWhole, factorVal, hk, show (0#u64).val = 0 from rfl, Nat.add_zero] at prod
  let kw := core.convert.num.FromU64U32.from k
  have kwVal : kw.val = min d.val 19 := (core.convert.num.FromU64U32.from_val_eq k).trans hk
  obtain ⟨r, rRun, rVal, _⟩ := checked
    (U64.sub_spec (x := d) (y := kw) (kwVal.trans_le (Nat.min_le_left _ _)))
  have rem : r.val = d.val - min d.val 19 := rVal.trans (congrArg (d.val - ·) kwVal)
  dsimp only [k] at factorRun
  dsimp only [kw, k] at rRun
  simp only [decimal_limb.scale_words_loop.body, bne_iff_ne, ite_eq_left hd, Std.lift,
    Std.bind_ok, splitRun, factorRun]
  dsimp! only
  rw [mulRun, Std.bind_ok]
  dsimp! only
  by_cases hc : carry = 0#u64
  · obtain ⟨joined, length⟩ := backVal out tail len tailLen
    refine ⟨back (out, tail), u, r, by simp only [ite_eq_right (not_not_intro hc), rRun, Std.bind_ok],
      length, by change u.val ≤ (back (out, tail)).length; rw [length]; exact room, rem, ?_, ?_⟩
    · rw [joined, ← len, List.drop_append_length, tailZero]
    · rw [joined, words_append, tailZero, Nat.mul_zero, Nat.add_zero]
      simpa only [hc, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] using prod
  · have hcarry : 0 < carry.val :=
      Nat.pos_of_ne_zero (fun e => hc ((UScalar.eq_equiv ..).mpr e))
    have gap : u.val < s.val.length := by
      by_contra h
      rw [show u.val = s.val.length by omega] at prod
      have boundCarry : radix ^ s.val.length ≤ carry.val * radix ^ s.val.length := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (radix ^ s.val.length) hcarry
      omega
    have hpos : 0 < tail.val.length := by omega
    cases ht : tail.val with
    | nil => simp [ht] at hpos
    | cons old rest =>
      obtain ⟨put, firstRun, putVal⟩ := first tail old rest (by omega) ht
      have hb : u.val + 1 ≤ Usize.max := (Nat.succ_le_of_lt gap).trans s.property
      obtain ⟨v, vRun, vVal⟩ := checked (Usize.add_spec (x := u) (y := 1#usize) hb)
      change v.val = u.val + 1 at vVal
      have newLen : (put (some carry)).val.length = tail.val.length := by
        simp only [putVal, ht, List.length_cons]
      obtain ⟨joined, length⟩ := backVal out (put (some carry)) len (newLen.trans tailLen)
      have restZero : wordsValue rest = 0 := by
        have hz := tailZero
        rw [ht, words_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hz
        exact hz.2.resolve_left (by decide +kernel)
      refine ⟨back (out, put (some carry)), v, r, ?_, length, by change v.val ≤ (back (out, put (some carry))).length; rw [length, vVal]; exact Nat.succ_le_of_lt gap, rem, ?_, ?_⟩
      · rw [ite_eq_left hc, firstRun, Std.bind_ok]
        dsimp! only
        simp only [vRun, rRun, Std.bind_ok]
      · rw [joined, putVal, vVal, ← len, List.drop_append, List.drop_of_length_le (by omega),
          List.nil_append, show out.val.length + 1 - out.val.length = 1 by omega]
        exact restZero
      · rw [joined, putVal, words_append, words_cons, restZero, Nat.mul_zero, Nat.add_zero, len,
          Nat.mul_comm (radix ^ u.val)]
        exact prod

theorem scale_chunk (mul : CarryMulAdd)
    (first : FirstWordMut)
    (s : Slice U64) (u : Usize) (k : U64) (room : u.val ≤ s.val.length)
    (usedPositive : 0 < u.val) (size : s.val.length ≤ 5)
    (pos : 0 < k.val) (bound : k.val ≤ 19)
    (zeroTail : wordsValue (s.val.drop u.val) = 0)
    (fits : wordsValue s.val * 10^k.val < radix^s.val.length) :
    ∃ counts scaled, decimal_limb.scale_words s u k = .ok (counts, scaled) ∧
      scaled.val.length = s.val.length ∧ wordsValue scaled.val = wordsValue s.val * 10^k.val := by
  obtain ⟨t, v, r, run, len, _, rest, _, value⟩ :=
    scaleStep mul first s u k room usedPositive size pos zeroTail (by simpa only [Nat.min_eq_left bound] using fits)
  have z : r = 0#u64 := by apply UScalar.eq_of_val_eq; simp [rest, Nat.min_eq_left bound]
  subst r
  refine ⟨(v, 0#u64), t, ?_, len, by simpa only [Nat.min_eq_left bound] using value⟩
  unfold decimal_limb.scale_words
  have loopRun : decimal_limb.scale_words_loop s u k = .ok (v, 0#u64, t) := by
    unfold decimal_limb.scale_words_loop
    rw [loop.eq_1]
    simp only [run, Std.bind_ok]
    rw [loop.eq_1]
    simp only [decimal_limb.scale_words_loop.body, bne_self_eq_false, Bool.false_eq_true,
      ite_false, Std.bind_ok]
  rw [loopRun, Std.bind_ok]
  rfl

#print axioms add_with_status_correct

end Feelite.QuantumPrimitiveContracts
