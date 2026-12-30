import TranscendentalIntervalKernelSpec
import SumDecimalAlignmentStep
import AggregateDecimalDownshiftDiscard
import AggregateDecimalDownshiftMid
import DivisionIncrement

namespace Feelite.TranscendentalIntervalScale

open Aeneas Aeneas.Std ControlFlow
open DivisionCorePremises (wordsValue radix wordsValue_lt)
open DivisionProof (checked)
open TranscendentalIntervalKernelSpec (V W7 cap ScaleUpStatement ScaleDownStatement)
open feelite_decnum
open feelite_decnum.fixed_exp_log (GRID_DIGITS N scaled_input outward)
open private chunk_value small_power10_correct from SumDecimalAlignmentStep

private theorem scale_full_step (c : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (s : Slice U64) (u : Usize) (d : U64) (width : u.val = s.val.length)
    (nonzero : d ≠ 0#u64)
    (fits : wordsValue s.val * 10 ^ min d.val 19 < radix ^ u.val) :
    ∃ (t : Slice U64) (r : U64),
      decimal_limb.scale_words_loop.body s u d = .ok (cont (t, u, r)) ∧
      t.val.length = u.val ∧ r.val = d.val - min d.val 19 ∧
      wordsValue t.val = wordsValue s.val * 10 ^ min d.val 19 := by
  let chunk := UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))
  have hchunk : chunk.val = min d.val 19 := chunk_value d
  have hsplitBound : u ≤ s.length := width.le
  obtain ⟨⟨⟨pre, tail⟩, back⟩, hsplit, hpre, htail, htake, hdrop, hback⟩ :=
    checked (core.slice.Slice.split_at_mut.spec s u hsplitBound)
  change pre.val.length = u.val at hpre
  change tail.val.length = s.val.length - u.val at htail
  change pre.val = s.val.take u.val at htake
  change tail.val = s.val.drop u.val at hdrop
  rw [width, List.take_length] at htake
  rw [width, List.drop_length] at hdrop
  obtain ⟨factor, hfactor, hfactorVal⟩ :=
    small_power10_correct chunk (hchunk.trans_le (Nat.min_le_right _ _))
  obtain ⟨carry, out, hmul, hout, hprod⟩ :=
    DivisionProof.multiply_add_correct c.mul pre factor 0#u64
  rw [hpre, htake, hfactorVal, hchunk, show (0#u64).val = 0 from rfl, Nat.add_zero] at hprod
  have hcarry : carry = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change carry.val = 0
    by_contra hn
    have hle := Nat.mul_le_mul_right (radix ^ u.val) (Nat.pos_of_ne_zero hn)
    rw [Nat.one_mul] at hle
    omega
  rw [hcarry, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hprod
  obtain ⟨hjoined, hlen⟩ := hback out tail (hout.trans hpre) htail
  change (back (out, tail)).val.length = s.val.length at hlen
  rw [hdrop, List.append_nil] at hjoined
  let chunkWide := core.convert.num.FromU64U32.from chunk
  have hchunkWide : chunkWide.val = min d.val 19 :=
    (core.convert.num.FromU64U32.from_val_eq chunk).trans hchunk
  obtain ⟨r, hsub, hr, _⟩ := checked
    (U64.sub_spec (x := d) (y := chunkWide) (hchunkWide.trans_le (Nat.min_le_left _ _)))
  refine ⟨back (out, tail), r, ?_, hlen.trans width.symm,
    hr.trans (congrArg (d.val - ·) hchunkWide), ?_⟩
  · dsimp only [chunk] at hfactor
    dsimp only [chunkWide, chunk] at hsub
    simp only [decimal_limb.scale_words_loop.body, bne_iff_ne, ite_eq_left nonzero,
      Std.lift, Std.bind_ok, hsplit, hfactor]
    dsimp! only
    rw [hmul, Std.bind_ok]
    dsimp! only
    simp only [ite_eq_right (not_not_intro hcarry), hsub, Std.bind_ok]
  · rw [hjoined, hprod]

theorem scaleWordsFull (c : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (words : Slice U64) (used : Usize) (places : U64) (width : used.val = words.val.length)
    (fits : wordsValue words.val * 10 ^ places.val < radix ^ used.val) :
    ∃ out, decimal_limb.scale_words words used places = .ok ((used, 0#u64), out) ∧
      out.val.length = used.val ∧ wordsValue out.val = wordsValue words.val * 10 ^ places.val := by
  let total := wordsValue words.val * 10 ^ places.val
  let inv (st : Slice U64 × Usize × U64) : Prop :=
    st.2.1 = used ∧ st.1.val.length = used.val ∧ wordsValue st.1.val * 10 ^ st.2.2.val = total
  let post (out : Usize × U64 × Slice U64) : Prop :=
    out.1 = used ∧ out.2.1 = 0#u64 ∧ out.2.2.val.length = used.val ∧
      wordsValue out.2.2.val = total
  have hloop : decimal_limb.scale_words_loop words used places ⦃ post ⦄ := by
    unfold decimal_limb.scale_words_loop
    apply loop.spec_decr_nat (fun st : Slice U64 × Usize × U64 => st.2.2.val) inv post
    · rintro ⟨s, u, d⟩ ⟨hu, len, value⟩
      dsimp only [Prod.fst, Prod.snd] at hu len value ⊢
      subst u
      by_cases zero : d = 0#u64
      · subst d
        simp only [decimal_limb.scale_words_loop.body, bne_self_eq_false, Bool.false_eq_true,
          ite_false, WP.spec_ok]
        exact ⟨rfl, rfl, len, by
          simpa only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one] using value⟩
      have pos : 0 < d.val := Nat.pos_of_ne_zero
        (fun hv => zero (UScalar.eq_of_val_eq hv))
      have stepFits : wordsValue s.val * 10 ^ min d.val 19 < radix ^ used.val := by
        calc
          _ ≤ wordsValue s.val * 10 ^ d.val :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
          _ = total := value
          _ < _ := fits
      obtain ⟨t, r, run, len', left, product⟩ :=
        scale_full_step c s used d len.symm zero stepFits
      rw [run, WP.spec_ok]
      refine ⟨⟨rfl, len', ?_⟩, ?_⟩
      · change wordsValue t.val * 10 ^ r.val = total
        rw [product, Nat.mul_assoc, ← Nat.pow_add, show min d.val 19 + r.val = d.val by omega]
        exact value
      · change r.val < d.val
        omega
    · exact ⟨rfl, width.symm, rfl⟩
  obtain ⟨⟨v, carry, out⟩, run, same, zero, len, value⟩ := checked hloop
  change v = used at same
  change carry = 0#u64 at zero
  refine ⟨out, ?_, len, value⟩
  rw [decimal_limb.scale_words, run, Std.bind_ok, same, zero]
  rfl

private theorem shift_correct (e : I128) (low : -(2 ^ 63 : Int) ≤ e.val)
    (high : e.val < 2 ^ 63) :
    ∃ s : I128, (GRID_DIGITS + e : Result I128) = .ok s ∧ s.val = 100 + e.val := by
  have grid : GRID_DIGITS.val = 100 := by rw [GRID_DIGITS]; rfl
  have bounds : I128.min ≤ GRID_DIGITS.val + e.val ∧ GRID_DIGITS.val + e.val ≤ I128.max := by
    rw [grid, I128.min_eq, I128.max_eq]
    omega
  obtain ⟨s, h, v⟩ := checked (I128.add_spec (x := GRID_DIGITS) (y := e) bounds.1 bounds.2)
  rw [grid] at v
  exact ⟨s, h, v⟩

theorem scaleUp : ScaleUpStatement := by
  intro c w e lower upper fits
  obtain ⟨s, add, sv⟩ := shift_correct e (by omega) upper
  have nonnegative : s >= 0#i128 := by change 0 ≤ s.val; omega
  have range : 0 ≤ s.val ∧ s.val ≤ UScalar.max .U64 := by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    omega
  obtain ⟨p, cast, pv⟩ := checked (IScalar.hcast_inBounds_spec .U64 s range)
  have castEq : IScalar.hcast .U64 s = p := Result.ok_injective cast
  have places : p.val = (100 + e.val).toNat := by
    change (p.val : Int) = s.val at pv
    omega
  have width : w.to_slice.val.length = 7 := by rw [Array.val_to_slice]; exact w.property
  obtain ⟨out, scale, len, value⟩ := scaleWordsFull c w.to_slice N p (by rw [N, width]; rfl)
    (by rw [N, places, Array.val_to_slice]; exact fits)
  rw [N] at len
  let point := Array.from_slice w out
  refine ⟨⟨point, point⟩, ?_, ?_, rfl⟩
  · simp only [scaled_input, add, Std.bind_ok, ite_eq_left nonnegative, Array.to_slice_mut,
      castEq, Std.lift]
    change Std.bind (decimal_limb.scale_words w.to_slice N p) _ = _
    rw [scale, Std.bind_ok]
    rfl
  · unfold V point
    rw [Array.from_slice_val w out len, value, Array.val_to_slice, places]

private theorem outward_correct (q : W7) (n k : Nat)
    (fit : V q + 1 < cap) (value : V q = n / 10 ^ k) :
    ∃ i, outward q q (decide (n % 10 ^ k ≠ 0)) = .ok i ∧
      V i.lo = n / 10 ^ k ∧ V i.hi = TranscendentalIntervalKernelMath.up n (10 ^ k) := by
  by_cases exactQuotient : n % 10 ^ k = 0
  · refine ⟨⟨q, q⟩, ?_, value, ?_⟩
    · simp [outward, exactQuotient]
    · simpa [TranscendentalIntervalKernelMath.up, exactQuotient] using value
  · obtain ⟨carry, out, run, len, increment⟩ := DivisionProof.increment_slice_correct q.to_slice
    have width : q.to_slice.val.length = 7 := by rw [Array.val_to_slice]; exact q.property
    rw [width, Array.val_to_slice] at increment
    change wordsValue out.val + (if carry then cap else 0) = V q + 1 at increment
    have noCarry : carry = false := by
      cases carry with
      | false => rfl
      | true =>
        change wordsValue out.val + cap = V q + 1 at increment
        omega
    rw [noCarry] at run increment
    refine ⟨⟨q, Array.from_slice q out⟩, ?_, value, ?_⟩
    · simp only [decide_eq_true exactQuotient, outward, ↓reduceIte, Array.to_slice_mut,
        Std.lift, Std.bind_ok]
      change Std.bind (radix_carry.add_one q.to_slice) _ = _
      rw [run, Std.bind_ok]
      rfl
    · change wordsValue (Array.from_slice q out).val = TranscendentalIntervalKernelMath.up n (10 ^ k)
      rw [Array.from_slice_val q out (len.trans width)]
      simpa [value, TranscendentalIntervalKernelMath.up, exactQuotient] using increment

theorem scaleDown : ScaleDownStatement := by
  intro c w e upper lower
  let k := (-(100 + e.val)).toNat
  change ∃ i, scaled_input w e = .ok i ∧ V i.lo = V w / 10 ^ k ∧
    V i.hi = TranscendentalIntervalKernelMath.up (V w) (10 ^ k)
  obtain ⟨s, add, sv⟩ := shift_correct e lower (by omega)
  have negative : ¬ (s >= 0#i128) := by change ¬ (0 ≤ s.val); omega
  have safe : s.val ≠ IScalar.min .I128 := by
    rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    omega
  obtain ⟨opp, neg, ov⟩ := checked (IScalar.neg_step s safe)
  change opp.val = -s.val at ov
  have range : 0 ≤ opp.val ∧ opp.val ≤ UScalar.max .U128 := by
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  obtain ⟨p, cast, pv⟩ := checked (IScalar.hcast_inBounds_spec .U128 opp range)
  change (p.val : Int) = opp.val at pv
  have places : p.val = k := by dsimp only [k]; omega
  have pos : 1 ≤ p.val := by omega
  obtain ⟨d, q, run, len, _, rem, division, remBound, leading⟩ :=
    AggregateDecimalDownshift.discard c w.to_slice p pos
  have width : w.to_slice.val.length = 7 := by rw [Array.val_to_slice]; exact w.property
  rw [places] at division remBound
  rw [Array.val_to_slice] at division
  change V w = wordsValue q.val * 10 ^ k + rem at division
  have remainder : V w % 10 ^ k = rem := by
    rw [division, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt remBound]
  have sticky : d.nonzero = .ok (decide (V w % 10 ^ k ≠ 0)) := by
    rw [remainder]
    exact AggregateDecimalDownshift.nonzeroFromLeading leading
  let point := Array.from_slice w q
  have pointVal : V point = wordsValue q.val := by
    change wordsValue (Array.from_slice w q).val = wordsValue q.val
    rw [Array.from_slice_val w q (len.trans width)]
  have quotient : V point = V w / 10 ^ k := by
    rw [pointVal, division, Nat.mul_comm (wordsValue q.val),
      Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt remBound, Nat.add_zero]
  have fits : V point + 1 < cap := by
    have inputFits : V w < cap := by
      simpa only [V, cap, w.property, show (7#usize).val = 7 from rfl] using wordsValue_lt w.val
    have divisor : 2 ≤ 10 ^ k := by
      exact le_trans (by decide : 2 ≤ 10 ^ 1)
        (Nat.pow_le_pow_right (by decide) (show 1 ≤ k by omega))
    have twice := Nat.mul_le_mul_left (wordsValue q.val) divisor
    have capMin : 2 ≤ cap := by decide +kernel
    rw [pointVal]
    omega
  obtain ⟨i, built, lo, hi⟩ := outward_correct point (V w) k fits quotient
  refine ⟨i, ?_, lo, hi⟩
  simp only [scaled_input, add, Std.bind_ok, ite_eq_right negative, Array.to_slice_mut, Std.lift]
  change Std.bind (IScalar.neg s) _ = _
  rw [neg, Std.bind_ok]
  have castEq : IScalar.hcast .U128 opp = p := Result.ok_injective cast
  simp only [castEq]
  change Std.bind (decimal_discard.discard w.to_slice p) _ = _
  rw [run, Std.bind_ok]
  change Std.bind d.nonzero _ = _
  rw [sticky, Std.bind_ok]
  exact built

#print axioms scaleWordsFull
#print axioms scaleUp
#print axioms scaleDown

end Feelite.TranscendentalIntervalScale
