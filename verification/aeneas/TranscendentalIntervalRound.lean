import TranscendentalIntervalKernelSpec
import AggregateDecimalDownshiftDiscard
import AggregateDecimalDownshiftMid
import AggregateDecimalDownshiftChoice
import DivisionIncrement
import SignedSumAccumulatorOrder
import SignedSumAccumulatorLex
import SumDecimalAlignmentLoop

namespace Feelite.TranscendentalIntervalRound

open Aeneas Aeneas.Std
open TranscendentalIntervalKernelSpec
open DivisionCorePremises (wordsValue wordsValue_lt radix)
open DivisionProof (checked slice_array_val words_cons words_append words_replicate_zero)
open feelite_decnum feelite_decnum.fixed_exp_log

open private below_top_correct midpoint_from_digits from AggregateDecimalDownshiftMid
open private increment from AggregateDecimalDownshiftChoice
open private compare_equal_width_correct from SignedSumAccumulatorOrder
open private chunk_value small_power10_correct from SumDecimalAlignmentStep

private theorem width (a : W7) : a.val.length = 7 := a.property

private theorem fits (a : W7) : V a < cap := by
  simpa only [V, cap, width] using wordsValue_lt a.val

private def singleWord (a : U64) : W7 :=
  Array.make 7#usize [a, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]

private theorem singleWord_value (a : U64) : V (singleWord a) = a.val := by
  simp only [singleWord, V, Array.make_val, words_cons, DivisionProof.words_nil,
    show (0#u64).val = 0 from rfl, Nat.mul_zero, Nat.add_zero]

private theorem singleWord_update (a : U64) :
    Array.update (Array.repeat 7#usize 0#u64) 0#usize a = .ok (singleWord a) := by
  obtain ⟨_, run, _⟩ := checked
    (Array.update_spec (Array.repeat 7#usize 0#u64) 0#usize a (by decide))
  rw [run]
  congr 1

private theorem compareWidth : CompareStatement := by
  intro comparison a b
  simpa only [V, slice_array_val] using compare_equal_width_correct comparison SignedSumAccumulator.lexical a.to_slice b.to_slice
    (by simp only [slice_array_val, width])

private theorem incrementArray (a : W7) (bound : V a + 1 < cap) :
    ∃ out, radix_carry.add_one a.to_slice = .ok (false, out) ∧
      V (Array.from_slice a out) = V a + 1 := by
  obtain ⟨carry, out, run, len, value⟩ := DivisionProof.increment_slice_correct a.to_slice
  rw [slice_array_val] at len value
  change wordsValue out.val + (if carry then radix ^ a.val.length else 0) = V a + 1 at value
  rw [width] at value
  change wordsValue out.val + (if carry then cap else 0) = V a + 1 at value
  cases carry
  · refine ⟨out, run, ?_⟩
    rw [V, Array.from_slice_val _ _ (len.trans (width _))]
    simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using value
  · simp only [ite_true] at value
    omega

private theorem quotient_room (a : W7) (d : Nat) (hd : 2 ≤ d) :
    V a / 10 ^ d + 2 < cap := by
  have ht : 2 ≤ (10 : Nat) ^ d := by
    calc
      2 ≤ 10 ^ 2 := by decide
      _ ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hm := Nat.div_mul_le_self (V a) (10 ^ d)
  have h2 := Nat.mul_le_mul_left (V a / 10 ^ d) ht
  have ha := fits a
  have hc : 4 ≤ cap := by decide +kernel
  omega

private theorem discardArray (c : AggregateDecimalDownshiftSpec.Contracts) (a : W7) (d : Usize)
    (hd : 2 ≤ d.val) :
    ∃ dropped s, decimal_discard.discard a.to_slice (UScalar.cast .U128 d) =
        .ok (dropped, s) ∧ s.val.length = a.val.length ∧
      V (Array.from_slice a s) = V a / 10 ^ d.val ∧
      AggregateDecimalDownshiftSpec.Leading d.val (V a % 10 ^ d.val) dropped.leading_two.val dropped.sticky := by
  have castVal : (UScalar.cast .U128 d).val = d.val := by
    have hw := UScalar.cast_inBounds_spec .U128 d (by
      have bound := d.hBounds
      rw [UScalarTy.Usize_numBits_eq] at bound
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega)
    simpa only [Std.lift, WP.spec_ok] using hw
  obtain ⟨out, q, run, len, _, u, eqn, hu, leading⟩ :=
    Feelite.AggregateDecimalDownshift.discard c a.to_slice (UScalar.cast .U128 d) (by rw [castVal]; omega)
  rw [castVal, slice_array_val] at eqn
  rw [castVal] at hu leading
  rw [slice_array_val] at len
  change V a = wordsValue q.val * 10 ^ d.val + u at eqn
  refine ⟨out, q, run, len, ?_, ?_⟩
  · rw [V, Array.from_slice_val _ _ (len.trans (width _)), eqn, Nat.mul_comm (wordsValue q.val),
      Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, Nat.add_zero]
  · rw [eqn, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
    exact leading

private theorem retainedOdd (a : W7) :
    quantize.retained_coefficient_is_odd a = .ok (decide (V a % 2 = 1)) := by
  have ha := width a
  cases h : a.val with
  | nil => simp [h] at ha
  | cons low rest =>
    have hval : V a % 2 = low.val % 2 := by
      rw [V, h, words_cons, Nat.add_mod, Nat.mul_mod]
      simp [show radix % 2 = 0 by decide +kernel]
    have htest := DivisionProof.val_and_one low
    simp only [quantize.retained_coefficient_is_odd, Array.index_usize,
      Array.getElem?_Usize_eq, h, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero,
      Std.bind_ok, Std.lift, hval]
    by_cases z : (low &&& 1#u64) = 0#u64
    · have hz : low.val % 2 = 0 := by rw [← htest, z]; rfl
      simp [z, hz]
    · have hz : low.val % 2 = 1 := by
        have hn : (low &&& 1#u64).val ≠ 0 := fun he => z (UScalar.eq_of_val_eq he)
        omega
      simp [z, hz]

private theorem quantizeHalf (top : U64) (s odd : Bool) :
    quantize.quantize_increment .HalfEven false odd top s =
      .ok (decide (5 < top.val ∨ (top.val = 5 ∧ (s = true ∨ odd = true)))) := by
  have hb : (5#u64 < top) ↔ 5 < top.val := Iff.rfl
  have he : top = 5#u64 ↔ top.val = 5 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  by_cases hz : top = 0#u64
  · subst top
    cases s <;> simp [quantize.quantize_increment, round.half_even_increment, Std.bind_ok,
      hb, he, show (0#u64).val = 0 from rfl]
  · rcases lt_trichotomy top.val 5 with hl | hEq | hg
    · have hn : ¬ 5 < top.val := by omega
      cases s <;> cases odd <;>
        simp [quantize.quantize_increment, round.half_even_increment, Std.bind_ok,
          hb, he, hz, hn, hl.ne]
    · cases s <;> cases odd <;>
        simp [quantize.quantize_increment, round.half_even_increment, Std.bind_ok, hb, he, hz, hEq]
    · cases s <;> cases odd <;>
        simp [quantize.quantize_increment, round.half_even_increment, Std.bind_ok, hb, he, hz, hg]

private theorem quantizeFromDiscard (out : decimal_discard.Discard) (k u q : Nat)
    (hk : 1 ≤ k) (hu : u < 10 ^ k)
    (lead : AggregateDecimalDownshiftSpec.Leading k u out.leading_two.val out.sticky) :
    (do
      let last ← out.top
      let sticky ← out.below_top
      quantize.quantize_increment .HalfEven false (decide (q % 2 = 1)) last sticky) =
      .ok (AggregateDecimalDownshiftSpec.up q u (10 ^ k)) := by
  let pair := out.leading_two.val
  let mid := match compare pair 50 with
    | .eq => if out.sticky then Ordering.gt else Ordering.eq
    | m => m
  have midpointEq : mid = compare (2 * u) (10 ^ k) := by
    have spec := AggregateDecimalDownshift.midpoint out k u 1 0 hk hu (by decide) lead
    rw [midpoint_from_digits] at spec
    have hspec := Result.ok_injective spec
    unfold mid pair
    cases h : compare out.leading_two.val 50 <;> simp [h] at hspec ⊢ <;> exact hspec
  obtain ⟨top, run, val⟩ := UScalar.div_spec out.leading_two (y := 10#u64) (by decide)
  change top.val = pair / 10 at val
  simp only [decimal_discard.Discard.top, run, Std.bind_tc_eq, Std.bind_ok, below_top_correct,
    quantizeHalf, val, ← show pair = out.leading_two.val from rfl]
  rw [← increment q u (10 ^ k)]
  change _ = round.half_even_increment (decide (compare (2 * u) (10 ^ k) = .gt))
    (decide (compare (2 * u) (10 ^ k) = .eq)) (decide (q % 2 = 1))
  rw [← midpointEq]
  rcases lt_trichotomy pair 50 with hl | he | hg
  · have h1 : ¬ 5 < pair / 10 := by omega
    have h2 : pair / 10 ≠ 5 := by omega
    simp [mid, Nat.compare_eq_lt.mpr hl, round.half_even_increment, h1, h2]
  · cases hs : out.sticky <;> simp [mid, he, hs, round.half_even_increment]
  · by_cases h : pair / 10 = 5
    · have hmod : pair % 10 ≠ 0 := by omega
      simp [mid, Nat.compare_eq_gt.mpr hg, round.half_even_increment, h, hmod]
    · have hgt : 5 < pair / 10 := by omega
      simp [mid, Nat.compare_eq_gt.mpr hg, round.half_even_increment, hgt]

theorem roundedLower : RoundedLowerStatement := by
  intro c a d hd
  obtain ⟨dropped, out, run, _, quotient, leading⟩ := discardArray c a d hd
  let q := Array.from_slice a out
  let inc := AggregateDecimalDownshiftSpec.up (V q) (V a % 10 ^ d.val) (10 ^ d.val)
  have rounded : halfEven (V a) (10 ^ d.val) = AggregateDecimalDownshiftSpec.rounded (V q) inc := by
    simp only [halfEven, inc, q, quotient]
  have decision : (do
      let last ← dropped.top
      let sticky ← dropped.below_top
      quantize.quantize_increment .HalfEven false (decide (V q % 2 = 1)) last sticky) =
      .ok inc := quantizeFromDiscard dropped d.val (V a % 10 ^ d.val) (V q)
        (by omega) (Nat.mod_lt _ (Nat.pow_pos (by decide))) leading
  have revealLower : rounded_lower a d =
      (do
        let b ← (do
          let last ← dropped.top
          let sticky ← dropped.below_top
          quantize.quantize_increment .HalfEven false (decide (V q % 2 = 1)) last sticky)
        if b then
          let (_, s) ← radix_carry.add_one q.to_slice
          Result.ok (Array.from_slice q s)
        else Result.ok q) := by
    simp only [rounded_lower, Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (decimal_discard.discard a.to_slice (UScalar.cast .U128 d)) _ = _
    rw [run, Std.bind_ok]
    dsimp! only
    simp only [retainedOdd, Std.bind_ok, Std.bind_assoc]
    rfl
  simp only [Std.bind_tc_eq] at revealLower decision
  rw [revealLower, decision, Std.bind_ok, rounded]
  cases h : inc with
  | false => exact ⟨q, rfl, rfl⟩
  | true =>
    obtain ⟨s, incrementRun, pValue⟩ := incrementArray q (by
      rw [show V q = _ from quotient]
      have bound := quotient_room a d.val hd
      omega)
    refine ⟨Array.from_slice q s, ?_, pValue⟩
    simp only [ite_true, incrementRun, Std.bind_ok]
    rfl

private theorem discardedPlaces (decade : I128) (scale : I32)
    (hs0 : 0 ≤ scale.val) (hs38 : scale.val ≤ 38)
    (hd64 : -64 ≤ decade.val) (hd60 : decade.val ≤ 60) :
    ∃ d, discarded_places decade scale = .ok d ∧
      d.val = (100 - decade.val - scale.val).toNat := by
  have grid : GRID_DIGITS.val = 100 := by rw [GRID_DIGITS]; rfl
  obtain ⟨a, aRun, aVal⟩ := checked (I128.sub_spec (x := GRID_DIGITS) (y := decade)
    (by rw [grid, I128.min_eq]; omega) (by rw [grid, I128.max_eq]; omega))
  change a.val = GRID_DIGITS.val - decade.val at aVal
  rw [grid] at aVal
  let s := core.convert.num.FromI128I32.from scale
  have sv : s.val = scale.val := by scalar_tac
  obtain ⟨b, bRun, bVal⟩ := checked (I128.sub_spec (x := a) (y := s)
    (by rw [aVal, sv, I128.min_eq]; omega) (by rw [aVal, sv, I128.max_eq]; omega))
  change b.val = a.val - s.val at bVal
  rw [aVal, sv] at bVal
  have cast := IScalar.hcast_inBounds_spec .Usize b (by
    rw [bVal]
    constructor
    · omega
    · rw [UScalar.max_USize_eq]
      have h : (164 : Nat) ≤ Usize.max := by
        rcases Usize.bounds_eq with h | h
        · rw [h, U32.max_eq]; decide +kernel
        · rw [h, U64.max_eq]; decide +kernel
      omega)
  have castVal : ((IScalar.hcast .Usize b).val : Int) = b.val := by
    simpa only [Std.lift, WP.spec_ok] using cast
  refine ⟨IScalar.hcast .Usize b, ?_, by omega⟩
  unfold discarded_places
  simp only [aRun, Std.bind_ok, Std.lift]
  change Std.bind (a - s : Result I128) _ = _
  rw [bRun, Std.bind_ok]

private theorem scaleStep (c : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (s : Slice U64) (u : Usize) (d : U64) (room : u.val < s.val.length)
    (pos : 0 < d.val) (zeroTail : wordsValue (s.val.drop u.val) = 0) :
    ∃ (t : Slice U64) (v : Usize) (r : U64),
      decimal_limb.scale_words_loop.body s u d = .ok (ControlFlow.cont (t, v, r)) ∧
      t.val.length = s.val.length ∧ v.val ≤ u.val + 1 ∧ r.val = d.val - min d.val 19 ∧
      wordsValue (t.val.drop v.val) = 0 ∧ wordsValue t.val = wordsValue s.val * 10 ^ min d.val 19 := by
  have hd : d ≠ 0#u64 := fun e => by rw [e] at pos; exact Nat.lt_irrefl 0 pos
  let k := UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))
  have hk : k.val = min d.val 19 := chunk_value d
  have bound : u ≤ s.length := room.le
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
    DivisionProof.multiply_add_correct c.mul pre factor 0#u64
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
      length, by omega, rem, ?_, ?_⟩
    · rw [joined, ← len, List.drop_append_length, tailZero]
    · rw [joined, words_append, tailZero, Nat.mul_zero, Nat.add_zero]
      simpa only [hc, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] using prod
  · have hpos : 0 < tail.val.length := by omega
    cases ht : tail.val with
    | nil => simp [ht] at hpos
    | cons old rest =>
      obtain ⟨put, firstRun, putVal⟩ := c.first tail old rest ht
      change core.slice.Slice.first_mut tail = .ok (some old, put) at firstRun
      have hb : u.val + 1 ≤ Usize.max := (Nat.succ_le_of_lt room).trans s.property
      obtain ⟨v, vRun, vVal⟩ := checked (Usize.add_spec (x := u) (y := 1#usize) hb)
      change v.val = u.val + 1 at vVal
      have newLen : (put (some carry)).val.length = tail.val.length := by
        simp only [putVal, ht, List.length_cons]
      obtain ⟨joined, length⟩ := backVal out (put (some carry)) len (newLen.trans tailLen)
      have restZero : wordsValue rest = 0 := by
        have hz := tailZero
        rw [ht, words_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hz
        exact hz.2.resolve_left (by decide +kernel)
      refine ⟨back (out, put (some carry)), v, r, ?_, length, vVal.le, rem, ?_, ?_⟩
      · rw [ite_eq_left hc, firstRun, Std.bind_ok]
        dsimp! only
        simp only [vRun, rRun, Std.bind_ok]
      · rw [joined, putVal, vVal, ← len, List.drop_append, List.drop_of_length_le (by omega),
          List.nil_append, show out.val.length + 1 - out.val.length = 1 by omega]
        exact restZero
      · rw [joined, putVal, words_append, words_cons, restZero, Nat.mul_zero, Nat.add_zero, len,
          Nat.mul_comm (radix ^ u.val)]
        exact prod

private theorem limitScale (c : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted) (d : U64)
    (places : d.val ≤ 76) :
    ∃ u q, decimal_limb.scale_words (singleWord 1#u64).to_slice 1#usize d = .ok ((u, 0#u64), q) ∧
      q.val.length = 7 ∧ wordsValue q.val = 10 ^ d.val := by
  let s := (singleWord 1#u64).to_slice
  let inv (st : Slice U64 × Usize × U64) : Prop :=
    st.1.val.length = 7 ∧ st.2.1.val + SumDecimalAlignmentSpec.count st.2.2.val ≤ 7 ∧
    wordsValue (st.1.val.drop st.2.1.val) = 0 ∧
    wordsValue st.1.val * 10 ^ st.2.2.val = 10 ^ d.val
  let post (r : Usize × U64 × Slice U64) : Prop :=
    r.2.1 = 0#u64 ∧ r.2.2.val.length = 7 ∧ wordsValue r.2.2.val = 10 ^ d.val
  have loopRun : decimal_limb.scale_words_loop s 1#usize d ⦃ post ⦄ := by
    unfold decimal_limb.scale_words_loop
    apply loop.spec_decr_nat (fun st : Slice U64 × Usize × U64 => st.2.2.val) inv post
    · rintro ⟨w, u, p⟩ ⟨len, budget, zeroTail, value⟩
      dsimp only [Prod.fst, Prod.snd] at len budget zeroTail value ⊢
      by_cases hz : p = 0#u64
      · subst p
        simp only [decimal_limb.scale_words_loop.body, bne_self_eq_false, Bool.false_eq_true,
          ite_false, WP.spec_ok]
        exact ⟨rfl, len, by simpa only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one] using value⟩
      · have pos : 0 < p.val := Nat.pos_of_ne_zero (fun h => hz (UScalar.eq_of_val_eq h))
        have room : u.val < w.val.length := by unfold SumDecimalAlignmentSpec.count at budget; omega
        obtain ⟨t, v, r, run, tLen, vLen, rem, tZero, tValue⟩ :=
          scaleStep c w u p room pos zeroTail
        rw [run, WP.spec_ok]
        refine ⟨⟨tLen.trans len, ?_, tZero, ?_⟩, ?_⟩
        · change v.val + SumDecimalAlignmentSpec.count r.val ≤ 7
          unfold SumDecimalAlignmentSpec.count at budget ⊢
          omega
        · change wordsValue t.val * 10 ^ r.val = 10 ^ d.val
          rw [tValue, Nat.mul_assoc, ← Nat.pow_add, show min p.val 19 + r.val = p.val by omega]
          exact value
        · change r.val < p.val
          omega
    · change _ ∧ (1 + SumDecimalAlignmentSpec.count d.val ≤ 7) ∧ _ ∧ _
      refine ⟨rfl, by unfold SumDecimalAlignmentSpec.count; omega, rfl, ?_⟩
      change V (singleWord 1#u64) * 10 ^ d.val = 10 ^ d.val
      rw [singleWord_value, show (1#u64).val = 1 from rfl, Nat.one_mul]
  obtain ⟨⟨u, carry, q⟩, run, zero, len, value⟩ := checked loopRun
  refine ⟨u, q, ?_, len, value⟩
  change carry = 0#u64 at zero
  subst carry
  change Std.bind (decimal_limb.scale_words_loop s 1#usize d) _ = _
  rw [run, Std.bind_ok]
  rfl

private theorem expLimit (c : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted) (scale : I32)
    (hs0 : 0 ≤ scale.val) (hs38 : scale.val ≤ 38) :
    ∃ p u q, (38#i32 + scale : Result I32) = .ok p ∧
      decimal_limb.scale_words (singleWord 1#u64).to_slice 1#usize (IScalar.hcast .U64 p) =
        .ok ((u, 0#u64), q) ∧
      V (Array.from_slice (singleWord 1#u64) q) = 10 ^ (38 + scale.val).toNat := by
  obtain ⟨p, pRun, pVal⟩ := checked (I32.add_spec (x := 38#i32) (y := scale)
    (by rw [I32.min_eq]; change _ ≤ 38 + scale.val; omega)
    (by rw [I32.max_eq]; change 38 + scale.val ≤ _; omega))
  change p.val = 38 + scale.val at pVal
  have cast := IScalar.hcast_inBounds_spec .U64 p (by rw [pVal]; constructor <;> scalar_tac)
  have castVal : ((IScalar.hcast .U64 p).val : Int) = p.val := by
    simpa only [Std.lift, WP.spec_ok] using cast
  obtain ⟨u, q, run, len, value⟩ := limitScale c (IScalar.hcast .U64 p) (by omega)
  refine ⟨p, u, q, pRun, run, ?_⟩
  rw [V, Array.from_slice_val _ _ len, value,
      show (IScalar.hcast .U64 p).val = (38 + scale.val).toNat by omega]

theorem roundExp : RoundExpStatement := by
  intro discard scaling comparison lower decade scale positive hs0 hs38 hd64 hd60
  dsimp only
  obtain ⟨d, dRun, dVal⟩ := discardedPlaces decade scale hs0 hs38 hd64 hd60
  have hd : 2 ≤ d.val := by rw [dVal]; omega
  obtain ⟨tick, lowerRun, tickVal⟩ := roundedLower discard lower d hd
  rw [dVal] at tickVal
  refine ⟨tick, tickVal, ?_⟩
  simp only [round_exp, dRun, lowerRun, Std.bind_ok]
  cases positive
  · simp
  · obtain ⟨sum, u, out, sumRun, scaleRun, limitVal⟩ := expLimit scaling scale hs0 hs38
    have comp := compareWidth comparison tick (Array.from_slice (singleWord 1#u64) out)
    rw [limitVal] at comp
    simp only [true_and, ite_true, Array.to_slice_mut, Std.lift, singleWord_update, sumRun, Std.bind_ok]
    change Std.bind (decimal_limb.scale_words (singleWord 1#u64).to_slice 1#usize
      (IScalar.hcast .U64 sum)) _ = _
    rw [scaleRun, Std.bind_ok]
    dsimp! only
    rw [comp, Std.bind_ok]
    rcases lt_trichotomy (V tick) (10 ^ (38 + scale.val).toNat) with h | h | h
    · simp [Nat.compare_eq_lt.mpr h, Nat.not_le_of_gt h]
    · simp [h]
    · simp [Nat.compare_eq_gt.mpr h, h.le]

#print axioms roundedLower
#print axioms roundExp

end Feelite.TranscendentalIntervalRound
