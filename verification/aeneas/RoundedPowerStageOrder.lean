import NumberMagnitude
import RoundedPowerStagePadding
import RoundedPowerExtractedSpec
import SignedSumAccumulatorLex
import ScalarRewrites
import RoundedPowerStageScale

namespace Feelite.RoundedPowerStageOrder
open Aeneas Aeneas.Std Result ControlFlow
open PowerStage.feelite_decnum
open DivisionProof (checked)
open private small_power10_correct writeFirst from RoundedPowerStageScale
open RoundedPowerExtracted (fixedValue limbs)
open RoundedPowerArithmetic (endpointValue)

private abbrev V := limbs
private abbrev cap : Nat := 2^256

private theorem zero_array_value :
    V (Array.repeat 4#usize (0#u64)).val = 0 := by rfl

theorem four_as_list (xs : List U64) (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

theorem V_bound (xs : List U64) (h : xs.length = 4) : V xs < cap := by
  obtain ⟨a,b,c,d,rfl⟩ := four_as_list xs h
  have ha := U64.le_max a
  have hb := U64.le_max b
  have hc := U64.le_max c
  have hd := U64.le_max d
  change a.val + 18446744073709551616 * (b.val + 18446744073709551616 *
    (c.val + 18446744073709551616 * d.val)) < 2^256
  omega

theorem V_four_zero (a b c d : U64) :
    V [a,b,c,d] = 0 ↔ a = 0#u64 ∧ b = 0#u64 ∧ c = 0#u64 ∧ d = 0#u64 := by
  change a.val + 18446744073709551616 * (b.val + 18446744073709551616 *
    (c.val + 18446744073709551616 * d.val)) = 0 ↔ _
  constructor
  · intro h
    exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

private theorem u64_or_zero_iff (a b : U64) :
    (a ||| b) = 0#u64 ↔ a = 0#u64 ∧ b = 0#u64 := by
  simp only [UScalar.eq_equiv_bv_eq]
  exact BitVec.or_eq_zero_iff

theorem is_zero_exact (x : Uint256) :
    Uint256.is_zero x = .ok (decide (V x.val = 0)) := by
  obtain ⟨a,b,c,d,hw⟩ := four_as_list x.val (x : Array U64 4#usize).property
  unfold Uint256.is_zero
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hw]
  simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply congrArg Result.ok
  simp only [V_four_zero, u64_or_zero_iff, and_assoc]

/-- The general-width-four scaling contract; the public power-of-ten special case does not imply it. -/
def ScaleWordsFull : Prop :=
  ∀ (s : Slice U64) (n : U64), s.val.length = 4 →
    ∃ used carry out, decimal_limb.scale_words s 4#usize n = .ok ((used, carry), out) ∧
      out.val.length = 4 ∧
      (carry = 0#u64 → V out.val = V s.val * 10^n.val) ∧
      (carry ≠ 0#u64 → cap ≤ V s.val * 10^n.val)

def IteratorLexFor (cmp : Slice U64 → Slice U64 → Result Ordering) : Prop :=
  ∀ (a b : Slice U64), a.val.length = 4 → b.val.length = 4 →
    cmp a b = .ok (List.compareLex (fun x y => compare x.val y.val) a.val.reverse b.val.reverse)

/-- Comparison of reversed iterators over four limbs, in the PowerStage extraction. -/
def IteratorLex : Prop := IteratorLexFor fun a b =>
  let inst := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
  core.iter.traits.iterator.Iterator.cmp.default inst
    (core.iter.traits.collect.IntoIterator.Blanket inst)
    (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) ⟨⟨a, 0⟩⟩ ⟨⟨b, 0⟩⟩

theorem iteratorLex
    (iterator : IteratorOrder.IteratorCmpPremise
      @PowerStage.feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (reference : IteratorOrder.ReferenceOrdAt
      @PowerStage.feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64) : IteratorLex :=
  fun a b _ _ =>
    IteratorOrder.reversedLex @PowerStage.feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
      iterator _ (fun _ => rfl) (PowerStage.feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)
      (key := fun x y => compare x.val y.val) (fun x y => (reference x y).trans rfl) a b

private theorem v_eq_wordsValue (w : List U64) : V w = DivisionCorePremises.wordsValue w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change x.val + 2 ^ 64 * V xs = _
    rw [DivisionProof.words_cons, ← ih]
    rfl

private theorem limbs_eq_v (w : List U64) : limbs w = V w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change x.val + 2 ^ 64 * limbs xs = x.val + 2 ^ 64 * V xs
    rw [ih]

theorem standard_contracts_jointly_satisfiable :
    ∃ cmp mul first, IteratorLexFor cmp ∧ ScaleMulFor mul ∧ FirstMutEmptyFor first := by
  obtain ⟨d, h, _⟩ := DivisionCorePremises.premisesJointlySatisfiable
  refine ⟨fun a b => .ok (List.compareLex (fun x y => compare x.val y.val) a.val.reverse b.val.reverse),
    d.carryingMulAdd, fun s => .ok (s.val.head?, writeFirst s), ?_, h.carryingMulAdd, ?_⟩
  · intro a b ha hb
    rfl
  · intro s _
    exact ⟨_, rfl, by split <;> intros <;> rfl⟩

private theorem split_full (s : Slice U64) (used : Usize) (hlen : s.length = used.val) :
    ∃ tail back, core.slice.Slice.split_at_mut s used = .ok ((s, tail), back) ∧
      tail.val = [] ∧ ∀ out : Slice U64, out.length = s.length → back (out, tail) = out := by
  have hle : used ≤ s.length := by scalar_tac
  obtain ⟨⟨⟨pre, tail⟩, back⟩, hrun, hpre, htail, htake, hdrop, hback⟩ :=
    checked (core.slice.Slice.split_at_mut.spec s used hle)
  have heq : pre = s := Slice.ext _ _ (by simpa [← hlen] using htake)
  have ht : tail.val = [] := by simpa [← hlen] using hdrop
  subst pre
  refine ⟨tail, back, hrun, ht, fun out hout => Slice.ext _ _ ?_⟩
  have hp := hback out tail (hout.trans hlen) htail
  simpa [ht] using hp.1

theorem zero_iff_val_zero (word : U64) : word = 0#u64 ↔ word.val = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply UScalar.val_eq_imp
    exact h

private theorem cap_chunk_le_total (v k rest : Nat) :
    v * 10^k ≤ v * 10^k * 10^rest := by
  have h : 1 ≤ (10 : Nat)^rest := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (v * 10^k) h

abbrev ScaleState := Slice U64 × Usize × U64
abbrev ScaleResult := Usize × U64 × Slice U64

def ScaleInv (target : Nat) (s : ScaleState) : Prop :=
  s.1.length = 4 ∧ s.2.1.val = 4 ∧ V s.1.val * 10^s.2.2.val = target

def ScalePost (target : Nat) (out : ScaleResult) : Prop :=
  out.1.val = 4 ∧ out.2.2.length = 4 ∧
    (out.2.1 = 0#u64 → V out.2.2.val = target) ∧
    (out.2.1 ≠ 0#u64 → cap ≤ target)

theorem scale_words_full (hmul : ScaleMul)
    (hfirst : FirstMutEmpty) (s : Slice U64) (hs : s.length = 4)
    (n : U64) :
    decimal_limb.scale_words_loop s 4#usize n ⦃ ScalePost (V s.val * 10^n.val) ⦄ := by
  let target := V s.val * 10^n.val
  unfold decimal_limb.scale_words_loop
  apply loop.spec_decr_nat (fun s : ScaleState => s.2.2.val) (ScaleInv target) (ScalePost target)
  · rintro ⟨words, used, places⟩ ⟨hlen, hused, hinv⟩
    dsimp only at hlen hused hinv
    unfold decimal_limb.scale_words_loop.body
    simp only [bne_iff_ne]
    by_cases hp : places = 0#u64
    · rw [ite_eq_right (not_not_intro hp)]
      apply (WP.spec_ok _).2
      rw [hp] at hinv
      exact ⟨hused, hlen, fun _ => by simpa using hinv, fun h => (h rfl).elim⟩
    · rw [ite_eq_left hp]
      let k64 := core.cmp.impls.OrdU64.min places
        (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS)
      let k := UScalar.cast .U32 k64
      have hk64 : k64.val = min places.val 19 := by
        unfold k64 core.cmp.impls.OrdU64.min
        rw [decimal_limb.POWER10_CHUNK_DIGITS]
        change (if (19#u64) < places then (19#u64) else places).val = _
        by_cases hh : (19#u64) < places
        · rw [ite_eq_left hh, min_eq_right (by scalar_tac)]
          rfl
        · rw [ite_eq_right hh, min_eq_left (by scalar_tac)]
      have hk64le : k64.val ≤ 19 := by rw [hk64]; exact Nat.min_le_right _ _
      have hkEq : k.val = k64.val := by
        unfold k
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        change k64.val < 4294967296
        omega
      have hk_le : k.val ≤ places.val := by
        rw [hkEq, hk64]
        exact Nat.min_le_left _ _
      have hk_pos : 0 < k.val := by
        have hpval : 0 < places.val := by
          have h := mt (zero_iff_val_zero places).2 hp
          omega
        rw [hkEq, hk64]
        omega
      obtain ⟨tail, back, hsplit, hempty, hback⟩ :=
        split_full words used (hlen.trans hused.symm)
      obtain ⟨factor, hf, hfactor⟩ := small_power10_correct k (hkEq.trans_le hk64le)
      obtain ⟨carry, out, hr, hout, hproduct⟩ := RoundedPowerStageScale.multiply_add_correct
        hmul words factor 0#u64
      have hout4 : out.length = 4 := hout.trans hlen
      rw [← v_eq_wordsValue, ← v_eq_wordsValue, hfactor] at hproduct
      have hprod : V out.val + carry.val * cap = V words.val * 10^k.val := by
        simpa [hlen, cap, DivisionCorePremises.radix] using hproduct
      have hback' := hback out hout
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hsplw : core.slice.Slice.split_at_mut words used ⦃ r =>
          r = ((words, tail), back) ⦄ := by rw [hsplit, WP.spec_ok]
      apply WP.spec_bind hsplw
      rintro r rfl
      have hfw : decimal_limb.small_power10 k ⦃ r => r = factor ⦄ := by rw [hf, WP.spec_ok]
      apply WP.spec_bind hfw
      intro fv hfv
      subst fv
      have hmw : radix_carry.multiply_add words factor 0#u64 ⦃ r => r = (carry, out) ⦄ :=
        by rw [hr, WP.spec_ok]
      apply WP.spec_bind hmw
      intro res hres
      subst res
      change (if carry ≠ 0#u64 then _ else _) ⦃ _ ⦄
      by_cases hc : carry = 0#u64
      · rw [ite_eq_right (not_not_intro hc)]
        rw [hback']
        apply WP.spec_bind (U64.sub_spec (x := places)
          (y := core.convert.num.FromU64U32.from k) (by
            change (UScalar.cast .U64 k).val ≤ places.val
            rwa [U32.cast_U64_val_eq]))
        intro p hpval
        apply (WP.spec_ok _).2
        have hv : V out.val = V words.val * 10^k.val := by simpa [hc] using hprod
        have hs' : p.val = places.val - k.val := by
          have hh := hpval.1
          change p.val = places.val - (UScalar.cast .U64 k).val at hh
          rwa [U32.cast_U64_val_eq] at hh
        have hsum : k.val + p.val = places.val := by omega
        refine ⟨⟨hout4, hused, ?_⟩, by change p.val < places.val; omega⟩
        calc
          V out.val * 10^p.val = (V words.val * 10^k.val) * 10^p.val := by rw [hv]
          _ = V words.val * 10^(k.val + p.val) := by rw [Nat.pow_add, Nat.mul_assoc]
          _ = target := by rw [hsum]; exact hinv
      · obtain ⟨put, firstRun, written⟩ := hfirst tail hempty
        simp only [hempty, List.head?_nil] at firstRun written
        rw [ite_eq_left hc, firstRun, Aeneas.Std.bind_ok]
        apply (WP.spec_ok _).2
        change ScalePost target (used, carry, back (out, put none))
        rw [written, hback']
        refine ⟨hused, hout4, fun h => (hc h).elim, fun _ => ?_⟩
        have hcpos : 1 ≤ carry.val := by
          have h := mt (zero_iff_val_zero carry).2 hc
          omega
        have hcarry : cap ≤ carry.val * cap := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right cap hcpos
        have hchunk : cap ≤ V words.val * 10^k.val := by
          rw [← hprod]
          exact Nat.le_trans hcarry (Nat.le_add_left _ _)
        have heq : k.val + (places.val - k.val) = places.val := by omega
        rw [← hinv, ← heq, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.le_trans hchunk (cap_chunk_le_total _ _ _)
  · exact ⟨hs, rfl, rfl⟩

theorem scale_words_full_contract (hmul : ScaleMul) (hfirst : FirstMutEmpty) :
    ScaleWordsFull := by
  intro s n hs
  obtain ⟨⟨used, carry, out⟩, run, _, len, good, bad⟩ :=
    checked (scale_words_full hmul hfirst s hs n)
  refine ⟨used, carry, out, ?_, len, good, bad⟩
  unfold decimal_limb.scale_words
  rw [run, Std.bind_ok]
  rfl

private theorem large_shift_overflows (x shift : Nat) (hx : x ≠ 0) (hn : 77 < shift) :
    cap ≤ x * 10^shift := by
  have h : cap ≤ (10 : Nat)^78 := by decide
  have hp : (10 : Nat)^78 ≤ 10^shift := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 10^shift ≤ x * 10^shift := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10^shift) (show 1 ≤ x by omega)
  exact h.trans (hp.trans hm)

theorem scale_correct (hfull : ScaleWordsFull) (x : Uint256) (n : U64) :
    ∃ (y : Uint256) (fits : Bool),
      decimal_limb.Uint256.scale x n = .ok (y, fits) ∧
      (fits = true ↔ V x.val * 10^n.val < cap) ∧
      (fits = true → V y.val = V x.val * 10^n.val) ∧
      (fits = false → V y.val = 0) := by
  have hlen := (x : Array U64 4#usize).property
  let z : Uint256 := Array.repeat 4#usize 0#u64
  have hzv : V z.val = 0 := zero_array_value
  unfold decimal_limb.Uint256.scale
  rw [is_zero_exact, Aeneas.Std.bind_ok]
  by_cases hzero : V x.val = 0
  · simp only [hzero, decide_true, ite_true, Nat.zero_mul]
    exact ⟨x, true, rfl, by simp [cap], fun _ => hzero, by simp⟩
  simp only [hzero, decide_false, Bool.false_eq_true, ite_false]
  by_cases hn : n = 0#u64
  · subst n
    simp only [ite_true]
    refine ⟨x, true, rfl, ?_, ?_, by simp⟩
    · simp only [true_iff]
      change V x.val * 10^0 < cap
      simpa only [Nat.pow_zero, Nat.mul_one] using V_bound _ hlen
    · intro _
      change V x.val = V x.val * 10^0
      simp
  simp only [hn, ite_false, gt_iff_lt]
  rw [decimal_limb.MAX_POWER10_SHIFT]
  by_cases hbig : (77#u64) < n
  · rw [ite_eq_left hbig]
    have h := large_shift_overflows (V x.val) n.val hzero (by scalar_tac)
    exact ⟨z, false, rfl, by simp [Nat.not_lt.mpr h], by simp, fun _ => hzv⟩
  rw [ite_eq_right hbig]
  let s := Array.to_slice (x : Array U64 4#usize)
  have hsv : s.val = x.val := Array.val_to_slice _
  have hs : s.length = 4 := by
    change s.val.length = 4
    rw [hsv]
    exact hlen
  obtain ⟨used, carry, words, hf, hwords, hgood, hbad⟩ := hfull s n hs
  simp only [Array.to_slice_mut, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  change ∃ (y : Uint256) (fits : Bool),
    Aeneas.Std.bind (decimal_limb.scale_words s 4#usize n) (fun pair =>
      if pair.1.2 = 0#u64 then .ok (Array.from_slice x pair.2, true) else .ok (z, false)) =
      .ok (y, fits) ∧
    (fits = true ↔ V x.val * 10^n.val < cap) ∧
    (fits = true → V y.val = V x.val * 10^n.val) ∧
    (fits = false → V y.val = 0)
  rw [hf, Aeneas.Std.bind_ok]
  rw [hsv] at hgood hbad
  by_cases hc : carry = 0#u64
  · rw [ite_eq_left hc]
    let y := Array.from_slice (x : Array U64 4#usize) words
    have hy : y.val = words.val := Array.from_slice_val _ _ hwords
    refine ⟨y, true, rfl, ?_, ?_, by simp⟩
    · simp only [true_iff]
      rw [← hgood hc]
      exact V_bound _ hwords
    · intro _
      rw [hy]
      exact hgood hc
  · rw [ite_eq_right hc]
    have hh := hbad hc
    exact ⟨z, false, rfl, by simp [Nat.not_lt.mpr hh], by simp, fun _ => hzv⟩

def unsignedAt (q : Int) (x : Uint256) (e : I64) : Nat :=
  V x.val * 10 ^ (e.val - q).toNat

theorem cmp_mag_exact (hCmp : IteratorLex) (x y : Uint256) :
    ∃ out : I8, Uint256.cmp_mag x y = .ok out ∧
      out.val = Int.sign ((V x.val : Int) - V y.val) := by
  unfold Uint256.cmp_mag payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.lift, Std.bind_ok]
  have h := hCmp (Array.to_slice x) (Array.to_slice y)
    (by rw [Array.val_to_slice]; exact x.property) (by rw [Array.val_to_slice]; exact y.property)
  dsimp only at h
  rw [h, Std.bind_ok, Array.val_to_slice, Array.val_to_slice]
  rw [show List.compareLex (fun a b : U64 => compare a.val b.val) x.val.reverse y.val.reverse =
      compare (DivisionCorePremises.wordsValue x.val) (DivisionCorePremises.wordsValue y.val) from
    SignedSumAccumulator.lexical _ _ (x.property.trans y.property.symm), ← v_eq_wordsValue, ← v_eq_wordsValue]
  cases h : compare (V x.val) (V y.val) with
  | lt =>
    have hlt := Nat.compare_eq_lt.mp h
    exact ⟨(-1)#i8, rfl, (Int.sign_eq_neg_one_of_neg (by omega)).symm⟩
  | eq =>
    have heq := Nat.compare_eq_eq.mp h
    exact ⟨0#i8, rfl, by simp [heq]⟩
  | gt =>
    have hgt := Nat.compare_eq_gt.mp h
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩

def signedAt (q : Int) (x : Uint256) (e : I64) (negative : Bool) : Int :=
  if negative then -(unsignedAt q x e : Int) else (unsignedAt q x e : Int)

private theorem fixedValue_eq_unsignedAt (q : Int) (x : Uint256) (e : I64) (hq : q ≤ e.val) :
    fixedValue x e = (unsignedAt q x e : ℚ) * (10 : ℚ) ^ q := by
  have he : e.val = q + ((e.val - q).toNat : Int) := by omega
  unfold fixedValue unsignedAt
  rw [limbs_eq_v]
  calc
    _ = endpointValue (V x.val) (q + ((e.val - q).toNat : Int)) := congrArg _ he
    _ = endpointValue (V x.val * 10 ^ (e.val - q).toNat) q :=
      RoundedPowerArithmetic.endpointValue_shift _ _ _
    _ = _ := rfl

theorem order_contract_from_sign
    (compares : ∀ (x : Uint256) (e : I64) (y : Uint256) (f : I64),
      let q := min e.val f.val
      ∃ out : I8, fixed_compare.fixed_parts_order (x, e, false) (y, f, false) = .ok out ∧
        out.val = Int.sign ((unsignedAt q x e : Int) - unsignedAt q y f)) :
    ∀ (a : Uint256) (ea : I64) (b : Uint256) (eb : I64),
      ∃ i, fixed_compare.fixed_parts_order (a, ea, false) (b, eb, false) = .ok i ∧
        (i = 0#i8 ↔ fixedValue a ea = fixedValue b eb) := by
  intro a ea b eb
  let q := min ea.val eb.val
  obtain ⟨i, run, hv⟩ := compares a ea b eb
  change i.val = Int.sign ((unsignedAt q a ea : Int) - unsignedAt q b eb) at hv
  refine ⟨i, run, ?_⟩
  rw [fixedValue_eq_unsignedAt q a ea (min_le_left ..), fixedValue_eq_unsignedAt q b eb (min_le_right ..)]
  have powne : (10 : ℚ) ^ q ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [mul_left_inj' powne]
  constructor
  · intro h
    have hz : Int.sign ((unsignedAt q a ea : Int) - unsignedAt q b eb) = 0 := by
      rw [← hv, h]
      rfl
    have he := Int.eq_zero_of_sign_eq_zero hz
    exact_mod_cast (show unsignedAt q a ea = unsignedAt q b eb by omega)
  · intro h
    have he : unsignedAt q a ea = unsignedAt q b eb := by exact_mod_cast h
    apply IScalar.val_eq_imp
    simp [hv, he]


open ExactComparisonPremiseModels NumberCompareTarget
open private coefficient_u128_correct power10_u128_correct from IntegerProjectionDiscard

structure OrderContracts : Prop where
  intrinsic : ScaleMul
  first : FirstMutEmpty
  lex : IteratorLex
  absDiff : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff

private theorem ordering_sign_u128 (a b : U128) :
    ∃ out, fixed_compare.ordering_sign (compare a.val b.val) = .ok out ∧
      out.val = Int.sign ((a.val : Int) - b.val) := by
  cases h : compare a.val b.val with
  | lt =>
    have hv := Nat.compare_eq_lt.mp h
    exact ⟨(-1)#i8, rfl, (Int.sign_eq_neg_one_of_neg (by omega)).symm⟩
  | eq =>
    have hv := Nat.compare_eq_eq.mp h
    exact ⟨0#i8, rfl, by simp [hv]⟩
  | gt =>
    have hv := Nat.compare_eq_gt.mp h
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩

private theorem checked_scale_order (a b factor : U128) :
    ∃ out, (match U128.checked_mul a factor with
      | none => Result.ok 1#i8
      | some aligned => fixed_compare.ordering_sign (compare aligned.val b.val)) = .ok out ∧
      out.val = Int.sign ((↑(a.val * factor.val) : Int) - b.val) := by
  have spec := U128.checked_mul_bv_spec a factor
  cases h : U128.checked_mul a factor with
  | none =>
    rw [h] at spec
    have bound := U128.le_max b
    rw [U128.max_eq] at spec
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩
  | some aligned =>
    rw [h] at spec
    simpa only [← spec.2.1] using ordering_sign_u128 aligned b

private theorem narrowScale (h : IntrinsicPremise PowerStage.feelite_decnum.core.num.U64.carrying_mul_add)
    (high : U128) (gap : U64) (low : U128) :
    ∃ out, fixed_compare.scaled_narrow_order high gap low = .ok out ∧
      out.val = Int.sign ((↑(high.val * 10 ^ gap.val) : Int) - low.val) := by
  unfold fixed_compare.scaled_narrow_order
  by_cases zero : gap = 0#u64
  · simpa [zero, Std.lift, Std.bind_ok] using ordering_sign_u128 high low
  · rw [ite_eq_right zero]
    simp only [Std.lift, Std.bind_ok]
    let chunk := core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS
    have chunkVal : chunk.val = 19 := by
      unfold chunk decimal_limb.POWER10_CHUNK_DIGITS
      exact U32.cast_U64_val_eq _
    obtain ⟨n, run, val⟩ := checked
      (U64.mul_spec (x := 2#u64) (y := chunk) (by rw [chunkVal, U64.max_eq]; decide))
    have same : n = 38#u64 := (UScalar.eq_equiv _ _).2 (by rw [val, chunkVal]; rfl)
    rw [same] at run
    change ∃ out, Std.bind (2#u64 * chunk) _ = .ok out ∧ _
    rw [run, Std.bind_ok]
    by_cases large : 38#u64 < gap
    · rw [ite_eq_left large]
      by_cases hz : high = 0#u128
      · simpa [hz] using ordering_sign_u128 high low
      · rw [ite_eq_right hz]
        have nonzero : 0 < high.val := by scalar_tac
        have width : 39 ≤ gap.val := by scalar_tac
        have power := Nat.pow_le_pow_right (show 0 < (10 : Nat) by decide) width
        have scaled : 10 ^ gap.val ≤ high.val * 10 ^ gap.val := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10 ^ gap.val) nonzero
        have limit := U128.le_max low
        change low.val ≤ 340282366920938463463374607431768211455 at limit
        have sign : 0 < (↑(high.val * 10 ^ gap.val) : Int) - low.val := by omega
        exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos sign).symm⟩
    · rw [ite_eq_right large]
      let places := UScalar.cast .U32 gap
      have gapBound : gap.val ≤ 38 := by scalar_tac
      have placesVal : places.val = gap.val := by
        dsimp only [places]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show gap.val < 2 ^ 32 by omega)
      have hpow : ∀ a, (∃ factor, decimal_limb.power10_u128 places = .ok factor ∧
          factor.val = 10 ^ gap.val) →
          ∃ out, (Std.bind (decimal_limb.power10_u128 places) fun factor =>
            match U128.checked_mul a factor with
            | none => Result.ok 1#i8
            | some aligned => fixed_compare.ordering_sign (compare aligned.val low.val)) = .ok out ∧
            out.val = Int.sign ((↑(a.val * 10 ^ gap.val) : Int) - low.val) := by
        rintro a ⟨factor, run, value⟩
        rw [run, Std.bind_ok]
        simpa only [value] using checked_scale_order a low factor
      have power : ∃ factor, decimal_limb.power10_u128 places = .ok factor ∧ factor.val = 10 ^ gap.val := by
        rw [← placesVal]
        obtain ⟨factor, run, value⟩ := power10_u128_correct places (placesVal ▸ gapBound)
        refine ⟨factor, ?_, value⟩
        with_unfolding_all exact run
      by_cases short : places ≤ decimal_limb.POWER10_CHUNK_DIGITS
      · rw [ite_eq_left short]
        let maxWord := core.convert.num.FromU128U64.from core.num.U64.MAX
        by_cases single : high ≤ maxWord
        · rw [ite_eq_left single]
          have wordBound : high.val ≤ U64.max := by
            have maxVal : maxWord.val = U64.max := by
              unfold maxWord
              rw [show core.convert.num.FromU128U64.from core.num.U64.MAX =
                UScalar.cast .U128 core.num.U64.MAX from rfl, U64.cast_U128_val_eq, U64.max_eq]
              rfl
            have less : high.val ≤ maxWord.val := by scalar_tac
            omega
          let word := UScalar.cast .U64 high
          have wordVal : word.val = high.val := by
            dsimp only [word]
            exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show high.val < 2 ^ 64 by scalar_tac)
          have placeBound : places.val ≤ 19 := by
            change places.val ≤ (19#u32).val
            scalar_tac
          obtain ⟨power, powRun, powVal⟩ := small_power10_correct places placeBound
          rw [powRun, Std.bind_ok]
          obtain ⟨lo, hi, mulRun, mulVal⟩ := h word power 0#u64
          rw [mulRun, Std.bind_ok, Std.uncurry_apply_pair]
          have pack := coefficient_u128_correct lo hi
          change ∃ packed, decimal_limb.coefficient_u128 lo hi = .ok packed ∧ _ at pack
          obtain ⟨packed, packRun, packVal⟩ := pack
          simp only [packRun, Std.bind_ok]
          have value : packed.val = high.val * 10 ^ gap.val := by
            rw [packVal]
            change lo.val + (2 ^ 64) * hi.val = _
            rw [Nat.mul_comm (2 ^ 64)]
            change lo.val + hi.val * (2 ^ 64) = _ at mulVal
            rw [mulVal, wordVal, powVal, placesVal]
            rfl
          obtain ⟨out, res, correct⟩ := ordering_sign_u128 packed low
          exact ⟨out, res, by simpa only [value] using correct⟩
        · rw [ite_eq_right single]
          exact hpow high power
      · rw [ite_eq_right short]
        exact hpow high power

def signedMagnitude (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else n

private theorem ordering_sign_i8 (a b : I8) :
    ∃ out, fixed_compare.ordering_sign (core.cmp.impls.OrdI8.cmp a b) = .ok out ∧
      out.val = Int.sign (a.val - b.val) := by
  change ∃ out, fixed_compare.ordering_sign (compare a.val b.val) = .ok out ∧ _
  cases h : compare a.val b.val with
  | lt =>
    have hv := Int.compare_eq_lt.mp h
    exact ⟨(-1)#i8, rfl, (Int.sign_eq_neg_one_of_neg (by omega)).symm⟩
  | eq =>
    have hv := Int.compare_eq_eq.mp h
    exact ⟨0#i8, rfl, by simp [hv]⟩
  | gt =>
    have hv := Int.compare_eq_gt.mp h
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩

private theorem negate_order (z : Int) (n : I8) (hv : n.val = z.sign) (flip : Bool) :
    ∃ out, fixed_compare.signed_order n flip = .ok out ∧
      out.val = (if flip then -z else z).sign := by
  cases flip
  · exact ⟨n, rfl, hv⟩
  · simp only [ite_true]
    rcases lt_trichotomy z 0 with h | rfl | h
    · rw [Int.sign_eq_neg_one_of_neg h] at hv
      have same : n = (-1)#i8 := IScalar.val_eq_imp n _ hv
      exact ⟨1#i8, by rw [same]; rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩
    · have same : n = 0#i8 := IScalar.val_eq_imp n _ hv
      exact ⟨0#i8, by rw [same]; rfl, rfl⟩
    · rw [Int.sign_eq_one_of_pos h] at hv
      have same : n = 1#i8 := IScalar.val_eq_imp n _ hv
      refine ⟨(-1)#i8, by rw [same]; rfl, ?_⟩
      change (-1 : Int) = (-z).sign
      exact (Int.sign_eq_neg_one_of_neg (show -z < 0 by omega)).symm

private theorem signedMagnitude_sign (negative : Bool) (n : Nat) :
    ∃ out, fixed_compare.sign (decide (n = 0)) negative = .ok out ∧
      out.val = (signedMagnitude negative n).sign := by
  by_cases zero : n = 0
  · subst n
    exact ⟨0#i8, rfl, by cases negative <;> simp [signedMagnitude]⟩
  · cases negative
    · refine ⟨1#i8, by simp [fixed_compare.sign, zero], ?_⟩
      exact (Int.sign_eq_one_of_pos (by simp [signedMagnitude]; omega)).symm
    · refine ⟨(-1)#i8, by simp [fixed_compare.sign, zero], ?_⟩
      exact (Int.sign_eq_neg_one_of_neg (by simp [signedMagnitude]; omega)).symm

private theorem decided_sign (a b : Nat) (an bn : Bool)
    (condition : an ≠ bn ∨ a = 0 ∨ b = 0) :
    ((signedMagnitude an a).sign - (signedMagnitude bn b).sign).sign =
      (signedMagnitude an a - signedMagnitude bn b).sign := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a b
    cases an <;> cases bn <;> simp [signedMagnitude]
  · subst a
    cases an <;> cases bn <;>
      simp [signedMagnitude, Int.sign_neg, Int.sign_eq_one_of_pos (show 0 < (b : Int) by omega)]
  · subst b
    cases an <;> cases bn <;>
      simp [signedMagnitude, Int.sign_neg, Int.sign_eq_one_of_pos (show 0 < (a : Int) by omega)]
  · have neq : an ≠ bn := by tauto
    cases an <;> cases bn <;> try exact (neq rfl).elim
    all_goals simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true]
    · rw [Int.sign_eq_one_of_pos (show 0 < (a : Int) by omega),
        Int.sign_eq_neg_one_of_neg (show -(b : Int) < 0 by omega),
        Int.sign_eq_one_of_pos (show 0 < (a : Int) - -(b : Int) by omega)]
      decide
    · rw [Int.sign_eq_neg_one_of_neg (show -(a : Int) < 0 by omega),
        Int.sign_eq_one_of_pos (show 0 < (b : Int) by omega),
        Int.sign_eq_neg_one_of_neg (show -(a : Int) - (b : Int) < 0 by omega)]
      decide

private theorem no_scale_sign (n t : Nat) (negative : Bool) :
    (signedMagnitude negative (n * 10 ^ t)).sign = (signedMagnitude negative n).sign := by
  by_cases z : n = 0
  · subst n; simp
  have p : 0 < (n * 10 ^ t) := Nat.mul_pos (by omega) (by positivity)
  cases negative
  · simp only [signedMagnitude, Bool.false_eq_true, ite_false]
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · simp only [signedMagnitude, ite_true]
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

def comparisonSign (a : Nat) (e : I64) (an : Bool) (b : Nat) (f : I64) (bn : Bool) : Int :=
  let q := min e.val f.val
  (signedMagnitude an (a * 10 ^ (e.val - q).toNat) -
    signedMagnitude bn (b * 10 ^ (f.val - q).toNat)).sign

private theorem decided_order (a b : Nat) (an bn : Bool) (e f : I64)
    (condition : an ≠ bn ∨ a = 0 ∨ b = 0)
    (k : fixed_compare.ComparisonPlan → Result I8) (done : ∀ m, k (.Decided m) = .ok m) :
    ∃ out,
      Std.bind (do
        let x ← fixed_compare.sign (decide (a = 0)) an
        let y ← fixed_compare.sign (decide (b = 0)) bn
        let m ← fixed_compare.ordering_sign (core.cmp.impls.OrdI8.cmp x y)
        Result.ok (fixed_compare.ComparisonPlan.Decided m)) k = .ok out ∧
      out.val = comparisonSign a e an b f bn := by
  obtain ⟨x, hx, vx⟩ := signedMagnitude_sign an a
  obtain ⟨y, hy, vy⟩ := signedMagnitude_sign bn b
  obtain ⟨out, run, value⟩ := ordering_sign_i8 x y
  refine ⟨out, ?_, ?_⟩
  · simp only [hx, hy, run, Std.bind_ok, done]
  · rw [value, vx, vy]
    unfold comparisonSign
    rw [← decided_sign _ _ _ _ (by simpa using condition),
        no_scale_sign, no_scale_sign]

theorem comparison_plan_order {α : Type} (absDiff : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff)
    (mag : α → Nat) (scale : α → U64 → α → Result I8)
    (a b : α) (e f : I64) (an bn : Bool)
    (scaleCorrect : mag a ≠ 0 → mag b ≠ 0 →
      ∀ (high low : α), (high = a ∧ low = b ∨ high = b ∧ low = a) → ∀ gap : U64,
        ∃ out, scale high gap low = .ok out ∧
          out.val = Int.sign ((↑(mag high * 10 ^ gap.val) : Int) - mag low)) :
    ∃ out,
      (Std.bind (fixed_compare.comparison_plan (decide (mag a = 0)) e an (decide (mag b = 0)) f bn)
        (fun plan => match plan with
          | .Decided out => .ok out
          | .SameExponent => Std.bind (scale a 0#u64 b) (fun m => fixed_compare.signed_order m an)
          | .Magnitude gap swapped reverse =>
            Std.bind (if swapped then Result.ok (b, a) else Result.ok (a, b))
              (fun (high, low) => Std.bind (scale high gap low) (fun m => fixed_compare.signed_order m reverse)))) =
        .ok out ∧ out.val = comparisonSign (mag a) e an (mag b) f bn := by
  let k : fixed_compare.ComparisonPlan → Result I8 := fun plan => match plan with
    | .Decided out => .ok out
    | .SameExponent => Std.bind (scale a 0#u64 b) (fun m => fixed_compare.signed_order m an)
    | .Magnitude gap swapped reverse =>
      Std.bind (if swapped then Result.ok (b, a) else Result.ok (a, b))
        (fun (high, low) => Std.bind (scale high gap low) (fun m => fixed_compare.signed_order m reverse))
  change ∃ out, Std.bind
    (fixed_compare.comparison_plan (decide (mag a = 0)) e an (decide (mag b = 0)) f bn) k =
      .ok out ∧ _
  by_cases condition : an ≠ bn ∨ mag a = 0 ∨ mag b = 0
  · obtain ⟨out, run, value⟩ := decided_order (mag a) (mag b) an bn e f condition k (fun _ => rfl)
    refine ⟨out, ?_, value⟩
    unfold fixed_compare.comparison_plan
    simp only [Std.lift, Std.bind_ok]
    rcases condition with h | h | h
    · simpa only [bne_iff_ne, ite_eq_left h] using run
    · by_cases flags : an = bn
      · simpa only [bne_iff_ne, ite_eq_right (not_not_intro flags), h, decide_true, ite_true] using run
      · simpa only [bne_iff_ne, ite_eq_left flags] using run
    · by_cases flags : an = bn
      · by_cases za : mag a = 0 <;>
          simpa only [bne_iff_ne, ite_eq_right (not_not_intro flags), h, za, decide_true, decide_false,
            Bool.false_eq_true, ite_false, ite_true] using run
      · simpa only [bne_iff_ne, ite_eq_left flags] using run
  have flags : an = bn := by tauto
  have za : mag a ≠ 0 := by tauto
  have zb : mag b ≠ 0 := by tauto
  subst bn
  simp only [fixed_compare.comparison_plan, bne_self_eq_false, Bool.false_eq_true,
    za, zb, decide_false, ite_false]
  by_cases exponent : e = f
  · subst f
    simp only [ite_true, Std.bind_ok, k]
    obtain ⟨m, run, value⟩ := scaleCorrect za zb a b (Or.inl ⟨rfl, rfl⟩) 0#u64
    rw [run, Std.bind_ok]
    obtain ⟨out, hr, hv⟩ := negate_order _ m value an
    refine ⟨out, hr, ?_⟩
    rw [hv]
    cases an <;>
      simp only [comparisonSign, min_self, Int.sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
        signedMagnitude, Bool.false_eq_true, ite_false, ite_true,
        show (0#u64).val = 0 from rfl, Int.neg_sub]; congr 1; omega
  · rw [ite_eq_right exponent]
    obtain ⟨gap, run, value⟩ := absDiff e f
    rw [run, Std.bind_ok, Std.bind_ok]
    dsimp only [k]
    by_cases lt : e < f
    · have le : e.val ≤ f.val := by scalar_tac
      have gapVal : gap.val = (f.val - e.val).toNat := by
        rw [value, ← Int.natAbs_neg (e.val - f.val), Int.neg_sub]
        omega
      simp only [lt, decide_true, ite_true, Std.bind_ok]
      obtain ⟨m, run, value⟩ := scaleCorrect za zb b a (Or.inr ⟨rfl, rfl⟩) gap
      rw [run, Std.bind_ok]
      obtain ⟨out, hr, hv⟩ := negate_order _ m value (an ^^ true)
      refine ⟨out, hr, ?_⟩
      rw [hv, gapVal]
      cases an <;>
        simp only [comparisonSign, min_eq_left le, Int.sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
          signedMagnitude, Bool.false_eq_true, ite_false, ite_true, Bool.xor_true, Bool.not_false,
          Bool.not_true, Int.neg_sub]; congr 1; omega
    · have le : f.val ≤ e.val := by scalar_tac
      have gapVal : gap.val = (e.val - f.val).toNat := by
        rw [value]
        omega
      simp only [lt, decide_false, Bool.false_eq_true, ite_false, Std.bind_ok]
      obtain ⟨m, run, value⟩ := scaleCorrect za zb a b (Or.inl ⟨rfl, rfl⟩) gap
      rw [run, Std.bind_ok]
      obtain ⟨out, hr, hv⟩ := negate_order _ m value (an ^^ false)
      refine ⟨out, hr, ?_⟩
      rw [hv, gapVal]
      cases an <;>
        simp only [comparisonSign, min_eq_right le, Int.sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
          signedMagnitude, Bool.false_eq_true, ite_false, ite_true, Bool.xor_false,
          Int.neg_sub]; congr 1; omega

open private coefficient_u128_correct read_uint256_correct from IntegerProjectionDiscard

private theorem readWide (words : Slice U64) (width : words.val.length ≤ 4) :
    ∃ out, payload.read_uint256 words = .ok out ∧
      coefficientValue out.val = coefficientValue words.val := by
  obtain ⟨out, run, value⟩ := read_uint256_correct words width
  exact ⟨out, by with_unfolding_all exact run, value⟩

private theorem readNarrow (words : Slice U64) (pos : 0 < words.val.length) (width : words.val.length ≤ 2) :
    ∃ out, payload.read_u128 words = .ok out ∧ out.val = coefficientValue words.val := by
  cases contents : words.val with
  | nil => simp [contents] at pos
  | cons a rest =>
    cases rest with
    | nil =>
      refine ⟨core.convert.num.FromU128U64.from a, ?_, ?_⟩
      · have hlen : Slice.len words = 1#usize := by
          apply (UScalar.eq_equiv _ _).2
          simp [Slice.len, contents]
        simp [payload.read_u128, hlen, Slice.index_usize, Slice.getElem?_Usize_eq, contents, Std.bind_ok]
      · exact U64.cast_U128_val_eq a
    | cons b rest =>
      cases rest with
      | nil =>
        obtain ⟨out, run, val⟩ := coefficient_u128_correct a b
        refine ⟨out, ?_, ?_⟩
        · have hlen : Slice.len words ≠ 1#usize := by
            intro eq
            have v := congrArg (fun n : Usize => n.val) eq
            simp [Slice.len, contents] at v
          simp [payload.read_u128, hlen, Slice.index_usize, Slice.getElem?_Usize_eq, contents,
            Std.bind_ok]
          with_unfolding_all exact run
        · change out.val = a.val + (2 ^ 64) * (b.val + (2 ^ 64) * 0)
          simpa only [Nat.mul_zero, Nat.add_zero, NumberMultiply.radix] using val
      | cons c rest => simp [contents] at width

private theorem wideScale (h : OrderContracts) (high low : Slice U64) (gap : U64)
    (ha : high.val.length ≤ 4) (hb : low.val.length ≤ 4) :
    ∃ out, fixed_compare.scaled_wide_order high gap low = .ok out ∧
      out.val = Int.sign ((↑(coefficientValue high.val * 10 ^ gap.val) : Int) - coefficientValue low.val) := by
  obtain ⟨x, readX, valueX⟩ := readWide high ha
  obtain ⟨scaled, fits, run, bound, correct, _⟩ := scale_correct (scale_words_full_contract h.intrinsic h.first) x gap
  unfold fixed_compare.scaled_wide_order
  simp only [readX, run, Std.bind_ok, Std.uncurry_apply_pair]
  cases fits
  · have overflow : cap ≤ coefficientValue x.val * 10 ^ gap.val :=
      Nat.le_of_not_lt (fun less => Bool.false_ne_true (bound.2 less))
    have lowBound := _root_.Feelite.IteratorOrder.wordsValue_lt low.val
    change coefficientValue low.val < (2 ^ 64) ^ low.val.length at lowBound
    have below : coefficientValue low.val < cap := lowBound.trans_le
      (Nat.pow_le_pow_right (by decide) hb)
    have positive : 0 < (↑(coefficientValue high.val * 10 ^ gap.val) : Int) - coefficientValue low.val := by
      rw [valueX] at overflow
      omega
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos positive).symm⟩
  · obtain ⟨y, readY, valueY⟩ := readWide low hb
    simp only [ite_true, readY, Std.bind_ok]
    obtain ⟨out, compare, value⟩ := cmp_mag_exact h.lex scaled y
    have scaledValue := correct rfl
    change coefficientValue scaled.val = coefficientValue x.val * 10 ^ gap.val at scaledValue
    change out.val = Int.sign ((coefficientValue scaled.val : Int) - coefficientValue y.val) at value
    exact ⟨out, compare, by simpa only [scaledValue, valueX, valueY] using value⟩

private theorem sliceMagnitude (h : OrderContracts) (a b : Slice U64) (gap : U64)
    (pa : 0 < a.val.length) (pb : 0 < b.val.length) (wa : a.val.length ≤ 4) (wb : b.val.length ≤ 4) :
    ∃ out, fixed_compare.magnitude_order a gap b = .ok out ∧
      out.val = Int.sign ((↑(coefficientValue a.val * 10 ^ gap.val) : Int) - coefficientValue b.val) := by
  unfold fixed_compare.magnitude_order
  by_cases ha : Slice.len a ≤ 2#usize
  · rw [ite_eq_left ha]
    by_cases hb : Slice.len b ≤ 2#usize
    · rw [ite_eq_left hb]
      have ha' : a.val.length ≤ 2 := by scalar_tac
      have hb' : b.val.length ≤ 2 := by scalar_tac
      obtain ⟨x, readX, valueX⟩ := readNarrow a pa ha'
      obtain ⟨y, readY, valueY⟩ := readNarrow b pb hb'
      rw [readX, Std.bind_ok, readY, Std.bind_ok]
      simpa only [valueX, valueY] using narrowScale h.intrinsic x gap y
    · rw [ite_eq_right hb]
      exact wideScale h a b gap wa wb
  · rw [ite_eq_right ha]
    exact wideScale h a b gap wa wb

open PowerStage.feelite_decnum.fixed_exact.normalized in
theorem exact_order (h : OrderContracts) (a b : ExactDecimalRef)
    (wa : a.coefficient.val.length ≤ 4) (wb : b.coefficient.val.length ≤ 4)
    (za : a.coefficient.val.length = 0 ↔ coefficientValue a.coefficient.val = 0)
    (zb : b.coefficient.val.length = 0 ↔ coefficientValue b.coefficient.val = 0) :
    ∃ out, fixed_compare.exact_decimal_order a b = .ok out ∧
      out.val = comparisonSign (coefficientValue a.coefficient.val) a.exponent a.negative
        (coefficientValue b.coefficient.val) b.exponent b.negative := by
  let mag : Slice U64 → Nat := fun s => coefficientValue s.val
  have empty (s : Slice U64) (z : s.val.length = 0 ↔ mag s = 0) :
      core.slice.Slice.is_empty s = .ok (decide (mag s = 0)) := by
    unfold core.slice.Slice.is_empty
    congr 1
    rw [decide_eq_decide]
    simpa [Slice.len] using z
  have run := comparison_plan_order h.absDiff mag fixed_compare.magnitude_order
    a.coefficient b.coefficient a.exponent b.exponent a.negative b.negative (by
      intro ha hb hi lo order gap
      have pa : 0 < a.coefficient.val.length := Nat.pos_of_ne_zero (mt za.mp ha)
      have pb : 0 < b.coefficient.val.length := Nat.pos_of_ne_zero (mt zb.mp hb)
      rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sliceMagnitude h _ _ gap pa pb wa wb
      · exact sliceMagnitude h _ _ gap pb pa wb wa)
  unfold fixed_compare.exact_decimal_order
  simp only [ExactDecimalRef.parts, Std.bind_ok, Std.uncurry_apply_pair, empty _ za, empty _ zb]
  exact run


open fixed_exact.normalized (ExactDecimalRef)
open private trimmed_empty_iff from DivisionEntry

noncomputable abbrev operandSearch (i : DivisionCorePremises.WordIter) :=
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64) i ()

noncomputable abbrev operandMapOr (o : Option Usize) :=
  core.option.Option.map_or
    payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize o 0#usize ()

def OperandTrim : Prop :=
  ∀ words : Slice U64, words.val.length = 4 →
    ∃ used, payload.integer_words words = .ok used ∧ DivisionProof.Trimmed words.val used.val

private theorem coefficient_eq_wordsValue (xs : List U64) :
    coefficientValue xs = DivisionCorePremises.wordsValue xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [DivisionProof.words_cons]
    change x.val + 2 ^ 64 * coefficientValue xs = x.val + 2 ^ 64 * DivisionCorePremises.wordsValue xs
    rw [ih]

private theorem operand (trimWords : OperandTrim)
    (x : Uint256) (e : I64) (nx : Bool) :
    ∃ a, ExactDecimalRef.from_wide x e nx = .ok a ∧
      a.exponent = e ∧ a.negative = nx ∧ a.coefficient.val.length ≤ 4 ∧
      coefficientValue a.coefficient.val = coefficientValue x.val ∧
      (a.coefficient.val.length = 0 ↔ coefficientValue x.val = 0) := by
  let words := x.to_slice
  have width : words.val.length = 4 := by simp [words, x.property]
  obtain ⟨used, run, trim⟩ := trimWords words width
  obtain ⟨slice, index, contents, _⟩ :=
    checked (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ words trim.1)
  rw [List.slice_zero_j] at contents
  refine ⟨⟨slice, e, nx⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold ExactDecimalRef.from_wide ExactDecimalRef.from_words
    simp only [show x.to_slice = words from rfl, Std.lift, Std.bind_ok, run,
      core.slice.index.Slice.index, index]
  · rw [contents, List.length_take, width]
    exact min_le_right ..
  · simpa only [contents, coefficient_eq_wordsValue, words, Array.val_to_slice] using trim.value
  · simpa only [contents, coefficient_eq_wordsValue, words, Array.val_to_slice] using trimmed_empty_iff trim

theorem fixed_parts_order_with_trim
    (h : OrderContracts) (trimWords : OperandTrim)
    (x : Uint256) (e : I64) (nx : Bool) (y : Uint256) (f : I64) (ny : Bool) :
    let q := min e.val f.val
    ∃ out, fixed_compare.fixed_parts_order (x,e,nx) (y,f,ny) = .ok out ∧
      out.val = Int.sign (signedAt q x e nx - signedAt q y f ny) := by
  obtain ⟨a, ar, ae, an, aw, av, az⟩ := operand trimWords x e nx
  obtain ⟨b, br, be, bn, bw, bv, bz⟩ := operand trimWords y f ny
  obtain ⟨out, run, val⟩ := exact_order h a b aw bw (az.trans (by rw [av])) (bz.trans (by rw [bv]))
  refine ⟨out, ?_, ?_⟩
  · simpa only [fixed_compare.fixed_parts_order, ar, br, Std.bind_ok, Std.uncurry_apply_pair] using run
  · rw [val]
    simp only [comparisonSign, signedMagnitude, ae, an, av, be, bn, bv, signedAt, unsignedAt]
    rfl


theorem fixed_parts_order_correct
    (h : OrderContracts) (rs : DivisionCorePremises.RPositionPremise operandSearch)
    (map : IntegerProjectionPremises.MapOrPremise (@PowerStage.feelite_decnum.core.option.Option.map_or))
    (x : Uint256) (e : I64) (nx : Bool) (y : Uint256) (f : I64) (ny : Bool) :
    let q := min e.val f.val
    ∃ out, fixed_compare.fixed_parts_order (x,e,nx) (y,f,ny) = .ok out ∧
      out.val = Int.sign (signedAt q x e nx - signedAt q y f ny) := by
  apply fixed_parts_order_with_trim h _ x e nx y f ny
  intro words width
  have mapOrder (o : Option Usize) : operandMapOr o = DivisionCorePremises.mapOrModel o := by
    unfold operandMapOr
    rw [map]
    cases o <;> rfl
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ used, Std.bind (operandSearch ⟨words, 0⟩) (fun (o, _) => operandMapOr o) =
    .ok used ∧ DivisionProof.Trimmed words.val used.val
  rw [DivisionProof.search_bind (rs ⟨words, 0⟩ rfl (Or.inl width)) _ fun _ _ _ => rfl]
  simpa only [DivisionCorePremises.rPositionModel] using
    DivisionProof.search_used_by operandMapOr
      (bound := 4) ⟨(mapOrder none).trans rfl, fun i _ => mapOrder (some i)⟩
      words.val words rfl (le_of_eq width)

theorem order_contract (hCmp : IteratorLex) (hmul : ScaleMul) (hfirst : FirstMutEmpty)
    (rs : DivisionCorePremises.RPositionPremise operandSearch)
    (map : IntegerProjectionPremises.MapOrPremise (@PowerStage.feelite_decnum.core.option.Option.map_or))
    (absDiff : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    ∀ (a : Uint256) (ea : I64) (b : Uint256) (eb : I64),
      ∃ i, fixed_compare.fixed_parts_order (a, ea, false) (b, eb, false) = .ok i ∧
        (i = 0#i8 ↔ fixedValue a ea = fixedValue b eb) := by
  apply order_contract_from_sign
  intro a ea b eb
  simpa [signedAt] using fixed_parts_order_correct ⟨hmul, hfirst, hCmp, absDiff⟩ rs map a ea false b eb false

open private absDiffModel from RoundedPowerStagePadding

theorem order_contracts_jointly_satisfiable :
    ∃ cmp mul first absDiff rposition map,
      IteratorLexFor cmp ∧ ScaleMulFor mul ∧ FirstMutEmptyFor first ∧
      ExactComparisonPremiseModels.AbsDiffPremise absDiff ∧ DivisionCorePremises.RPositionPremise rposition ∧
      IntegerProjectionPremises.MapOrPremise map := by
  obtain ⟨cmp, mul, first, hc, hm, hf⟩ := standard_contracts_jointly_satisfiable
  refine ⟨cmp, mul, first, absDiffModel, DivisionCorePremises.rPositionModel, IntegerProjectionPremises.mapOrModel,
    hc, hm, hf, ?_, ?_, fun _ _ _ _ => rfl⟩
  · intro a b
    exact ⟨_, rfl, U64.ofNatCore_val_eq _⟩
  · intro _ _ _ index rest run
    exact ⟨rest, run⟩

#print axioms order_contracts_jointly_satisfiable
#print axioms fixed_parts_order_correct
#print axioms order_contract
#print axioms standard_contracts_jointly_satisfiable
end Feelite.RoundedPowerStageOrder
