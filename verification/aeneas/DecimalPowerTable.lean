import LimbDigitsCall
import DivisionWordProofs
import Mathlib.Tactic.LinearCombination

namespace Feelite.DecimalPowerTable

open Aeneas Aeneas.Std Result ControlFlow
open feelite_decnum (Uint256)
open DivisionCorePremises (radix wordsValue)
open DivisionProof (checked words_append words_cons words_nil)
open LimbDigitsCall

private abbrev Table := Array Uint256 78#usize
private abbrev RowState := Table × U128 × Usize

private theorem prefix_succ (xs : List U64) (j : Nat) (hj : j < xs.length) :
    wordsValue (xs.take (j + 1)) = wordsValue (xs.take j) + radix ^ j * xs[j].val := by
  rw [List.take_succ_eq_append_getElem hj, words_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), words_cons, words_nil, Nat.mul_zero, Nat.add_zero]

private theorem read_set_same (p : Table) (e : Usize) (r : Uint256) (h : e.val < 78) :
    (p.set e r).val[e.val]'(by simpa [Array.length_eq] using h) = r := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (l := (p.set e r).val)
    (by simpa [Array.length_eq] using h), Array.set_val_eq]
  exact List.getElem?_set_self (by simpa [p.property] using h)

private theorem read_set_other (p : Table) (e : Usize) (r : Uint256)
    (i : Nat) (hi : i < 78) (hne : e.val ≠ i) :
    (p.set e r).val[i]'(by simpa [Array.length_eq] using hi) =
      p.val[i]'(by simpa [Array.length_eq] using hi) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (l := (p.set e r).val)
    (by simpa [Array.length_eq] using hi), Array.set_val_eq, List.getElem?_set_ne hne,
    List.getElem?_eq_getElem]

private theorem row_correct (p : Table) (e : Usize) (he : 0 < e.val) (he' : e.val < 78)
    (fits : 10 * wordsValue (p.val[e.val - 1]'(by rw [p.property]; change _ < 78; omega)).val <
      radix ^ 4) :
    let prev := p.val[e.val - 1]'(by rw [p.property]; change _ < 78; omega)
    ∃ out, decimal_limb.powers10_loop0_loop0 p e 0#u128 0#usize = .ok out ∧
      (∀ i (hi : i < 78), e.val ≠ i →
        out.val[i]'(by simpa [Array.length_eq] using hi) =
          p.val[i]'(by simpa [Array.length_eq] using hi)) ∧
      wordsValue (out.val[e.val]'(by simpa [Array.length_eq] using he')).val =
        10 * wordsValue prev.val := by
  let prev := p.val[e.val - 1]'(by rw [p.property]; change _ < 78; omega)
  let other (out : Table) := ∀ i (hi : i < 78), e.val ≠ i →
    out.val[i]'(by simpa [Array.length_eq] using hi) =
      p.val[i]'(by simpa [Array.length_eq] using hi)
  let current (out : Table) := out.val[e.val]'(by simpa [Array.length_eq] using he')
  let inv (st : RowState) : Prop :=
    let (out, carry, j) := st
    j.val ≤ 4 ∧ carry.val < 10 ∧ other out ∧
    wordsValue ((current out).val.take j.val) + radix ^ j.val * carry.val =
      10 * wordsValue (prev.val.take j.val)
  let post (out : Table) : Prop := other out ∧
    wordsValue (current out).val = 10 * wordsValue prev.val
  have run : decimal_limb.powers10_loop0_loop0 p e 0#u128 0#usize ⦃ post ⦄ := by
    unfold decimal_limb.powers10_loop0_loop0
    apply loop.spec_decr_nat (fun st : RowState => 4 - st.2.2.val) inv post
    · rintro ⟨out, carry, j⟩ ⟨hj, hcarry, hkeep, heq⟩
      dsimp only
      unfold decimal_limb.powers10_loop0_loop0.body
      split
      · rename_i small
        have hj' : j.val < 4 := small
        obtain ⟨pre, hpre, vpre, _⟩ := checked (Usize.sub_spec (x := e) (y := 1#usize) (by scalar_tac))
        change pre.val = e.val - 1 at vpre
        obtain ⟨a, ha, va⟩ := checked (Array.index_usize_spec out pre (by
          change pre.val < out.val.length
          rw [out.property]
          change pre.val < 78
          omega))
        have aprev : a = prev := by
          rw [va]
          unfold prev
          simpa only [vpre] using hkeep (e.val - 1) (by omega) (by omega)
        rw [aprev] at ha
        obtain ⟨x, hx, vx⟩ := checked (Array.index_usize_spec prev j (by simpa [Array.length_eq] using hj'))
        let wide := UScalar.cast .U128 x
        have vwide : wide.val = x.val :=
          UScalar.cast_val_mod_pow_of_inBounds_eq .U128 x (by scalar_tac)
        obtain ⟨ten, hten, vten⟩ := checked (U128.mul_spec (x := wide) (y := 10#u128) (by
          rw [vwide]; have := U64.lt_succ_max x; scalar_tac))
        change ten.val = wide.val * 10 at vten
        rw [vwide] at vten
        obtain ⟨product, hp, vp⟩ := checked (U128.add_spec (x := ten) (y := carry) (by
          have := U64.lt_succ_max x; scalar_tac))
        change product.val = ten.val + carry.val at vp
        obtain ⟨⟨row, back⟩, hrow, vrow, hback⟩ := checked
          (Array.index_mut_usize_spec out e (by simpa [Array.length_eq] using he'))
        change row = current out at vrow
        subst row
        let low := UScalar.cast .U64 product
        have vlow : low.val = product.val % radix := UScalar.cast_val_eq _ _
        obtain ⟨row', hrow', vrow'⟩ := checked
          (Array.update_spec (current out) j low (by simpa [Array.length_eq] using hj'))
        obtain ⟨carry', hcarry', vcarry', _⟩ := checked
          (U128.ShiftRight_IScalar_spec product 64#i32 (by decide) (by decide))
        change carry'.val = product.val >>> 64 at vcarry'
        rw [Nat.shiftRight_eq_div_pow] at vcarry'
        change carry'.val = product.val / radix at vcarry'
        obtain ⟨j', hjRun, vj'⟩ := checked (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        change j'.val = j.val + 1 at vj'
        simp only [hpre, ha, hx, Std.lift, Std.bind_ok]
        rw [hten, Std.bind_ok, hp, Std.bind_ok, hrow, Std.bind_ok]
        change (Std.bind ((current out).update j low) _) ⦃ _ ⦄
        simp only [hrow', hcarry', hjRun, Std.bind_ok, WP.spec_ok]
        subst back
        refine ⟨?_, ?_⟩
        · change j'.val ≤ 4 ∧ carry'.val < 10 ∧ other (out.set e row') ∧ _
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [vcarry']
            apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
            have := U64.lt_succ_max x
            change x.val < radix at this
            omega
          · intro i hi ne
            rw [read_set_other out e row' i hi ne]
            exact hkeep i hi ne
          · have same : current (out.set e row') = row' := read_set_same out e row' he'
            rw [same, vj', prefix_succ _ _ (by simpa [Array.length_eq] using hj'),
              prefix_succ _ _ (by simpa [Array.length_eq] using hj')]
            subst row'
            simp only [Array.set_val_eq, List.take_set_of_le (Nat.le_refl j.val),
              List.getElem_set_self, ← vx, pow_succ]
            have splitProduct : low.val + radix * carry'.val = x.val * 10 + carry.val := by
              rw [vlow, vcarry', Nat.mod_add_div, vp, vten]
            calc
              _ = wordsValue ((current out).val.take j.val) +
                  radix ^ j.val * (low.val + radix * carry'.val) := by ring
              _ = _ := by
                rw [splitProduct]
                linear_combination heq
        · omega
      · rename_i done
        have hj' : j.val = 4 := by
          change ¬ j.val < 4 at done
          omega
        rw [WP.spec_ok]
        refine ⟨hkeep, ?_⟩
        rw [hj', List.take_of_length_le (by simp),
          List.take_of_length_le (by simp)] at heq
        have carryZero : carry.val = 0 := by
          by_contra hn
          have large := Nat.mul_le_mul_left (radix ^ 4) (Nat.one_le_iff_ne_zero.mpr hn)
          rw [Nat.mul_one] at large
          change 10 * wordsValue prev.val < radix ^ 4 at fits
          omega
        simpa [carryZero] using heq
    · exact ⟨by decide, by decide, fun _ _ _ => rfl, rfl⟩
  change ∃ out, decimal_limb.powers10_loop0_loop0 p e 0#u128 0#usize = .ok out ∧ post out
  exact checked run

private theorem outer_correct (p : Table) (e : Usize) (he : 0 < e.val) (he' : e.val ≤ 78)
    (initial : ∀ i (hi : i < 78), i < e.val →
      wordsValue (p.val[i]'(by simpa [Array.length_eq] using hi)).val = 10 ^ i) :
    ∃ out, decimal_limb.powers10_loop0 p e = .ok out ∧
      ∀ i (hi : i < 78), wordsValue (out.val[i]'(by simpa [Array.length_eq] using hi)).val = 10 ^ i := by
  let inv (st : Table × Usize) : Prop :=
    let (out, k) := st
    0 < k.val ∧ k.val ≤ 78 ∧ ∀ i (hi : i < 78), i < k.val →
      wordsValue (out.val[i]'(by simpa [Array.length_eq] using hi)).val = 10 ^ i
  let post (out : Table) : Prop := ∀ i (hi : i < 78),
    wordsValue (out.val[i]'(by simpa [Array.length_eq] using hi)).val = 10 ^ i
  have run : decimal_limb.powers10_loop0 p e ⦃ post ⦄ := by
    unfold decimal_limb.powers10_loop0
    apply loop.spec_decr_nat (fun st : Table × Usize => 78 - st.2.val) inv post
    · rintro ⟨out, k⟩ ⟨hk, hk', hrows⟩
      dsimp only
      simp only [decimal_limb.powers10_loop0.body, Std.lift, Std.bind_ok]
      have len : (Slice.len out.to_slice).val = 78 := by
        rw [Slice.len_val]
        simp [Array.to_slice]
      split
      · rename_i lt
        change k.val < (Slice.len out.to_slice).val at lt
        rw [len] at lt
        have product : 10 * wordsValue (out.val[k.val - 1]'(by rw [out.property]; change _ < 78; omega)).val =
            10 ^ k.val := by
          rw [hrows (k.val - 1) (by omega) (by omega)]
          conv_rhs => rw [show k.val = k.val - 1 + 1 by omega, pow_succ, Nat.mul_comm]
        have fits : 10 ^ k.val < radix ^ 4 :=
          (Nat.pow_le_pow_right (by decide : 0 < 10) (show k.val ≤ 77 by omega)).trans_lt (by decide)
        obtain ⟨out', hrun, hkeep, hrow⟩ := row_correct out k hk lt (product ▸ fits)
        obtain ⟨k', hinc, vinc⟩ := checked (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        change k'.val = k.val + 1 at vinc
        simp only [hrun, hinc, Std.bind_ok, WP.spec_ok]
        refine ⟨?_, ?_⟩
        · refine ⟨by omega, by omega, ?_⟩
          intro i hi ilt
          by_cases eq : i = k.val
          · subst i
            exact hrow.trans product
          · rw [hkeep i hi (Ne.symm eq)]
            exact hrows i hi (by omega)
        · omega
      · rename_i ge
        change ¬ k.val < (Slice.len out.to_slice).val at ge
        rw [len] at ge
        rw [WP.spec_ok]
        exact fun i hi => hrows i hi (by omega)
    · exact ⟨he, he', initial⟩
  exact checked run

theorem powers10_correct :
    ∃ table : Array Uint256 78#usize, decimal_limb.POWERS10 = .ok table ∧
      ∀ t (ht : t < 78), wordsValue (table.val[t]'(by simpa [Array.length_eq] using ht)).val = 10 ^ t := by
  let zero := Array.repeat 4#usize 0#u64
  let powers := Array.repeat 78#usize zero
  obtain ⟨⟨r, back⟩, hread, hr, hback⟩ := checked
    (Array.index_mut_usize_spec powers 0#usize (by decide))
  have rz : r = zero := by
    rw [hr]
    simp [powers]
  subst r
  obtain ⟨one, hone, vone⟩ := checked (Array.update_spec zero 0#usize 1#u64 (by decide))
  have init : ∀ i (hi : i < 78), i < (1#usize).val →
      wordsValue ((back one).val[i]'(by simpa [Array.length_eq] using hi)).val = 10 ^ i := by
    intro i _ ilt
    change i < 1 at ilt
    have ieq : i = 0 := by omega
    subst i
    rw [hback]
    change wordsValue ((powers.set 0#usize one).val[(0#usize).val]'(by simp)).val = _
    rw [read_set_same powers 0#usize one (by decide)]
    subst one
    decide
  obtain ⟨table, hrun, rows⟩ := outer_correct (back one) 1#usize (by decide) (by decide) init
  exact ⟨table, by
    unfold decimal_limb.POWERS10 decimal_limb.powers10
    change Std.bind (powers.index_mut_usize 0#usize) _ = _
    have first : powers.index_mut_usize 0#usize = .ok (zero, back) := by rw [hread, rz]
    rw [first, Std.bind_ok]
    change Std.bind (zero.update 0#usize 1#u64) _ = _
    rw [hone, Std.bind_ok]
    exact hrun,
    rows⟩

end Feelite.DecimalPowerTable

#print axioms Feelite.DecimalPowerTable.powers10_correct
