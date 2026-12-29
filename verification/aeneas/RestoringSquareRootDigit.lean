import RestoringSquareRootSpec
import DivisionWordProofs

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue radix)
open feelite_decnum

private theorem words_digit (xs : List U64) (q r : Nat) (hq : q < xs.length) (hr : r < 32) :
    wordsValue xs / 4 ^ (32 * q + r) % 4 = xs[q].val / 4 ^ r % 4 := by
  have hlength := List.length_take_of_le hq.le
  have hprefix := DivisionCorePremises.wordsValue_lt (xs.take q)
  rw [hlength] at hprefix
  have hdrop : wordsValue xs / radix ^ q = wordsValue (xs.drop q) := by
    conv_lhs => rw [← List.take_append_drop q xs]
    rw [DivisionProof.words_append, hlength, Nat.add_mul_div_left _ _ (pow_pos (by decide) _),
      Nat.div_eq_of_lt hprefix, Nat.zero_add]
  have hbase : 4 ^ (32 * q) = radix ^ q := by rw [pow_mul]; rfl
  have hradix : radix = 4 ^ r * (4 * 4 ^ (31 - r)) := by
    calc
      radix = 4 ^ 32 := rfl
      _ = 4 ^ (r + (31 - r + 1)) := by rw [show r + (31 - r + 1) = 32 by omega]
      _ = _ := by rw [pow_add, pow_succ']
  rw [pow_add, hbase, ← Nat.div_div_eq_div_mul, hdrop, List.drop_eq_getElem_cons hq,
    DivisionProof.words_cons, hradix, Nat.mul_assoc, Nat.mul_assoc 4,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem digit_correct (xs : Words) (i : Usize) (hi : i.val < xs.val.length * 32) :
    ∃ pair : U64, (do
      let i1 ← i / 32#usize
      let i2 ← Slice.index_usize xs i1
      let i3 ← i % 32#usize
      let i4 ← 2#usize * i3
      let i5 ← i2 >>> i4
      Std.lift (i5 &&& 3#u64)) = Result.ok pair ∧
      pair.val = wordsValue xs.val / 4 ^ i.val % 4 := by
  have hq : i.val / 32 < xs.val.length := (Nat.div_lt_iff_lt_mul (by decide)).2 hi
  have hr : i.val % 32 < 32 := Nat.mod_lt _ (by decide)
  apply DivisionProof.checked
  apply WP.spec_bind (Usize.div_spec i (y := 32#usize) (by decide))
  intro i1 hindex
  change i1.val = i.val / 32 at hindex
  have hindexBound : i1.val < xs.val.length := hindex ▸ hq
  apply WP.spec_bind (Slice.index_usize_spec xs i1 hindexBound)
  intro i2 hword
  apply WP.spec_bind (Usize.rem_spec i (y := 32#usize) (by decide))
  intro i3 hrem
  change i3.val = i.val % 32 at hrem
  have hmulBound : (2#usize).val * i3.val ≤ Usize.max := by
    change 2 * i3.val ≤ Usize.max
    exact (show 2 * i3.val ≤ 62 by omega).trans (by scalar_tac)
  apply WP.spec_bind (Usize.mul_spec hmulBound)
  intro i4 hmul
  change i4.val = 2 * i3.val at hmul
  apply WP.spec_bind (U64.ShiftRight_spec i2 i4 (by omega))
  intro i5 hshift
  rw [Std.lift, WP.spec_ok]
  change (i5.val &&& 3) = _
  rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  change i5.val % 4 = _
  have hword' : i2 = xs.val[i.val / 32] := hword.trans (getElem_congr_idx hindex)
  have hpos : 32 * (i.val / 32) + i.val % 32 = i.val := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hd := words_digit xs.val (i.val / 32) (i.val % 32) hq hr
  rw [hpos] at hd
  rw [hshift.1, Nat.shiftRight_eq_div_pow, hmul, hrem, pow_mul, hword']
  exact hd.symm

end Feelite.RestoringSquareRoot
