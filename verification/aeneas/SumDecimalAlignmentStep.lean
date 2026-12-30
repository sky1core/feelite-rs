import SumDecimalAlignmentSpec

namespace Feelite.SumDecimalAlignment

open SumDecimalAlignmentSpec
open Aeneas Aeneas.Std ControlFlow
open DivisionCorePremises (wordsValue radix)
open feelite_decnum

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

private theorem small_power10_correct (k : U32) (hk : k.val ≤ 19) :
    ∃ factor, decimal_limb.small_power10 k = .ok factor ∧ factor.val = 10 ^ k.val := by
  obtain ⟨index, hcast, hval⟩ := DivisionProof.checked
    (UScalar.cast_inBounds_spec .Usize k (by scalar_tac))
  change index.val = k.val at hval
  simp only [decimal_limb.small_power10, decimal_limb.WORD_POWERS10, hcast, Std.bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, Array.make_val, hval]
  interval_cases hp : k.val <;> simp

private theorem take_carry (pre : List U64) (carry : U64) (rest : List U64) :
    (pre ++ carry :: rest).take (pre.length + 1) = pre ++ [carry] := by
  change (pre ++ ([carry] ++ rest)).take (pre.length + 1) = pre ++ [carry]
  rw [← List.append_assoc]
  exact List.take_left' (by simp only [List.length_append, List.length_cons, List.length_nil])

theorem advance (c : ContractsFor extracted) (s : Words) (u : Usize) (d : U64)
    (h : Full s.val u.val) (room : u.val < s.val.length) (pos : 0 < d.val) :
    ∃ (t : Words) (v : Usize) (r : U64),
      decimal_limb.scale_words_loop.body s u d = .ok (cont (t, v, r)) ∧
      t.val.length = s.val.length ∧ v.val ≤ u.val + 1 ∧ r.val = d.val - min d.val 19 ∧
      Full t.val v.val ∧
      wordsValue (t.val.take v.val) = wordsValue (s.val.take u.val) * 10 ^ min d.val 19 := by
  have hd : d ≠ 0#u64 := by
    intro he
    subst d
    exact Nat.lt_irrefl 0 pos
  let k := UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))
  have hk : k.val = min d.val 19 := chunk_value d
  have hsplitBound : u ≤ s.length := room.le
  obtain ⟨⟨⟨pre, tail⟩, back⟩, hsplit, hpre, htail, htake, _, hback⟩ :=
    DivisionProof.checked (core.slice.Slice.split_at_mut.spec s u hsplitBound)
  change pre.val.length = u.val at hpre
  change tail.val.length = s.val.length - u.val at htail
  change pre.val = s.val.take u.val at htake
  obtain ⟨factor, hfactor, hfactorVal⟩ :=
    small_power10_correct k (hk.trans_le (Nat.min_le_right _ _))
  obtain ⟨carry, out, hmul, hout, hprod⟩ :=
    DivisionProof.multiply_add_correct c.mul pre factor 0#u64
  have houtLen : out.val.length = u.val := hout.trans hpre
  have hp : wordsValue out.val + carry.val * radix ^ u.val =
      wordsValue (s.val.take u.val) * 10 ^ min d.val 19 := by
    rw [hpre, htake, hfactorVal, hk, show (0#u64).val = 0 from rfl, Nat.add_zero] at hprod
    exact hprod
  let kWide := core.convert.num.FromU64U32.from k
  have hkWide : kWide.val = min d.val 19 :=
    (core.convert.num.FromU64U32.from_val_eq k).trans hk
  have hsubBound : kWide.val ≤ d.val := hkWide.trans_le (Nat.min_le_left _ _)
  obtain ⟨r, hsub, hr, _⟩ := DivisionProof.checked (U64.sub_spec (x := d) (y := kWide) hsubBound)
  have hrVal : r.val = d.val - min d.val 19 := hr.trans (congrArg (d.val - ·) hkWide)
  dsimp only [k] at hfactor
  dsimp only [kWide, k] at hsub
  simp only [decimal_limb.scale_words_loop.body, bne_iff_ne, ite_eq_left hd, Std.lift,
    Std.bind_ok, hsplit, hfactor]
  dsimp! only
  rw [hmul, Std.bind_ok]
  dsimp! only
  by_cases hc : carry = 0#u64
  · obtain ⟨hjoined, hlen⟩ := hback out tail houtLen htail
    change (back (out, tail)).val.length = s.val.length at hlen
    have ht : (back (out, tail)).val.take u.val = out.val := by
      rw [hjoined]
      exact List.take_left' houtLen
    have hv : wordsValue ((back (out, tail)).val.take u.val) =
        wordsValue (s.val.take u.val) * 10 ^ min d.val 19 := by
      rw [ht]
      simpa only [hc, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] using hp
    refine ⟨back (out, tail), u, r, ?_, hlen, by omega, hrVal,
      ⟨h.1, by rw [hlen]; exact h.2.1, ?_⟩, hv⟩
    · simp only [ite_eq_right (not_not_intro hc), hsub, Std.bind_ok]
    · rw [hv]
      exact h.2.2.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  · have hcarry : 1 ≤ carry.val :=
      Nat.pos_of_ne_zero (fun e => hc ((UScalar.eq_equiv ..).mpr e))
    have htailPos : 0 < tail.val.length := by omega
    cases htailVal : tail.val with
    | nil => simp [htailVal] at htailPos
    | cons old rest =>
      obtain ⟨put, hfirst, hput⟩ := c.first tail old rest htailVal
      change core.slice.Slice.first_mut tail = .ok (some old, put) at hfirst
      have hadd : u.val + 1 ≤ Usize.max := (Nat.succ_le_of_lt room).trans s.property
      obtain ⟨v, hvadd, hvlen⟩ :=
        DivisionProof.checked (Usize.add_spec (x := u) (y := 1#usize) hadd)
      change v.val = u.val + 1 at hvlen
      have hupdated : (put (some carry)).val.length = tail.val.length := by
        simp only [hput, htailVal, List.length_cons]
      obtain ⟨hjoined, hlen⟩ := hback out (put (some carry)) houtLen (hupdated.trans htail)
      change (back (out, put (some carry))).val.length = s.val.length at hlen
      have ht : (back (out, put (some carry))).val.take v.val = out.val ++ [carry] := by
        rw [hjoined, hput, hvlen, ← houtLen]
        exact take_carry out.val carry rest
      have hwords : wordsValue ((back (out, put (some carry))).val.take v.val) =
          wordsValue out.val + carry.val * radix ^ u.val := by
        rw [ht, DivisionProof.words_append, houtLen, DivisionProof.words_cons, DivisionProof.words_nil,
          Nat.mul_zero, Nat.add_zero, Nat.mul_comm (radix ^ u.val)]
      refine ⟨back (out, put (some carry)), v, r, ?_, hlen, hvlen.le, hrVal,
        ⟨by omega, by omega, ?_⟩, hwords.trans hp⟩
      · rw [ite_eq_left hc, hfirst, Std.bind_ok]
        dsimp! only
        simp only [hvadd, hsub, Std.bind_ok]
      · rw [hwords, show v.val - 1 = u.val by omega]
        calc
          radix ^ u.val ≤ carry.val * radix ^ u.val := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right (radix ^ u.val) hcarry
          _ ≤ _ := Nat.le_add_left _ _

end Feelite.SumDecimalAlignment
