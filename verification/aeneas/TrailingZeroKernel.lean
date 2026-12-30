import TrailingZeroRemainder
import AggregateDecimalDownshiftPrefix

namespace Feelite.TrailingZeros

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DecimalNormalization Feelite.DivisionCorePremises Feelite.DivisionProof
open DecimalNormalizeExtract.decimal_factors

set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]

/-- `out` is `n` without `removed` trailing decimal zeros, at most `limit` of them. -/
structure Stripped (n : Nat) (limit : Int) (out : List U64) (removed : Int) : Prop where
  nonneg : 0 ≤ removed
  bound : removed ≤ max limit 0
  value : n = wordsValue out * 10 ^ removed.toNat
  trimmed : NonzeroEnd out
  stopped : removed = max limit 0 ∨ out = [] ∨ wordsValue out % 10 ≠ 0

private abbrev LoopState := NormalizeBack × Slice U64 × Slice U64 × I128
private abbrev LoopResult := Slice U64 × I128 × (Slice U64 × Slice U64)

abbrev SameLengths (words scratch : Slice U64) (buffers : Slice U64 × Slice U64) : Prop :=
  buffers.1.val.length = words.val.length ∧ buffers.2.val.length = scratch.val.length

private structure Invariant (words scratch : Slice U64) (limit : Int) (st : LoopState) : Prop where
  width : st.2.1.val.length ≤ words.val.length
  room : st.2.1.val.length ≤ st.2.2.1.val.length
  trimmed : NonzeroEnd st.2.1.val
  nonneg : 0 ≤ st.2.2.2.val
  bound : st.2.2.2.val ≤ max limit 0
  value : wordsValue words.val = wordsValue st.2.1.val * 10 ^ st.2.2.2.val.toNat
  buffers : ∀ a b : Slice U64, a.val.length = st.2.1.val.length →
    b.val.length = st.2.2.1.val.length → SameLengths words scratch (st.1 a b)

private def Finished (words scratch : Slice U64) (limit : Int) (out : LoopResult) : Prop :=
  Stripped (wordsValue words.val) limit out.1.val out.2.1.val ∧
    out.1.val.length ≤ words.val.length ∧ SameLengths words scratch out.2.2

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem small_power10_correct (n : U32) (small : n.val ≤ 19) :
    ∃ d, DecimalNormalizeExtract.decimal_limb.small_power10 n = .ok d ∧ d.val = 10 ^ n.val := by
  have same : DecimalNormalizeExtract.decimal_limb.small_power10 =
      feelite_decnum.decimal_limb.small_power10 := by
    unfold DecimalNormalizeExtract.decimal_limb.small_power10
      feelite_decnum.decimal_limb.small_power10
      DecimalNormalizeExtract.decimal_limb.WORD_POWERS10 feelite_decnum.decimal_limb.WORD_POWERS10
    rfl
  rw [same]
  exact Feelite.AggregateDecimalDownshift.small_power10_correct n small

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem value_pos_of_nonempty {words : List U64} (nonempty : words ≠ [])
    (trimmed : NonzeroEnd words) : 0 < wordsValue words := by
  by_contra! h
  have zero : wordsValue words = 0 := by omega
  have last := (words_zero words).1 zero _ (List.getLast_mem nonempty)
  exact trimmed _ (List.getLast?_eq_some_getLast nonempty) (by rw [last]; rfl)

omit [DecimalNormalizeExtract.ExternalFunctions] in
private theorem value_after_removal {n w q k : Nat} {removed next : Int}
    (hr : 0 ≤ removed) (hv : n = w * 10 ^ removed.toNat)
    (step : w = q * 10 ^ k) (count : next = removed + (k : Int)) :
    n = q * 10 ^ next.toNat := by
  have hn : next.toNat = k + removed.toNat := by omega
  rw [hv, step, hn, pow_add, Nat.mul_assoc]

private theorem step_correct {W : Nat} (contracts : OuterContractsFor W) (words scratch : Slice U64)
    (hLW : words.val.length ≤ W) (limit : I128) (st : LoopState)
    (inv : Invariant words scratch limit.val st) :
    (strip_decimal_trailing_zeros_loop.body limit st.1 st.2.1 st.2.2.1 st.2.2.2)
      ⦃ res => match res with
        | .done out => Finished words scratch limit.val out
        | .cont next => Invariant words scratch limit.val next ∧
            wordsValue next.2.1.val < wordsValue st.2.1.val ⦄ := by
  obtain ⟨back, w, s, removed⟩ := st
  have finish (stop : removed.val = max limit.val 0 ∨ w.val = [] ∨ wordsValue w.val % 10 ≠ 0)
      (b : Slice U64) (same : b.val.length = s.val.length) :
      Finished words scratch limit.val (w, removed, back w b) :=
    ⟨⟨inv.nonneg, inv.bound, inv.value, inv.trimmed, stop⟩, inv.width, inv.buffers w b rfl same⟩
  by_cases empty : w.val = []
  · have len : w.length = 0 := by simp [Slice.length, empty]
    simp only [strip_decimal_trailing_zeros_loop.body, core.slice.Slice.is_empty,
      len, decide_true, Std.bind_ok, ite_true]
    exact (WP.spec_ok _).2 (finish (Or.inr (Or.inl empty)) s rfl)
  have neLen : w.length ≠ 0 := by simpa [Slice.length] using empty
  by_cases guard : removed < limit
  swap
  · have stop : removed.val = max limit.val 0 := by
      have hb : removed.val ≤ max limit.val 0 := inv.bound
      have hn : 0 ≤ removed.val := inv.nonneg
      change ¬ removed.val < limit.val at guard
      omega
    simp only [strip_decimal_trailing_zeros_loop.body, core.slice.Slice.is_empty,
      neLen, decide_false, Std.bind_ok, Bool.false_eq_true, ite_false, guard]
    exact (WP.spec_ok _).2 (finish (Or.inl stop) s rfl)
  have hn : 0 ≤ removed.val := inv.nonneg
  have limitUpper : limit.val ≤ 2 ^ 127 - 1 := by
    have h := limit.hBounds.2
    change limit.val < 2 ^ 127 at h
    omega
  have gap : 0 < limit.val - removed.val := by change removed.val < limit.val at guard; omega
  obtain ⟨diff, diffRun, diffVal⟩ := checked (IScalar.sub_spec (x := limit) (y := removed) (by
    rw [IScalar.min_I128_eq]; omega) (by
    rw [IScalar.max_I128_eq]
    omega))
  obtain ⟨low, rest, word⟩ : ∃ low rest, w.val = low :: rest := by
    cases eq : w.val with
    | nil => exact (empty eq).elim
    | cons low rest => exact ⟨low, rest, rfl⟩
  have present : 0 < w.length := by simp [Slice.length, word]
  obtain ⟨first, indexRun, firstVal⟩ := checked (Slice.index_usize_spec w 0#usize present)
  have same : first = low := by simpa [word] using firstVal
  have indexLow : w.index_usize 0#usize = .ok low := indexRun.trans (congrArg Result.ok same)
  obtain ⟨zeros, tzRun, _, tzVal⟩ := contracts.tz low
  let chunk := DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
  have chunkVal : chunk.val = 19 := by
    unfold chunk DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
    rfl
  obtain ⟨cap, capRun, capVal⟩ := contracts.convert (core.cmp.impls.OrdU32.min zeros chunk)
  rw [core.cmp.impls.OrdU32.min_val, chunkVal] at capVal
  let places := core.cmp.impls.OrdI128.min diff cap
  have placesVal : places.val = min (limit.val - removed.val) (min (zeros.val : Int) 19) := by
    rw [core.cmp.impls.OrdI128.min_val, diffVal, capVal, Nat.cast_min, Nat.cast_ofNat]
  have hp0 : 0 ≤ places.val := by omega
  have hp19 : places.val ≤ 19 := by omega
  have hpGap : removed.val + places.val ≤ limit.val := by omega
  have hguard : removed < limit := guard
  unfold strip_decimal_trailing_zeros_loop.body trailing_zero_chunk
  simp only [core.slice.Slice.is_empty, neLen, decide_false, Std.bind_ok, Bool.false_eq_true,
    ite_false, hguard, ite_true, diffRun, indexLow, tzRun, Std.lift,
    show DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS = chunk from rfl,
    capRun, show core.cmp.impls.OrdI128.min diff cap = places from rfl]
  by_cases zp : places = 0#i128
  · have pv : places.val = 0 := by rw [zp]; rfl
    have odd : low.val % 2 ≠ 0 := by
      intro even
      have h := (tzVal 1 (by decide)).1 (Nat.dvd_of_mod_eq_zero even)
      omega
    have reduced : wordsValue w.val % 10 ≠ 0 := by rw [word]; exact low_limb_stops odd
    rw [ite_eq_left zp]
    exact (WP.spec_ok _).2 (finish (Or.inr (Or.inr reduced)) s rfl)
  rw [ite_eq_right zp]
  let k := places.val.toNat
  have kInt : (k : Int) = places.val := Int.toNat_of_nonneg hp0
  have kp : 0 < k := by
    have : places.val ≠ 0 := fun h => zp ((IScalar.eq_equiv _ _).2 h)
    omega
  have kl : k ≤ 19 := by omega
  have castVal : (IScalar.hcast .U32 places).val = k := by scalar_tac
  obtain ⟨d, power, dVal⟩ : ∃ d, DecimalNormalizeExtract.decimal_limb.small_power10
      (IScalar.hcast .U32 places) = .ok d ∧ d.val = 10 ^ k := by
    rw [← castVal]
    exact small_power10_correct _ (by omega)
  have width : w.val.length ≤ W := inv.width.trans hLW
  obtain ⟨rem, written, divRun, wrLen, divVal, remLt⟩ :=
    contracts.separate w s d present width ⟨k, kp, kl, dVal⟩ inv.room
  rw [dVal] at divVal remLt
  simp only [power, Std.bind_ok, divRun, Std.uncurry_apply_pair]
  by_cases remZero : rem = 0#u64
  · have room : w.val.length ≤ written.val.length := wrLen ▸ inv.room
    obtain ⟨pre, used, out, restore, prefixRun, trimRun, mutRun, hlen, htrim, hout⟩ :=
      trim_written_prefix contracts.trim written (Slice.len w) width room
    obtain ⟨next, addRun, addVal⟩ := checked (IScalar.add_spec (x := removed) (y := places) (by
      rw [IScalar.min_I128_eq]; omega) (by
      rw [IScalar.max_I128_eq]
      omega))
    have relation : wordsValue w.val = wordsValue out.val * 10 ^ k := by
      change wordsValue out.val = wordsValue (written.val.take w.val.length) at hout
      rw [hout]
      simpa only [remZero, show (0#u64).val = 0 from rfl, Nat.add_zero] using divVal
    simp only [ite_eq_left remZero, prefixRun.run, Std.bind_ok, trimRun, core.mem.swap, mutRun.run,
      Std.uncurry_apply_pair, addRun]
    apply (WP.spec_ok _).2
    have nextNonneg : 0 ≤ next.val := by omega
    have nextBound : next.val ≤ max limit.val 0 := by omega
    have count : next.val = removed.val + (k : Int) := by omega
    exact ⟨⟨hlen.trans inv.width, hlen, htrim, nextNonneg, nextBound,
      value_after_removal hn inv.value relation count,
      fun a b _ sameB => inv.buffers b (restore a) sameB ((mutRun.restored a).trans wrLen)⟩,
      (exact_remove_decreases relation (value_pos_of_nonempty empty inv.trimmed) kp).2⟩
  · rw [ite_eq_right remZero]
    have remPos : 0 < rem.val := by
      by_contra! h
      exact remZero ((UScalar.eq_equiv _ _).2 (by change rem.val = 0; omega))
    have small := remLt.trans_le (Nat.pow_le_pow_right (by decide) kl)
    obtain ⟨⟨tail, p⟩, remainderRun, _, tailPos, tailNonzero, tailValue⟩ :=
      checked (strip_word_trailing_zeros_correct rem remPos small)
    dsimp only at tailPos tailNonzero tailValue
    obtain ⟨pBound, divisible, reduced⟩ :=
      partial_remove divVal remLt tailValue.symm tailPos tailNonzero
    rw [remainderRun, Std.bind_ok]
    simp only [Std.uncurry_apply_pair, bne_iff_ne]
    by_cases pZero : p = 0#u32
    · have pv : p.val = 0 := by rw [pZero]; rfl
      rw [ite_eq_right (not_not_intro pZero)]
      exact (WP.spec_ok _).2 (finish (Or.inr (Or.inr (by simpa [pv] using reduced)))
        written wrLen)
    · rw [ite_eq_left pZero]
      have pPos : 0 < p.val := by
        by_contra! h
        exact pZero ((UScalar.eq_equiv _ _).2 (by change p.val = 0; omega))
      obtain ⟨d', power', dVal'⟩ : ∃ d, DecimalNormalizeExtract.decimal_limb.small_power10 p =
          .ok d ∧ d.val = 10 ^ p.val := small_power10_correct p (pBound.le.trans kl)
      obtain ⟨r', q, divRun', qLen, qVal, rBound⟩ :=
        contracts.inPlace w d' present width ⟨p.val, pPos, pBound.le.trans kl, dVal'⟩
      rw [dVal'] at qVal rBound
      have rZero : r'.val = 0 := by
        rw [qVal, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt rBound] at divisible
        exact divisible
      have rScalarZero : r' = 0#u64 := (UScalar.eq_equiv _ _).2 rZero
      rw [rZero, Nat.add_zero] at qVal
      have quotient : wordsValue q.val = wordsValue w.val / 10 ^ p.val := by
        rw [qVal, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
      obtain ⟨used, out, restore, trimRun, mutRun, hlen, htrim, hout⟩ :=
        trim_full contracts.trim q (qLen.trans_le width)
      obtain ⟨pWide, convertRun, convertVal⟩ := contracts.convert p
      obtain ⟨next, addRun, addVal⟩ :=
        checked (IScalar.add_spec (x := removed) (y := pWide) (by
          rw [IScalar.min_I128_eq]; omega) (by
          rw [IScalar.max_I128_eq]
          omega))
      simp (config := { zetaHave := true }) only [power', Std.bind_ok, divRun',
        Std.uncurry_apply_pair, rScalarZero, massert, eq_self, ite_true, trimRun, mutRun.run,
        convertRun, addRun]
      have relation : wordsValue w.val = wordsValue out.val * 10 ^ p.val := by rwa [hout]
      have nextNonneg : 0 ≤ next.val := by omega
      have nextBound : next.val ≤ max limit.val 0 := by omega
      have count : next.val = removed.val + (p.val : Int) := by omega
      exact (WP.spec_ok _).2 ⟨⟨nextNonneg, nextBound,
        value_after_removal hn inv.value relation count, htrim,
        Or.inr (Or.inr (by rwa [hout, quotient]))⟩, hlen.trans (qLen.trans_le inv.width),
        inv.buffers (restore out) written ((mutRun.restored out).trans qLen) wrLen⟩

theorem strip_decimal_trailing_zeros_correct {W : Nat} (contracts : OuterContractsFor W)
    (words scratch : Slice U64) (limit : I128)
    (trimmed : NonzeroEnd words.val) (width : words.val.length ≤ W)
    (room : words.val.length ≤ scratch.val.length) :
    ∃ out removed back,
      strip_decimal_trailing_zeros words scratch limit = .ok ((out, removed), back) ∧
      Stripped (wordsValue words.val) limit.val out.val removed.val ∧
      out.val.length ≤ words.val.length ∧ SameLengths words scratch back := by
  let start : LoopState := (fun w s => (w, s), words, scratch, 0#i128)
  have init : Invariant words scratch limit.val start :=
    ⟨le_rfl, room, trimmed, by change (0 : Int) ≤ 0; decide, by change 0 ≤ max limit.val 0; exact le_max_right ..,
      by simp [start, show (0#i128).val = 0 from rfl], fun _ _ sameA sameB => ⟨sameA, sameB⟩⟩
  have run : strip_decimal_trailing_zeros_loop start.1 words scratch limit 0#i128
      ⦃ out => Finished words scratch limit.val out ⦄ := by
    unfold strip_decimal_trailing_zeros_loop
    have bodyEq :
        (fun (f,w,s,r) => strip_decimal_trailing_zeros_loop.body limit f w s r) =
        (fun st : LoopState =>
          strip_decimal_trailing_zeros_loop.body limit st.1 st.2.1 st.2.2.1 st.2.2.2) := by
      funext ⟨f,w,s,r⟩
      rfl
    rw [bodyEq]
    refine loop.spec_decr_nat (fun st : LoopState => wordsValue st.2.1.val)
      (Invariant words scratch limit.val)
      (Finished words scratch limit.val) _ start
      ?_ init
    intro st inv
    obtain ⟨v, run, valid⟩ := checked (step_correct contracts words scratch width limit st inv)
    rw [run]
    apply (WP.spec_ok _).2
    cases v <;> exact valid
  obtain ⟨⟨out, removed, back⟩, loopRun, stripped, short, kept⟩ := checked run
  unfold strip_decimal_trailing_zeros
  change strip_decimal_trailing_zeros_loop (fun w s => (w, s))
    words scratch limit 0#i128 = _ at loopRun
  rw [loopRun, Std.bind_ok]
  exact ⟨out, removed, back, rfl, stripped, short, kept⟩

theorem strip_empty (words scratch : Slice U64) (limit : I128) (empty : words.val = []) :
    strip_decimal_trailing_zeros words scratch limit =
      .ok ((words, 0#i128), (words, scratch)) := by
  have len : words.length = 0 := by simp [Slice.length, empty]
  rw [strip_decimal_trailing_zeros, strip_decimal_trailing_zeros_loop, loop]
  simp only [strip_decimal_trailing_zeros_loop.body, core.slice.Slice.is_empty,
    len, decide_true, Std.bind_ok, ite_true, Std.uncurry_apply_pair]

#print axioms strip_decimal_trailing_zeros_correct
#print axioms strip_empty
end Feelite.TrailingZeros
