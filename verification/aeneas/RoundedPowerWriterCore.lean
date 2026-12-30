import RoundedPowerWriterBounds
import RoundedPowerWriterTop

namespace Feelite.RoundedPowerWriterModel

open Aeneas Aeneas.Std Result ControlFlow
open PowerWriter.feelite_decnum
open Feelite.RoundedPowerExtracted (limbs)
open Feelite.RoundedPowerWriterTop (Buffer ascii top_ascii_correct)
open Feelite.RoundedPowerDigitWriter (WriterResult lowDigits topDigits writerDigits Split)

noncomputable section

private abbrev base := decimal_limb.Uint256.split_decimal_blocks.BASE

private theorem base_val : base.val = 10 ^ 19 := by
  unfold base decimal_limb.Uint256.split_decimal_blocks.BASE
  decide

abbrev DivWordFn := Slice U64 → U64 → Result (U64 × Slice U64)

def BlockDivision (f : DivWordFn) : Prop :=
  ∀ input, 0 < input.val.length → input.val.length ≤ 4 →
    ∃ remainder quotient,
      f input base = .ok (remainder, quotient) ∧
      quotient.val.length = input.val.length ∧
      limbs input.val = limbs quotient.val * base.val + remainder.val ∧
      remainder.val < base.val

abbrev DivisionPremise := BlockDivision div_word.div_word_in_place

private def asciiByte (n : Nat) : U8 := U8.ofNatCore ((48 + n) % 256) (Nat.mod_lt _ (by decide))

private def blockAscii (word : U64) : List U8 :=
  (lowDigits word.val 19).reverse.map asciiByte

private theorem lowDigits_length (word width : Nat) : (lowDigits word width).length = width := by
  induction width generalizing word with
  | zero => rfl
  | succ width ih => simp [lowDigits, ih]

private theorem lowDigits_member {word width v : Nat} (h : v ∈ lowDigits word width) :
    v < 10 := by
  induction width generalizing word with
  | zero => simp [lowDigits] at h
  | succ width ih =>
    rcases List.mem_cons.mp (show v ∈ word % 10 :: lowDigits (word / 10) width from h) with h | h
    · exact h ▸ Nat.mod_lt _ (by decide)
    · exact ih h

private theorem blockAscii_length (word : U64) : (blockAscii word).length = 19 := by
  simp [blockAscii, lowDigits_length]

private theorem blockAscii_value (word : U64) : (blockAscii word).map (·.val) =
    ascii (lowDigits word.val 19) := by
  unfold blockAscii ascii
  rw [List.map_map]
  apply List.map_congr_left
  intro d hd
  have h := lowDigits_member (List.mem_reverse.mp hd)
  rw [Function.comp_apply, asciiByte, U8.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]

/-- The rejected mutable reverse iterator is expressed as a backward write of the same
19 decimal digits; the output window before and after the block stays borrowed. -/
private def writeBlock (out : Buffer) (first : Usize) (word : U64) :
    Result (Usize × Buffer) := do
  let start ← first - 19#usize
  ok (start, out.setSlice! start.val (blockAscii word))

private def splitBody
    (words : Uint256) (used : Usize) (first : Usize) (out : Buffer) :
    Result (ControlFlow (Uint256 × Usize × Usize × Buffer) (U64 × Usize × Buffer)) := do
  let head ← Array.index_usize words 0#usize
  if used.val > 1 ∨ head.val ≥ base.val then
    let active ← core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U64))
      words { «end» := used }
    let qr ← div_word.div_word_in_place active.1 base
    let written ← writeBlock out first qr.1
    let words' := active.2 qr.2
    let prefSlice ← core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U64))
      words' { «end» := used }
    let used' ← payload.integer_words prefSlice
    ok (.cont (words', used', written.1, written.2))
  else
    ok (.done (head, first, out))

def splitModel (words : Uint256) (used : Usize) (first : Usize) (out : Buffer) :
    Result (U64 × Usize × Buffer) :=
  loop (fun (w, u, i, a) => splitBody w u i a) (words, used, first, out)


private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem limbs_append (left right : List U64) :
    limbs (left ++ right) = limbs left + 2 ^ (64 * left.length) * limbs right := by
  induction left with
  | nil => simp [limbs]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    change x.val + 2 ^ 64 * limbs (xs ++ right) =
      x.val + 2 ^ 64 * limbs xs + 2 ^ (64 * (xs.length + 1)) * limbs right
    rw [ih, Nat.mul_add 64, pow_add]
    ring

private theorem limbs_limit (words : List U64) : limbs words < (2 ^ 64 : Nat) ^ words.length := by
  induction words with
  | nil => decide
  | cons w ws ih =>
    rw [List.length_cons, pow_succ']
    change w.val + 2 ^ 64 * limbs ws < 2 ^ 64 * (2 ^ 64 : Nat) ^ ws.length
    have hw : w.val < 2 ^ 64 := U64.lt_succ_max w
    calc
      _ < 2 ^ 64 + 2 ^ 64 * limbs ws := Nat.add_lt_add_right hw _
      _ = 2 ^ 64 * (limbs ws + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

private theorem used_append_zero (left right : List U64) (zero : limbs right = 0) :
    RoundedPowerWriterTrim.usedWords (left ++ right) = RoundedPowerWriterTrim.usedWords left := by
  induction left with
  | nil => exact (RoundedPowerWriterTrim.used_zero right).mpr zero
  | cons w ws ih => rw [List.cons_append, RoundedPowerWriterTrim.usedWords,
      RoundedPowerWriterTrim.usedWords, ih]

private def blocksDigits : List Nat → List Nat
  | [] => []
  | r :: rs => lowDigits r 19 ++ blocksDigits rs

private theorem blocksDigits_length (bs : List Nat) : (blocksDigits bs).length = 19 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [blocksDigits, List.length_append, lowDigits_length, ih, List.length_cons]
    omega

private theorem writerDigits_append (top : Nat) (blocks : List Nat) :
    writerDigits top blocks = blocksDigits blocks ++ topDigits top := by
  induction blocks with
  | nil => rfl
  | cons r rs ih => simp [writerDigits, blocksDigits, ih, List.append_assoc]

private theorem split_space {n cursor : Nat} (hspace : n < 10 ^ cursor)
    (large : 10 ^ 19 ≤ n) :
    19 < cursor := by
  by_contra h
  have le := Nat.pow_le_pow_right (by decide : 0 < 10) (show cursor ≤ 19 by omega)
  omega

private theorem divide_space {n q cursor : Nat} (hspace : n < 10 ^ cursor)
    (large : 10 ^ 19 ≤ n) (hq : q * 10 ^ 19 ≤ n) :
    q < 10 ^ (cursor - 19) := by
  have room := split_space hspace large
  by_contra h
  have hh := Nat.mul_le_mul_right (10 ^ 19) (show 10 ^ (cursor - 19) ≤ q by omega)
  rw [← pow_add, show cursor - 19 + 19 = cursor by omega] at hh
  omega

private theorem writeBlock_correct (out : Buffer) (first : Usize) (word : U64)
    (hl : 19 ≤ first.val) (hu : first.val ≤ 78) :
    ∃ start updated, writeBlock out first word = .ok (start, updated) ∧
      start.val + 19 = first.val ∧
      updated.val.take start.val = out.val.take start.val ∧
      (updated.val.drop start.val).map (·.val) =
        ascii (lowDigits word.val 19) ++ (out.val.drop first.val).map (·.val) := by
  obtain ⟨start, hstart, hs, _⟩ := checked
    (Usize.sub_spec (x := first) (y := 19#usize) (by scalar_tac))
  change start.val = first.val - 19 at hs
  unfold writeBlock
  rw [hstart, Std.bind_ok]
  have hsum : start.val + 19 = first.val := by omega
  have hset : (out.setSlice! start.val (blockAscii word)).val =
      out.val.take start.val ++ blockAscii word ++ out.val.drop first.val := by
    rw [Array.setSlice!_val]
    unfold List.setSlice!
    rw [blockAscii_length, out.property]
    change out.val.take start.val ++ (blockAscii word).take (min 19 (78 - start.val)) ++
      out.val.drop (start.val + min 19 (78 - start.val)) = _
    rw [min_eq_left (by omega), hsum, ← blockAscii_length word, List.take_length]
  have htake : (out.val.take start.val).length = start.val := by
    rw [List.length_take, out.property]
    change min start.val 78 = start.val
    omega
  refine ⟨_, _, rfl, hsum, ?_, ?_⟩
  · rw [hset, List.append_assoc]
    simpa only [htake] using (List.take_left
      (l₁ := out.val.take start.val) (l₂ := blockAscii word ++ out.val.drop first.val))
  · have hdrop := List.drop_left
      (l₁ := out.val.take start.val) (l₂ := blockAscii word ++ out.val.drop first.val)
    rw [htake] at hdrop
    rw [hset, List.append_assoc, hdrop, List.map_append, blockAscii_value]

/-- Rust `fixed_decimal_coefficient::coefficient_into_decimal` and
`Uint256::split_decimal_blocks`. The missing mutable callback result is threaded as
`first,out` through just the split loop; the rejected reverse block write uses `writeBlock`.
The word count, word division, and final digit loop are the extracted declarations.
This model does not prove correspondence to the Rust body. -/
def coefficientIntoDecimalModel (words : Uint256) (out : Buffer) :
    Result (Usize × Buffer) := do
  let used ← payload.integer_words words.to_slice
  let (top, first, partBuf) ← splitModel words used 78#usize out
  fixed_decimal_coefficient.coefficient_into_decimal_loop partBuf first top

def ProviderCorrespondence : Prop :=
  ∀ words out result, coefficientIntoDecimalModel words out = .ok result →
    PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal words out = .ok result


private theorem split_unfold (words : Uint256) (used first : Usize) (out : Buffer) :
    splitModel words used first out =
      Std.bind (splitBody words used first out) (fun r =>
        match r with
        | .done result => .ok result
        | .cont (words', used', first', out') => splitModel words' used' first' out') := by
  conv => lhs; unfold splitModel; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with (⟨a,b,c,d⟩|v) <;> rfl

open Feelite.RoundedPowerWriterTrim (usedWords used_bound trim_value trimmed_tail_zero integer_words_correct)
open Feelite.RoundedPowerWriterBounds (split_guard top_digits_width)

private theorem split_correct (trim : Feelite.RoundedPowerWriterTrim.StdContracts)
    (divide : DivisionPremise) (words : Uint256) (used first : Usize) (out : Buffer)
    (hu : used.val = usedWords words.val) (hp : 0 < first.val) (hf : first.val ≤ 78)
    (hn : limbs words.val < 10 ^ first.val) :
    ∃ top cursor updated blocks,
      splitModel words used first out = .ok (top, cursor, updated) ∧
      Split (limbs words.val) blocks top.val ∧
      cursor.val + 19 * blocks.length = first.val ∧
      0 < cursor.val ∧ top.val < 10 ^ cursor.val ∧
      updated.val.take cursor.val = out.val.take cursor.val ∧
      (updated.val.drop cursor.val).map (·.val) =
        ascii (blocksDigits blocks) ++ (out.val.drop first.val).map (·.val) := by
  have hlength : words.val.length = 4 := words.property
  have hnonempty : 0 < words.val.length := by omega
  have hused := used_bound words.val
  rw [← hu, hlength] at hused
  let head := words.val[0]
  have hhead : Array.index_usize words 0#usize = .ok head := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem]
    rfl
  rw [split_unfold]
  unfold splitBody
  rw [hhead, Std.bind_ok]
  have guard : (1 < used.val ∨ base.val ≤ head.val) ↔ 10 ^ 19 ≤ limbs words.val := by
    rw [hu, base_val]
    exact split_guard words.val hnonempty
  by_cases large : 10 ^ 19 ≤ limbs words.val
  · rw [ite_eq_left (guard.mpr large)]
    have usedPos : 0 < used.val := by
      by_contra bad
      have bz : usedWords words.val = 0 := by omega
      have := (Feelite.RoundedPowerWriterTrim.used_zero _).mp bz
      omega
    obtain ⟨⟨active, back⟩, hactive, activeView, activeLen, hback⟩ := checked
      (Array.index_mut_SliceIndexRangeToUsizeSlice words { «end» := used } (by scalar_tac))
    have hactiveLen : active.val.length = used.val := by simpa [Slice.length] using activeLen
    have hactiveVal : limbs active.val = limbs words.val := by
      rw [activeView, List.slice_zero_j, hu, trim_value]
    obtain ⟨r, q, hqrun, hqLen, hqVal, hrSmall⟩ := divide active
      (by omega) (by omega)
    rw [hactiveVal] at hqVal
    rw [base_val] at hqVal hrSmall
    let words' := back q
    have hqLen' : q.val.length = used.val := by omega
    have hfull : words'.val = q.val ++ words.val.drop used.val := by
      unfold words'
      rw [hback, List.setSlice!]
      simp only [List.take_zero, Nat.sub_zero, List.nil_append, Nat.zero_add, hlength, hqLen']
      rw [min_eq_left hused, ← hqLen', List.take_length]
    have hval : limbs words'.val = limbs q.val := by
      rw [hfull, limbs_append, hu, trimmed_tail_zero]
      simp
    have hprefix := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := used } words'.to_slice (by scalar_tac)
    obtain ⟨prefSlice, hprefixRun, hpref, _⟩ := checked hprefix
    simp only [Array.val_to_slice, List.slice_zero_j] at hpref
    have hprefQ : prefSlice.val = q.val := by
      rw [hpref, hfull]
      simpa only [hqLen'] using
        (List.take_left (l₁ := q.val) (l₂ := words.val.drop used.val))
    obtain ⟨u', hu'run, hu'v⟩ := integer_words_correct trim prefSlice
    have hu' : u'.val = usedWords words'.val := by
      rw [hu'v, hprefQ, hfull, used_append_zero q.val (words.val.drop used.val) (by rw [hu, trimmed_tail_zero])]
    have room := split_space hn large
    obtain ⟨start, partBuf, hb, hsum, hpre, hsuf⟩ :=
      writeBlock_correct out first r (by omega) hf
    have hnew : limbs words'.val < 10 ^ start.val := by
      rw [hval, show start.val = first.val - 19 by omega]
      exact divide_space hn large (by omega)
    have hsmall : limbs words'.val < limbs words.val := by rw [hval]; omega
    obtain ⟨top, i, update, bs, hrec, hsplit, hlen, hip, htop, hre, hrest⟩ :=
      split_correct trim divide words' u' start partBuf hu' (by omega) (by omega) hnew
    simp only [Std.bind_assoc, hactive, Std.bind_ok]
    simp only [hqrun, Std.bind_ok]
    simp only [hb, Std.bind_ok]
    rw [Array.index_SliceIndexRangeToUsizeSlice]
    change ∃ top cursor updated blocks,
      (Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index
        { «end» := used } words'.to_slice) _) = .ok (top,cursor,updated) ∧ _
    simp only [hprefixRun, hu'run, Std.bind_ok]
    change ∃ top cursor updated blocks,
      splitModel words' u' start partBuf = .ok (top,cursor,updated) ∧ _
    rw [hval] at hsplit
    refine ⟨top, i, update, r.val :: bs, hrec,
      Split.step large hqVal hrSmall hsplit, ?_, hip, htop, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [hre]
      have hi : i.val ≤ start.val := by omega
      simpa only [List.take_take, Nat.min_eq_left hi] using congrArg (List.take i.val) hpre
    · rw [hrest, hsuf, blocksDigits]
      simp [ascii, List.reverse_append, List.map_append, List.append_assoc]
  · rw [ite_eq_right (fun h => large (guard.mp h)), Std.bind_ok]
    have vn : limbs words.val = head.val := by
      have husedSmall : used.val ≤ 1 := by
        by_contra bad
        exact large (guard.mp (.inl (by omega)))
      by_cases hu0 : used.val = 0
      · have hz := (Feelite.RoundedPowerWriterTrim.used_zero words.val).mp (hu.symm.trans hu0)
        have hw : limbs words.val = head.val + 2 ^ 64 * limbs (words.val.drop 1) := by
          conv => lhs; rw [← List.take_append_drop 1 words.val]
          rw [limbs_append]
          simp [List.take_one, List.head?_eq_getElem?, head, limbs]
        omega
      · have hu1 : used.val = 1 := by omega
        calc
          limbs words.val = limbs (words.val.take 1) := by
            simpa only [← hu, hu1] using (trim_value words.val).symm
          _ = head.val := by simp [List.take_one, List.head?_eq_getElem?, head, limbs]
    refine ⟨head, first, out, [], rfl, vn.symm ▸ Split.done head.val, by simp, hp,
      by omega, rfl, rfl⟩
termination_by limbs words.val
decreasing_by exact hsmall

theorem coefficient_writer_result (trim : Feelite.RoundedPowerWriterTrim.StdContracts)
    (divide : DivisionPremise) : WriterResult coefficientIntoDecimalModel := by
  intro words out
  obtain ⟨used, hs, hu⟩ := integer_words_correct trim words.to_slice
  simp only [Array.val_to_slice] at hu
  have fits : limbs words.val < 10 ^ 78 := by
    have h := limbs_limit words.val
    rw [words.property] at h
    exact h.trans (by decide)
  obtain ⟨top, i, partBuf, bs, hsplit, hrel, hlen, hi, htop, hprefix, hsuffix⟩ :=
    split_correct trim divide words used 78#usize out hu (by decide) (by decide) fits
  change i.val + 19 * bs.length = 78 at hlen
  have width := top_digits_width hi htop
  obtain ⟨first, updated, hfinal, hcut, hpre, hsuf⟩ :=
    top_ascii_correct partBuf i top width (by omega)
  unfold coefficientIntoDecimalModel
  rw [hs, Std.bind_ok, hsplit, Std.bind_ok]
  refine ⟨first, updated, bs, top.val, hfinal, hrel, ?_, ?_, ?_⟩
  · rw [writerDigits_append, List.length_append]
    rw [blocksDigits_length]
    omega
  · rw [hpre]
    have hfi : first.val ≤ i.val := by omega
    simpa only [List.take_take, Nat.min_eq_left hfi] using congrArg (List.take first.val) hprefix
  · rw [hsuf, hsuffix, writerDigits_append]
    simp [ascii, List.reverse_append, List.map_append]


theorem correspondence_writer_result
    (trim : Feelite.RoundedPowerWriterTrim.StdContracts) (divide : DivisionPremise)
    (provider : ProviderCorrespondence) :
    WriterResult PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal := by
  intro words out
  obtain ⟨first, updated, blocks, top, run, rest⟩ :=
    coefficient_writer_result trim divide words out
  exact ⟨first, updated, blocks, top, provider words out (first, updated) run, rest⟩

#print axioms coefficient_writer_result
#print axioms correspondence_writer_result

end

end Feelite.RoundedPowerWriterModel
