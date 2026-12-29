import SeparateTraversal

namespace Feelite.FixedLimbDivision

open Aeneas Aeneas.Std Result
open WordDivisionModel (wordsValue)
open private checked from WordDivisionModel
open private value_append_zero from SeparateTraversal

abbrev Divisor := Array U64 4#usize

private def divideMulti {w : Usize} (cmpMag : Divisor → Divisor → Result I8)
    (restore : Result (Array U64 w × Divisor))
    (n : Array U64 w) (d : Divisor) (count : Usize) : Result (Array U64 w × Divisor) := do
  let q := Array.repeat w 0#u64
  let zero := Array.repeat 4#usize 0#u64
  let restored := do
    let (quotient, remainder) ← restore
    ok (quotient, remainder)
  if count <= 4#usize then
    let (dst, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨count⟩
    let src ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨count⟩
    let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 dst src
    let padded := back copied
    let order ← cmpMag padded d
    if order < 0#i8 then ok (q, padded)
    else restored
  else restored

def divide {w : Usize} (integerWords : Slice U64 → Result Usize)
    (cmpMag : Divisor → Divisor → Result I8)
    (restore : Array U64 w → Divisor → Result (Array U64 w × Divisor))
    (n : Array U64 w) (d : Divisor) : Result (Array U64 w × Divisor) := do
  let q := Array.repeat w 0#u64
  let zero := Array.repeat 4#usize 0#u64
  let count ← integerWords n.to_slice
  let multi := divideMulti cmpMag (restore n d) n d count
  let high₁ ← Array.index_usize d 1#usize
  match high₁ with
  | 0#uscalar =>
    let high₂ ← Array.index_usize d 2#usize
    match high₂ with
    | 0#uscalar =>
      let high₃ ← Array.index_usize d 3#usize
      match high₃ with
      | 0#uscalar =>
        let word ← Array.index_usize d 0#usize
        let src ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨count⟩
        let (dst, back) ← lift (Array.to_slice_mut q)
        let (rem, out) ← SeparateDivision.div_word src word dst
        let r ← Array.update zero 0#usize rem
        ok (back out, r)
      | _ => multi
    | _ => multi
  | _ => multi

theorem correct {w : Usize} (n : Array U64 w) (d : Divisor)
    {integerWords : Slice U64 → Result Usize} {cmpMag : Divisor → Divisor → Result I8}
    {restore : Array U64 w → Divisor → Result (Array U64 w × Divisor)}
    {P : Array U64 w → Divisor → Prop} (hd : 0 < wordsValue d.val)
    {count : Usize} (hc : integerWords n.to_slice = .ok count)
    (fits : count.val ≤ n.val.length)
    (trim : wordsValue (n.val.take count.val) = wordsValue n.val)
    (cmpCorrect : ∀ a, ∃ o, cmpMag a d = .ok o ∧ (o.val < 0 ↔ wordsValue a.val < wordsValue d.val))
    (restoring : restore n d ⦃ out => P out.1 out.2 ⦄)
    (euclidean : ∀ q r, wordsValue r.val < wordsValue d.val →
      wordsValue n.val = wordsValue q.val * wordsValue d.val + wordsValue r.val → P q r) :
    ∃ q r, divide integerWords cmpMag restore n d = .ok (q, r) ∧ P q r := by
  have restored : ∃ q r, (do
      let (quotient, remainder) ← restore n d
      ok (quotient, remainder)) = .ok (q, r) ∧ P q r := by
    obtain ⟨⟨q, r⟩, run, post⟩ := checked restoring
    exact ⟨q, r, by simp only [run, Std.bind_tc_eq, Std.bind_ok], post⟩
  let zero := Array.repeat 4#usize 0#u64
  have multi : ∃ q r, divideMulti cmpMag (restore n d) n d count = .ok (q, r) ∧ P q r := by
    unfold divideMulti
    by_cases smallCount : count ≤ 4#usize
    · rw [ite_eq_left smallCount]
      obtain ⟨⟨dst, back⟩, dstRun, _, dstLen, writeback⟩ :=
        checked (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          ⟨count⟩ zero.to_slice smallCount)
      obtain ⟨src, srcRun, srcVal, _⟩ := checked
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨count⟩ n.to_slice (by simpa [Slice.length, Array.to_slice] using fits))
      have take : src.val = n.val.take count.val := by simpa [List.slice, Array.to_slice] using srcVal
      have srcLen : src.val.length = count.val := by rw [take, List.length_take, Nat.min_eq_left fits]
      obtain ⟨copied, copyRun, copyVal⟩ := checked
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 dst src
          (by change dst.length = src.length; rw [dstLen]; exact srcLen.symm))
      subst copied
      let padded := Array.from_slice zero (back src)
      have prefixVal : wordsValue padded.val = wordsValue n.val := by
        have written := writeback src
        simp only [zero, Array.to_slice, Slice.from_val, Array.repeat_val] at written
        have len : (back src).val.length = (4#usize).val := by simp [written, List.length_setSlice!]
        change wordsValue (Array.from_slice zero (back src)).val = _
        rw [Array.from_slice_val _ _ len, written, List.setSlice!,
          Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append,
          min_eq_left (by simpa [srcLen] using smallCount)]
        rw [List.take_length, List.drop_replicate, value_append_zero, take, trim]
      obtain ⟨o, cmpRun, cmpVal⟩ := cmpCorrect padded
      have dstRun' : core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨count⟩ =
            .ok (dst, Array.from_slice zero ∘ back) := by
        unfold core.array.Array.index_mut
        change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨count⟩ zero.to_slice)
          _ = _
        rw [dstRun, Std.bind_ok]
        rfl
      have srcRun' : core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨count⟩ = .ok src := srcRun
      rw [show Array.repeat 4#usize 0#u64 = zero from rfl, dstRun', Std.bind_ok]
      change ∃ q r, Std.bind (core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨count⟩) _ = .ok (q, r) ∧ P q r
      rw [srcRun', Std.bind_ok, copyRun, Std.bind_ok]
      change ∃ q r, Std.bind (cmpMag padded d) _ = .ok (q, r) ∧ P q r
      rw [cmpRun, Std.bind_ok]
      by_cases smaller : o < 0#i8
      · rw [ite_eq_left smaller]
        have zeroVal : wordsValue (Array.repeat w 0#u64).val = 0 := by
          rw [Array.repeat_val]
          exact value_append_zero [] w.val
        exact ⟨_, padded, rfl, euclidean _ _ (cmpVal.mp smaller)
          (by rw [zeroVal, Nat.zero_mul, Nat.zero_add, prefixVal])⟩
      · rw [ite_eq_right smaller]
        exact restored
    · rw [ite_eq_right smallCount]
      exact restored
  obtain ⟨w1, h1, v1⟩ := checked (Array.index_usize_spec d 1#usize (by scalar_tac))
  obtain ⟨w2, h2, v2⟩ := checked (Array.index_usize_spec d 2#usize (by scalar_tac))
  obtain ⟨w3, h3, v3⟩ := checked (Array.index_usize_spec d 3#usize (by scalar_tac))
  unfold divide
  simp only [hc, h1, Std.bind_ok]
  split
  next z1 =>
    rw [h2, Std.bind_ok]
    split
    next z2 =>
      rw [h3, Std.bind_ok]
      split
      next z3 =>
        obtain ⟨word, wordRun, wordVal⟩ := checked (Array.index_usize_spec d 0#usize (by scalar_tac))
        rw [wordRun, Std.bind_ok]
        have shape : d.val = [word, 0#u64, 0#u64, 0#u64] := by
          have fourWords (xs : List U64) (len : xs.length = 4) :
              ∃ a b c e, xs = [a, b, c, e] := by
            obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, fs⟩⟩⟩⟩⟩ := xs
            all_goals simp_all
          obtain ⟨a, b, c, e, words⟩ := fourWords d.val d.property
          simp only [words] at v1 v2 v3 wordVal
          rw [words]
          change 0#u64 = b at v1
          change 0#u64 = c at v2
          change 0#u64 = e at v3
          change word = a at wordVal
          rw [← wordVal, ← v1, ← v2, ← v3]
        have divisorVal : wordsValue d.val = word.val := by simp [shape, wordsValue]
        obtain ⟨q, r, run, eq, small⟩ :=
          SeparateTraversal.dividePrefix n count word fits trim (divisorVal ▸ hd)
        exact ⟨q, r, run, euclidean q r (divisorVal.symm ▸ small) (divisorVal.symm ▸ eq)⟩
      next => exact multi
    next => exact multi
  next => exact multi

end Feelite.FixedLimbDivision
