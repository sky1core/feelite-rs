import RoundedPowerWriterCore
import WordDivisionTraversal
import Batteries.Tactic.OpenPrivate

namespace Feelite.BlockWriter

open Aeneas Aeneas.Std Result ControlFlow
open PowerWriter.feelite_decnum
open fixed_decimal_coefficient.coefficient_into_decimal.closure.Insts.CoreOpsFunctionFnMutTupleU64Tuple
  (call_mut call_mut_loop)
open RoundedPowerWriterTop (Buffer)
open RoundedPowerDigitWriter (lowDigits)
open RoundedPowerWriterModel
open private checked asciiByte blockAscii writeBlock splitBody split_unfold base from RoundedPowerWriterCore
open private update from WordDivisionTraversal

private abbrev Iter := ReverseWrite.Cursor U8

theorem digit (word : U64) :
    ∃ r q : U64, word % 10#u64 = Result.ok r ∧ word / 10#u64 = Result.ok q ∧
      q.val = word.val / 10 ∧
      48#u8 + UScalar.cast .U8 r = Result.ok (asciiByte (word.val % 10)) := by
  obtain ⟨r, hr, hrv⟩ := checked (U64.rem_spec (x := word) (y := 10#u64) (by decide))
  obtain ⟨q, hq, hqv⟩ := checked (U64.div_spec (x := word) (y := 10#u64) (by decide))
  change r.val = word.val % 10 at hrv
  let b := UScalar.cast .U8 r
  have hb : b.val = r.val := by
    unfold b
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    change r.val < 256
    omega
  obtain ⟨c, hc, hcv⟩ := checked (U8.add_spec (x := 48#u8) (y := b) (by scalar_tac))
  change c.val = 48 + b.val at hcv
  refine ⟨r, q, hr, hq, hqv, hc.trans ?_⟩
  congr 1
  apply UScalar.eq_of_val_eq
  rw [asciiByte, U8.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem call_unfold (it : Iter) (back : Iter → Iter) (word : U64) :
    call_mut_loop it back word =
      Std.bind (call_mut_loop.body it back word) (fun r =>
        match r with
        | .done value => .ok value
        | .cont (next, f, q) => call_mut_loop next f q) := by
  conv => lhs; unfold call_mut_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with (⟨a,b,c⟩|v) <;> rfl

theorem walk (a : Slice U8) (low high written : List U8) (back : Iter → Iter) (word : U64)
    (source : a.val = low ++ high)
    (restore : ∀ (z : Iter) (tail : List U8), z.slice.val = tail ++ high →
      (back z).slice.val = tail ++ written) :
    ∃ t, call_mut_loop ⟨a, high.length⟩ back word = .ok t ∧
      t.slice.val = (lowDigits word.val low.length).reverse.map asciiByte ++ written := by
  induction low using List.reverseRecOn generalizing high written back word with
  | nil =>
    simp only [List.nil_append] at source
    subst high
    refine ⟨back ⟨a, a.val.length⟩, ?_, ?_⟩
    · rw [call_unfold]
      simp only [Std.uncurry_apply_pair, call_mut_loop.body, WordDivisionTraversal.stop, Std.bind_ok]
    · exact restore ⟨a, a.val.length⟩ [] rfl
  | append_singleton low w ih =>
    simp only [List.append_assoc, List.singleton_append] at source
    obtain ⟨r, q, hr, hq, hqv, hc⟩ := digit word
    let d := asciiByte (word.val % 10)
    let back' := fun z => back (update high.length z (some d))
    have restore' (z : Iter) (tail : List U8) (eq : z.slice.val = tail ++ w :: high) :
        (back' z).slice.val = tail ++ d :: written := by
      have keep : (update high.length z (some d)).slice.val = (tail ++ [d]) ++ high := by
        rw [WordDivisionTraversal.write z tail high w d eq, List.append_assoc, List.singleton_append]
      simpa only [List.append_assoc, List.singleton_append] using restore _ _ keep
    obtain ⟨t, go, done⟩ := ih (w :: high) (d :: written) back' q source restore'
    refine ⟨t, ?_, ?_⟩
    · rw [call_unfold]
      simp only [Std.uncurry_apply_pair, call_mut_loop.body, WordDivisionTraversal.step a low high w source,
        Std.bind_ok, Std.lift, hr, hq, hc]
      exact go
    · rw [done, hqv]
      simp only [List.length_append, List.length_singleton, lowDigits, List.reverse_cons,
        List.map_append, List.map_singleton, List.append_assoc, List.singleton_append, d]

private theorem bind_result {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Std.bind x k = .ok y) : ∃ v, x = .ok v ∧ k v = .ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at h
  | div => simp only [Std.bind_div, div_not_ok] at h

theorem block (out : Buffer) (first : Usize) (word : U64) (start : Usize) (updated : Buffer)
    (le : first.val ≤ 78) (run : writeBlock out first word = .ok (start, updated)) :
    write_block (first, out) word = .ok ((), start, updated) ∧ start.val + 19 = first.val := by
  unfold writeBlock at run
  obtain ⟨i, sub, result⟩ := bind_result run
  have enough : 19 ≤ first.val := by
    by_contra! lt
    change UScalar.sub first 19#usize = .ok i at sub
    rw [UScalar.sub, ite_eq_left (show first.val < (19#usize).val from lt)] at sub
    simp only [fail_not_ok] at sub
  obtain ⟨j, diff, hv, _⟩ := checked (Usize.sub_spec (x := first) (y := 19#usize) enough)
  rw [sub] at diff
  rw [Result.ok.injEq] at diff
  subst j
  change i.val = first.val - 19 at hv
  rw [Result.ok.injEq] at result
  cases result
  have width : first.val - start.val = 19 := by omega
  have before : start ≤ first := by scalar_tac
  have cap : first ≤ 78#usize := le
  obtain ⟨⟨s, put⟩, idx, _, size, store⟩ := checked
    (Array.index_mut_SliceIndexRangeUsizeSlice.step out { start := start, «end» := first } before cap)
  have len : s.val.length = 19 := size.trans width
  obtain ⟨t, go, bytes⟩ := walk s s.val [] [] (fun z => z) word (by simp) (fun _ _ eq => eq)
  change call_mut_loop ⟨s, 0⟩ (fun z => z) word = .ok t at go
  rw [len, List.append_nil] at bytes
  have finish : put t.slice = out.setSlice! start.val (blockAscii word) := by
    apply Aeneas.Std.Array.ext
    rw [store, bytes, Array.setSlice!_val]
    rfl
  refine ⟨?_, by omega⟩
  simp only [write_block, call_mut, sub, Std.bind_ok, idx, core.slice.Slice.iter_mut,
    Std.uncurry_apply_pair, go, finish]
  rfl

open decimal_limb.Uint256 (split_decimal_blocks_loop)

theorem step (words : Uint256) (used first : Usize) (out : Buffer)
    (t : ControlFlow (Uint256 × Usize × Usize × Buffer) (U64 × Usize × Buffer))
    (le : first.val ≤ 78) (run : splitBody words used first out = .ok t) :
    match t with
    | .done (top, i, updated) =>
      split_decimal_blocks_loop.body block_callback (first, out) words used =
        .ok (.done ((i, updated), words)) ∧ Array.index_usize words 0#usize = .ok top
    | .cont (next, n, i, updated) =>
      split_decimal_blocks_loop.body block_callback (first, out) words used =
        .ok (.cont ((i, updated), next, n)) ∧ i.val + 19 = first.val := by
  unfold splitBody at run
  obtain ⟨head, idx, rest⟩ := bind_result run
  by_cases more : used.val > 1 ∨ head.val ≥ base.val
  · rw [ite_eq_left more] at rest
    obtain ⟨⟨s, put⟩, sl, rest⟩ := bind_result rest
    obtain ⟨⟨word, q⟩, div, rest⟩ := bind_result rest
    obtain ⟨⟨i, updated⟩, write, rest⟩ := bind_result rest
    obtain ⟨pref, read, rest⟩ := bind_result rest
    obtain ⟨n, count, rest⟩ := bind_result rest
    obtain ⟨call, width⟩ := block out first word i updated le write
    rw [Result.ok.injEq] at rest
    subst t
    refine ⟨?_, width⟩
    have cb : block_callback.call_mut (first, out) word = .ok ((), i, updated) := call
    unfold base at div
    unfold split_decimal_blocks_loop.body
    by_cases many : used > 1#usize
    · rw [ite_eq_left many]
      simp only [sl, Std.bind_ok, Std.uncurry_apply_pair, div, cb, read, count]
      rfl
    · have large : head ≥ decimal_limb.Uint256.split_decimal_blocks.BASE := more.resolve_left many
      rw [ite_eq_right many, idx, Std.bind_ok, ite_eq_left large]
      simp only [sl, Std.bind_ok, Std.uncurry_apply_pair, div, cb, read, count]
      rfl
  · rw [ite_eq_right more, Result.ok.injEq] at rest
    subst t
    refine ⟨?_, idx⟩
    have one : ¬ used > 1#usize := fun h => more (.inl h)
    have small : ¬ head ≥ decimal_limb.Uint256.split_decimal_blocks.BASE := fun h => more (.inr h)
    unfold split_decimal_blocks_loop.body
    rw [ite_eq_right one, idx, Std.bind_ok, ite_eq_right small]

private theorem split_loop_unfold (first : Usize) (out : Buffer) (words : Uint256) (used : Usize) :
    split_decimal_blocks_loop block_callback (first, out) words used =
      Std.bind (split_decimal_blocks_loop.body block_callback (first, out) words used) (fun r =>
        match r with
        | .done result => .ok result
        | .cont (block, next, n) => split_decimal_blocks_loop block_callback block next n) := by
  conv => lhs; unfold split_decimal_blocks_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with (⟨a,b,c⟩|v) <;> rfl

theorem split (words : Uint256) (used first : Usize) (out : Buffer)
    (top : U64) (i : Usize) (updated : Buffer) (le : first.val ≤ 78)
    (run : splitModel words used first out = .ok (top, i, updated)) :
    ∃ result, split_decimal_blocks_loop block_callback (first, out) words used =
      .ok ((i, updated), result) ∧ Array.index_usize result 0#usize = .ok top := by
  rw [split_unfold] at run
  obtain ⟨t, body, rest⟩ := bind_result run
  have next := step words used first out t le body
  rw [split_loop_unfold]
  rcases t with (⟨ws,n,index,partBuf⟩|⟨head,last,buf⟩)
  · obtain ⟨go, width⟩ := next
    rw [go, Std.bind_ok]
    exact split ws n index partBuf top i updated (by omega) rest
  · obtain ⟨go, idx⟩ := next
    change Result.ok (head,last,buf) = .ok (top,i,updated) at rest
    rw [Result.ok.injEq] at rest
    cases rest
    rw [go, Std.bind_ok]
    exact ⟨words, rfl, idx⟩
termination_by first.val
decreasing_by omega

theorem provider : ProviderCorrespondence := by
  intro words out result run
  unfold coefficientIntoDecimalModel at run
  obtain ⟨used, count, rest⟩ := bind_result run
  obtain ⟨⟨top, i, partBuf⟩, model, finish⟩ := bind_result rest
  obtain ⟨last, go, idx⟩ := split words used 78#usize out top i partBuf (by decide) model
  have size : out.to_slice.len = 78#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Array.length_to_slice]
  unfold PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal
    fixed_decimal_coefficient.coefficient_into_decimal decimal_limb.Uint256.split_decimal_blocks
  simp only [Std.lift, Std.bind_ok, size, count, go]
  change Std.bind (Std.bind (Array.index_usize last 0#usize) (fun h => ok (h, i, partBuf)))
    (fun v => fixed_decimal_coefficient.coefficient_into_decimal_loop v.2.2 v.2.1 v.1) = .ok result
  rw [idx, Std.bind_ok, Std.bind_ok]
  exact finish

end Feelite.BlockWriter

#print axioms Feelite.BlockWriter.digit
#print axioms Feelite.BlockWriter.walk
#print axioms Feelite.BlockWriter.block
#print axioms Feelite.BlockWriter.step
#print axioms Feelite.BlockWriter.split
#print axioms Feelite.BlockWriter.provider
