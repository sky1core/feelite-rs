import WidthSpelling

namespace Feelite.NumericWidth

open Aeneas Aeneas.Std
open ArithmeticLiteral (written Numerals Token)
open WidthExtract.«syntax».token (numeric_width)
open NumberInputs (checked)

noncomputable section

theorem short (xs : List U8) (h : xs.length < 2) : fraction xs = [] := by
  match xs with
  | [] => rfl
  | [_] => simp [fraction, whole]
  | _ :: _ :: _ => simp at h

theorem pair (xs : List U8) (h : 2 ≤ xs.length) :
    xs = xs[0] :: xs[1] :: xs.drop 2 := by
  match xs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => rfl

theorem matched (lib : Counting) (bytes : Slice U8) :
    ∃ n, numeric_width bytes = .ok n ∧ n.val = (spelling bytes.val).length := by
  obtain ⟨w, ok, k⟩ := scanned lib bytes
  have h : w.val ≤ bytes.val.length := k.trans_le (List.takeWhile_prefix ascii).length_le
  obtain ⟨s, idx, tail, size⟩ := checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨w⟩ bytes h)
  change s.val = bytes.val.drop w.val at tail
  change s.val.length = bytes.val.length - w.val at size
  have rest : remaining bytes.val = s.val := by rw [remaining, ← k, tail]
  unfold scan at ok
  simp only [numeric_width, ok, Std.bind_ok, Slice.index_SliceIndexRangeFromUsizeSliceInst,
    idx, spelling, rest]
  have hs : s.len.val = s.val.length := Slice.len_val s
  split
  next room =>
    change 2 ≤ s.len.val at room
    have enough := room.trans hs.le
    obtain ⟨a, ha, ea⟩ := checked (Slice.index_usize_spec s 0#usize
      (by change 0 < s.val.length; omega))
    obtain ⟨b, hb, eb⟩ := checked (Slice.index_usize_spec s 1#usize
      (by change 1 < s.val.length; omega))
    obtain ⟨_, sub, _, _⟩ := checked (UScalar.sub_spec (x := s.len) (y := 2#usize) room)
    obtain ⟨more, read, mv, ml⟩ := checked
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨2#usize, s.len⟩ s room hs.le)
    change more.val.length = s.len.val - 2 at ml
    have decomp : s.val = a :: b :: more.val := by
      change more.val = List.slice 2 s.len.val s.val at mv
      rw [List.slice, hs, ← List.length_drop, List.take_length] at mv
      rw [ea, eb, mv]
      exact pair _ enough
    simp only [ha, Std.bind_ok]
    split
    · have dot : s.val = 46#u8 :: b :: more.val := decomp
      simp only [hb, sub, read, ascii_eq, Std.bind_ok]
      by_cases digit : ascii b = true
      · obtain ⟨u, run, uv⟩ := scanned lib more
        have bound := bytes.property
        have max : u.val ≤ more.val.length :=
          uv.trans_le (List.takeWhile_prefix ascii).length_le
        obtain ⟨i, hi, ei⟩ := checked (UScalar.add_spec (x := w) (y := 2#usize)
          (by rw [UScalar.max_USize_eq]; change w.val + 2 ≤ Usize.max; omega))
        change i.val = w.val + 2 at ei
        obtain ⟨n, hn, en⟩ := checked (UScalar.add_spec (x := i) (y := u)
          (by rw [UScalar.max_USize_eq]; omega))
        unfold scan at run
        refine ⟨n, by simp only [digit, ite_true, hi, run, Std.bind_ok, hn], ?_⟩
        rw [dot]
        simp [fraction, written, whole, List.takeWhile_cons_of_pos digit]
        unfold whole at k uv
        omega
      · refine ⟨w, by simp [digit], ?_⟩
        rw [dot]
        simpa [fraction, written, whole, List.takeWhile_cons_of_neg digit] using k
    next _ =>
      refine ⟨w, rfl, ?_⟩
      have ne : a ≠ 46#u8 := by intro d; subst a; contradiction
      simpa [decomp, fraction, ne, written] using k
  next small =>
    change ¬2 ≤ s.len.val at small
    refine ⟨w, rfl, ?_⟩
    simpa [short s.val (by omega), written] using k

end
end Feelite.NumericWidth
