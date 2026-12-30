import BoundaryCallerPremises
import CoreByteSearch
import CoreWriter
import NumberInputs

namespace Feelite.DecimalRender

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open BoundaryCallerPremises (OkPremise AndThenPremise extractedOk extractedAndThen okModel andThenModel)
open PublicClassificationSpec (coefficientValue)
open PublicClassificationSpecIndependent (Decimal)
open DecimalTextRenderingPremises DecimalTextRenderingPlacement DecimalTextRenderingDigits
open TrailingZeroDigits (trimZeros)
open NumberInputs (checked)
open PowerWriter.feelite_decnum.fixed_decimal_coefficient (coefficient_into_decimal)
open feelite.feelite_decnum.fixed_decimal_coefficient (significant_digit_range)
open feelite.number.decimal_text (render_public render_public_loop)

/-- `TryFrom<i128> for usize`: the same integer when it fits, otherwise an error. -/
def Narrow : Prop := ∀ v : I128,
  (∀ u : Usize, (u.val : Int) = v.val →
    feelite.Usize.Insts.CoreConvertTryFromI128TryFromIntError.try_from v = .ok (.Ok u)) ∧
  ((v.val < 0 ∨ (Usize.max : Int) < v.val) →
    ∃ e, feelite.Usize.Insts.CoreConvertTryFromI128TryFromIntError.try_from v = .ok (.Err e))

structure Library : Prop where
  narrow : Narrow
  result : OkPremise extractedOk
  andThen : AndThenPremise extractedAndThen
  bytes : SliceSearch.LastIndex CoreByteSearch.find
  words : CoreWriter.Search

private abbrev Range := core.ops.range.RangeInclusive I128
private abbrev Rev := core.iter.adapters.rev.Rev Range
private abbrev nextBack : Range → Result (Option I128 × Range) :=
  core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back signedStepI128

private theorem next_inner (first last before : I128) (lt : first.val < last.val)
    (eq : before.val + 1 = last.val) :
    nextBack ⟨first, last, false⟩ = .ok (some last, ⟨first, before, false⟩) := by
  have low : I128.min ≤ last.val - 1 := by scalar_tac
  have step : I128.ofIntCore (last.val - 1) (by scalar_tac) = before :=
    (IScalar.eq_equiv _ _).2 ((IScalar.ofInt_val_eq _).trans (by omega))
  simp [nextBack, core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.ops.range.RangeInclusive.is_empty, signedStepI128, core.iter.range.IScalarStep, core.cmp.PartialOrdI128,
    core.cmp.impls.PartialOrdI128.le, core.cmp.impls.PartialOrdI128.lt, lt, lt.le, low, step, Pure.pure]

private theorem next_last (p : I128) : nextBack ⟨p, p, false⟩ = .ok (some p, ⟨p, p, true⟩) := by
  simp [nextBack, core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.ops.range.RangeInclusive.is_empty, signedStepI128, core.iter.range.IScalarStep, core.cmp.PartialOrdI128,
    core.cmp.impls.PartialOrdI128.le, core.cmp.impls.PartialOrdI128.lt, Pure.pure]

private theorem next_done (p : I128) : nextBack ⟨p, p, true⟩ = .ok (none, ⟨p, p, true⟩) := by
  simp [nextBack, core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.ops.range.RangeInclusive.is_empty, signedStepI128, core.iter.range.IScalarStep, core.cmp.PartialOrdI128,
    core.cmp.impls.PartialOrdI128.lt]

private theorem trimmed_length (bytes : List U8) :
    (trimmed (bytes.map UScalar.val)).length = bytes.length - trimZeros bytes := by
  have h := congrArg List.length
    (List.takeWhile_append_dropWhile (p := (· == 48)) (l := (bytes.map UScalar.val).reverse))
  rw [← List.map_reverse, List.takeWhile_map, List.length_append, List.length_map, List.length_map,
    List.length_reverse] at h
  have same : ((· == 48) ∘ UScalar.val : U8 → Bool) = (· == 48#u8) := by
    funext b
    change decide (b.val = 48) = (b == 48#u8)
    rw [← Bool.beq_eq_decide_eq]
    simp [UScalar.eq_equiv]
  rw [same] at h
  rw [trimmed, List.length_reverse, trimZeros, ← List.map_reverse]
  omega

private theorem digit_range (lib : Library) (c : feelite.feelite_decnum.Uint256)
    (hc : coefficientValue c ≠ 0) :
    ∃ (first last : Usize) (buf : Array U8 78#usize),
      significant_digit_range c (Array.repeat 78#usize 0#u8) = .ok (⟨first, last⟩, buf) ∧
      first.val + (digits (coefficientValue c)).length = 78 ∧
      (buf.val.drop first.val).map UScalar.val = digits (coefficientValue c) ∧
      last.val = first.val + (trimmed (digits (coefficientValue c))).length := by
  have writer : RoundedPowerStageBoundDigitWriter.WriterResult
      feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal :=
    (RoundedPowerWriterContractBridge.writer_result_iff _).mp ((CoefficientWriterAgreement.writer_iff _).mpr
      ((PublicClassificationWriter.writer_iff _).mp (CoreWriter.writer lib.words)))
  obtain ⟨⟨first, last⟩, buf, run, hsum, hbuf, hend⟩ := RoundedPowerStageBoundDigits.range_holds
    (CoreByteSearch.premise lib.bytes) writer c (Array.repeat 78#usize 0#u8) (Nat.pos_of_ne_zero hc)
  change (buf.val.drop first.val).map UScalar.val = digits (coefficientValue c) at hbuf
  change first.val + (buf.val.drop first.val).length = 78 at hsum
  change last.val = 78 - trimZeros (buf.val.drop first.val) at hend
  have hlen := congrArg List.length hbuf
  rw [List.length_map] at hlen
  have hz := TrailingZeroDigits.trimZeros_le (buf.val.drop first.val)
  refine ⟨first, last, buf, run, by omega, hbuf, ?_⟩
  rw [← hbuf, trimmed_length]
  omega

private theorem trimmed_take (raw : List Nat) : raw.take (trimmed raw).length = trimmed raw := by
  have h := congrArg List.reverse
    (List.takeWhile_append_dropWhile (p := (· == 48)) (l := raw.reverse))
  simp only [List.reverse_append, List.reverse_reverse] at h
  change trimmed raw ++ _ = raw at h
  calc
    _ = (trimmed raw ++ _).take (trimmed raw).length := congrArg (List.take (trimmed raw).length) h.symm
    _ = _ := by simp

private def digitAt (ds : List Nat) (i : Int) : Nat :=
  if 0 ≤ i then ds[i.toNat]?.getD 48 else 48

private def padded (ds : List Nat) (e : Int) : List Nat :=
  List.replicate (-(ds.length + e - 1 : Int)).toNat 48 ++ ds ++ List.replicate e.toNat 48

private theorem padded_length (ds : List Nat) (e : Int) (hn : 0 < ds.length) :
    ((padded ds e).length : Int) = max (ds.length + e - 1) 0 - min e 0 + 1 := by
  simp only [padded, List.length_append, List.length_replicate]
  omega

private theorem padded_digit (ds : List Nat) (e : Int) (j : Nat) (hj : j < (padded ds e).length) :
    (padded ds e)[j] = digitAt ds ((ds.length + e - 1) - (max (ds.length + e - 1) 0 - j)) := by
  let a : Int := ds.length + e - 1
  let pad := (-a).toNat
  have hi : a - (max a 0 - j) = (j : Int) - pad := by dsimp [pad]; omega
  change j < (List.replicate pad 48 ++ ds ++ List.replicate e.toNat 48).length at hj
  change (List.replicate pad 48 ++ ds ++ List.replicate e.toNat 48)[j] =
    digitAt ds (a - (max a 0 - j))
  rw [hi, digitAt]
  by_cases h₁ : j < pad
  · rw [List.getElem_append_left (by simpa using (show j < pad + ds.length by omega)),
      List.getElem_append_left (by simpa using h₁), List.getElem_replicate,
      ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), show ((j : Int) - pad).toNat = j - pad by omega]
    by_cases h₂ : j < pad + ds.length
    · rw [List.getElem_append_left (by simpa using h₂),
        List.getElem_append_right (by simpa using (show pad ≤ j by omega)),
        List.getElem?_eq_getElem (by omega)]
      simp only [List.length_replicate, Option.getD_some]
    · rw [List.getElem_append_right (by simpa using (show pad + ds.length ≤ j by omega)),
        List.getElem_replicate, List.getElem?_eq_none (by omega)]
      rfl

private def dot (p : Int) (xs : List Nat) : List Nat :=
  if -1 ≤ p ∧ (p + 1).toNat < xs.length then
    xs.take (p + 1).toNat ++ 46 :: xs.drop (p + 1).toNat
  else xs

private theorem dot_cons (p : Int) (x : Nat) (xs : List Nat) :
    dot p (x :: xs) = (if p = -1 then [46] else []) ++ x :: dot (p - 1) xs := by
  unfold dot
  rcases lt_trichotomy p (-1) with h | rfl | h
  · simp [show ¬ -1 ≤ p by omega, show ¬ -1 ≤ p - 1 by omega, h.ne]
  · simp
  · have hn : (p + 1).toNat = p.toNat + 1 := by omega
    have hm : (p - 1 + 1).toNat = p.toNat := by omega
    simp only [hn, hm, List.length_cons, Nat.add_lt_add_iff_right, ite_eq_right (ne_of_gt h),
      show -1 ≤ p by omega, show -1 ≤ p - 1 by omega, true_and]
    split <;> rfl

private theorem padded_place (negative : Bool) (ds : List Nat) (e : Int) (hn : 0 < ds.length) :
    (if negative then [45] else []) ++ dot (max (ds.length + e - 1) 0) (padded ds e) =
      place negative ds e := by
  dsimp only [place]
  by_cases he : 0 ≤ e
  · have hp : 0 ≤ (ds.length : Int) + e - 1 := by omega
    have ht : ((ds.length + e - 1 : Int) + 1).toNat = ds.length + e.toNat := by omega
    rw [ite_eq_left he, padded, max_eq_left hp, show (-(ds.length + e - 1 : Int)).toNat = 0 by omega]
    simp only [List.replicate_zero, List.nil_append, dot, ht, List.length_append, List.length_replicate,
      lt_irrefl, and_false, ite_false]
  · have hz : e.toNat = 0 := by omega
    by_cases hp : 0 < (ds.length : Int) + e
    · have ha : 0 ≤ (ds.length : Int) + e - 1 := by omega
      have ht : ((ds.length + e - 1 : Int) + 1).toNat = (ds.length + e : Int).toNat := by omega
      have hl : (ds.length + e : Int).toNat < ds.length := by omega
      rw [ite_eq_right he, ite_eq_left hp, padded, max_eq_left ha,
        show (-(ds.length + e - 1 : Int)).toNat = 0 by omega, hz]
      simp only [List.replicate_zero, List.nil_append, List.append_nil, dot, ht,
        show -1 ≤ (ds.length : Int) + e - 1 by omega, hl, and_self, ite_true]
    · have ha : (ds.length : Int) + e - 1 ≤ 0 := by omega
      have hpad : (-(ds.length + e - 1 : Int)).toNat = (-(ds.length + e : Int)).toNat + 1 := by omega
      rw [ite_eq_right he, ite_eq_right hp, padded, max_eq_right ha, hpad, hz,
        List.replicate_succ, List.replicate_zero, List.append_nil]
      have hdot : (0 + 1 : Int).toNat <
          (48 :: List.replicate (-(ds.length + e : Int)).toNat 48 ++ ds).length := by
        simp only [zero_add, Int.toNat_one, List.length_cons, List.length_append, List.length_replicate]
        omega
      rw [dot, ite_eq_left (show -1 ≤ (0 : Int) ∧ _ from ⟨by decide, hdot⟩)]
      rfl

private abbrev Bytes := Array U8 78#usize

private def writtenCodes (a : Bytes) (i : Usize) : List Nat :=
  (a.val.take i.val).map UScalar.val

private theorem push (a : Bytes) (i : Usize) (b : U8) (hi : i.val < 78) :
    ∃ a' i', a.update i b = .ok a' ∧ (i + 1#usize : Result Usize) = .ok i' ∧
      i'.val = i.val + 1 ∧ writtenCodes a' i' = writtenCodes a i ++ [b.val] := by
  obtain ⟨a', ha, rfl⟩ := checked (Array.update_spec a i b (by simpa using hi))
  obtain ⟨i', hi', hv⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  change i'.val = i.val + 1 at hv
  refine ⟨_, _, ha, hi', hv, ?_⟩
  have hl : a.val.length = 78 := a.property
  rw [writtenCodes, hv, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl,
    List.getElem?_set_self (by omega)]
  simp [writtenCodes]

private theorem pushIf (c : Prop) [Decidable c] (a : Bytes) (i : Usize) (b : U8)
    (hi : i.val + (if c then 1 else 0) ≤ 78) :
    ∃ a' i', (if c then do
        let a' ← a.update i b
        let i' ← i + 1#usize
        ok (a', i')
      else ok (a, i)) = .ok (a', i') ∧
      i'.val = i.val + (if c then 1 else 0) ∧
      writtenCodes a' i' = writtenCodes a i ++ (if c then [b.val] else []) := by
  split at hi <;> rename_i hc
  · obtain ⟨a', i', ha, hrun, hv, hc'⟩ := push a i b (by omega)
    exact ⟨a', i', by simp only [hc, ite_true, ha, bind_ok, hrun], by simpa [hc] using hv,
      by simpa [hc] using hc'⟩
  · exact ⟨a, i, by simp [hc], by simp [hc], by simp [hc]⟩

private noncomputable def lookup (digits : Slice U8) (i : I128) : Result U8 := do
  let r ← feelite.Usize.Insts.CoreConvertTryFromI128TryFromIntError.try_from i
  let o ← feelite.core.result.Result.ok r
  let b ← feelite.core.option.Option.and_then
    feelite.number.decimal_text.render_public.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU8 o digits
  lift (core.option.Option.unwrap_or b 48#u8)

private theorem lookup_run (lib : Library)
    (digits : Slice U8) (i : I128) (hi : i.val ≤ 80) :
    ∃ b, lookup digits i = .ok b ∧ b.val = digitAt (digits.val.map UScalar.val) i.val := by
  by_cases hn : 0 ≤ i.val
  · let u := Usize.ofNat i.val.toNat (by scalar_tac)
    have hu : (u.val : Int) = i.val := by
      change (i.val.toNat : Int) = i.val
      omega
    have hr := (lib.narrow i).1 u hu
    refine ⟨(digits.val[i.val.toNat]?).getD 48#u8, ?_, ?_⟩
    · simp only [lookup, hr, bind_ok, lib.result _, lib.andThen _ _ _, okModel, andThenModel]
      simp only [render_public.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU8.call_once,
        core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, bind_ok, show u.val = i.val.toNat from rfl]
      cases digits.val[i.val.toNat]? <;> simp only [feelite.core.option.OptionShared0T.copied, bind_ok] <;> rfl
    · simp only [digitAt, hn, ite_true, List.getElem?_map]
      cases digits.val[i.val.toNat]? <;> rfl
  · obtain ⟨e, he⟩ := (lib.narrow i).2 (.inl (by omega))
    refine ⟨48#u8, ?_, by simp [digitAt, hn]⟩
    simp only [lookup, he, bind_ok, lib.result _, lib.andThen _ _ _, okModel, andThenModel]
    rfl

private theorem revNext (it rest : Range) (o : Option I128)
    (hn : nextBack it = .ok (o, rest)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (feelite.core.ops.range.RangeInclusive.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator signedStepI128)
      ⟨it⟩ =
      .ok (o, (⟨rest⟩ : Rev)) := by
  change Std.bind (nextBack it) _ = _
  rw [hn, bind_ok]
  rfl

private theorem loopDone (digits : Slice U8) (adj : I128) (it : Range) (a : Bytes) (i : Usize)
    (hn : nextBack it = .ok (none, it)) :
    render_public_loop ⟨it⟩ a digits adj i = .ok (a, i) := by
  rw [render_public_loop, loop.eq_1]
  simp only [render_public_loop.body, revNext _ _ _ hn, bind_ok]
  change Std.bind (.ok (ControlFlow.done (a, i))) _ = _
  rw [bind_ok]

private theorem loopStep (lib : Library)
    (digits : Slice U8) (adj p : I128) (it rest : Range) (a : Bytes) (i : Usize)
    (hn : nextBack it = .ok (some p, rest))
    (hp : -40 ≤ p.val ∧ p.val ≤ 40) (ha : -40 ≤ adj.val ∧ adj.val ≤ 40)
    (hi : i.val + (if p.val = -1 then 1 else 0) < 78) :
    ∃ a' i', render_public_loop ⟨it⟩ a digits adj i = render_public_loop ⟨rest⟩ a' digits adj i' ∧
      i'.val = i.val + (if p.val = -1 then 1 else 0) + 1 ∧
      writtenCodes a' i' = writtenCodes a i ++
        ((if p.val = -1 then [46] else []) ++ [digitAt (digits.val.map UScalar.val) (adj.val - p.val)]) := by
  have hmark : p = (-1)#i128 ↔ p.val = -1 := IScalar.eq_equiv _ _
  obtain ⟨a₁, i₁, h₁, hi₁, hc₁⟩ := pushIf (p = (-1)#i128) a i 46#u8 (by
    simpa only [hmark] using hi.le)
  obtain ⟨off, hsub, hoff⟩ := checked (I128.sub_spec (x := adj) (y := p) (by scalar_tac) (by scalar_tac))
  obtain ⟨b, hb, hv⟩ := lookup_run lib digits off (by omega)
  obtain ⟨a₂, i₂, h₂, hinc, hi₂, hc₂⟩ := push a₁ i₁ b (by simpa only [hi₁, hmark] using hi)
  refine ⟨a₂, i₂, ?_, by simp only [hi₂, hi₁, hmark], ?_⟩
  · have hbody : render_public_loop.body digits adj ⟨it⟩ a i =
        .ok (.cont ((⟨rest⟩ : Rev), a₂, i₂)) := by
      unfold render_public_loop.body
      rw [revNext _ _ _ hn, bind_ok]
      change Std.bind (if p = (-1)#i128 then _ else ok (a, i)) _ = _
      rw [h₁, bind_ok]
      change Std.bind (adj - p) _ = _
      rw [hsub, bind_ok]
      have hread := congrArg (fun r : Result U8 => Std.bind r (fun byte => do
        let out ← a₁.update i₁ byte
        let len ← i₁ + 1#usize
        ok (.cont ((⟨rest⟩ : Rev), out, len) : ControlFlow (Rev × Bytes × Usize) (Bytes × Usize)))) hb
      simp only [lookup, Std.bind_assoc, bind_ok, h₂, hinc] at hread
      simpa only [hinc, bind_ok] using hread
    conv => lhs; unfold render_public_loop; rw [loop.eq_1]
    change Std.bind (render_public_loop.body digits adj ⟨it⟩ a i) _ = _
    rw [hbody, bind_ok]
    rfl
  · simp only [hc₂, hc₁, hv, hoff, hmark, List.append_assoc]
    rfl

private theorem runPositions (lib : Library)
    (digits : Slice U8) (adj first : I128) (ha : -40 ≤ adj.val ∧ adj.val ≤ 40)
    (hf : -40 ≤ first.val) (xs : List Nat) (p : I128) (a : Bytes) (i : Usize)
    (hp : p.val ≤ 40) (hlen : (xs.length : Int) = p.val - first.val + 1)
    (hd : ∀ j (hj : j < xs.length), xs[j] =
      digitAt (digits.val.map UScalar.val) (adj.val - (p.val - j)))
    (hcap : i.val + (dot p.val xs).length ≤ 78) (hne : xs ≠ []) :
    ∃ a' i', render_public_loop ⟨⟨first, p, false⟩⟩ a digits adj i = .ok (a', i') ∧
      i'.val = i.val + (dot p.val xs).length ∧
      writtenCodes a' i' = writtenCodes a i ++ dot p.val xs := by
  induction xs generalizing p a i with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hfirst : first.val ≤ p.val := by simp only [List.length_cons] at hlen; omega
    have hhead := hd 0 (by simp)
    change x = digitAt (digits.val.map UScalar.val) (adj.val - (p.val - 0)) at hhead
    rw [sub_zero] at hhead
    rw [dot_cons] at hcap ⊢
    have hspace : i.val + (if p.val = -1 then 1 else 0) < 78 := by
      by_cases h : p.val = -1 <;> simp [h] at hcap ⊢ <;> omega
    have hstep (rest : Range) (hr : nextBack ⟨first, p, false⟩ = .ok (some p, rest)) :=
      loopStep lib digits adj p ⟨first, p, false⟩ rest a i hr ⟨by omega, hp⟩ ha hspace
    cases xs with
    | nil =>
      have heq : first = p := (IScalar.eq_equiv _ _).2 (by simp at hlen; omega)
      subst heq
      obtain ⟨a', i', hrun, hi', hc⟩ := hstep _ (next_last first)
      refine ⟨a', i', hrun.trans (loopDone digits adj _ a' i' (next_done first)), ?_, ?_⟩
      · rw [hi']; simp [dot]; split <;> simp
      · rw [hc, ← hhead]; simp [dot]
    | cons y ys =>
      have hlt : first.val < p.val := by simp only [List.length_cons] at hlen; omega
      let prev := I128.ofIntCore (p.val - 1) (by scalar_tac)
      have hv : prev.val = p.val - 1 := IScalar.ofInt_val_eq _
      let rest : Range := ⟨first, prev, false⟩
      obtain ⟨a', i', hrun, hi', hc⟩ := hstep rest (next_inner first p prev hlt (by omega))
      have htail (j : Nat) (hj : j < (y :: ys).length) :
          (y :: ys)[j] = digitAt (digits.val.map UScalar.val) (adj.val - (prev.val - j)) := by
        have h := hd (j + 1) (by simpa using hj)
        simpa only [List.getElem_cons_succ, hv, show p.val - (↑(j + 1) : Int) = p.val - 1 - j by omega] using h
      obtain ⟨a'', i'', hfinish, hi'', hc'⟩ :=
        ih prev a' i' (by omega) (by simp only [List.length_cons] at hlen ⊢; omega) htail
          (by rw [hi', hv]; by_cases h : p.val = -1 <;> simp [h] at hcap ⊢ <;> omega) (by simp)
      refine ⟨a'', i'', hrun.trans hfinish, ?_, ?_⟩
      · rw [hi'', hi', hv]; split <;> simp <;> omega
      · rw [hc', hc, ← hhead, hv]; simp [List.append_assoc]

private theorem smallI128 (z : Int) (h : -256 ≤ z ∧ z ≤ 256) :
    I128.min ≤ z ∧ z ≤ I128.max :=
  ⟨(show I128.min ≤ -256 by rw [I128.min_eq]; decide).trans h.1,
    h.2.trans (show 256 ≤ I128.max by rw [I128.max_eq]; decide)⟩

private theorem castI64 (x : I64) (h : -256 ≤ x.val ∧ x.val ≤ 256) :
    (IScalar.cast .I128 x).val = x.val :=
  (spec_ok (IScalar.cast .I128 x)).1 (IScalar.cast_inBounds_spec .I128 x (by
    simpa only [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq] using smallI128 _ h))

private theorem isZero (d : Decimal) :
    feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.is_zero d =
      .ok (decide (coefficientValue d.coefficient = 0)) :=
  PublicClassificationProof.is_zero_eq_decide d.coefficient

theorem render (lib : Library) :
    RenderPremise coefficient_into_decimal feelite.number.decimal_text.render_public := by
  constructor
  · intro d hz
    let a := Array.repeat 78#usize 0#u8
    obtain ⟨out, len, hout, _, hlen, hcodes⟩ := push a 0#usize 48#u8 (by decide)
    have he : len = 1#usize := (UScalar.eq_equiv _ _).2 hlen
    subst len
    refine ⟨⟨out, 1#usize⟩, ?_, by change (1 : Nat) ≤ 78; decide, ?_⟩
    · simp only [render_public, isZero, hz, decide_true, bind_ok, ite_true]
      change Std.bind (a.update 0#usize 48#u8) _ = _
      rw [hout, bind_ok]
    · exact hcodes
  · intro d raw hn frame shape
    have same := frame_unique frame (writer_frame (CoreWriter.writer lib.words) hn)
    obtain ⟨first, last, buf, hr, hraw, hbuf, hlast⟩ := digit_range lib d.coefficient hn
    rw [← same] at hraw hbuf hlast
    let ds := trimmed raw
    let e := adjusted raw d.exponent.val
    have htrim : raw.take ds.length = ds := trimmed_take raw
    have hds : ds.length ≤ raw.length := by
      have h := congrArg List.length htrim
      simp only [List.length_take] at h
      omega
    have hwidth : 0 < ds.length := shape.width.1
    have hfrac : -38 ≤ e := shape.fractional
    have hint : (ds.length : Int) + e ≤ 38 := shape.integer
    have he : e = d.exponent.val + (↑(raw.length - ds.length) : Int) := rfl
    change last.val = first.val + ds.length at hlast
    have hsub : 78 - last.val = raw.length - ds.length := by omega
    have hsize : (Slice.len buf.to_slice).val = 78 := by
      rw [Slice.len_val, Array.length_to_slice]
      rfl
    obtain ⟨pad, hpad, hpv, _⟩ := checked (Usize.sub_spec (x := buf.to_slice.len) (y := last) (by
      rw [hsize]; omega))
    rw [hsize, hsub] at hpv
    have hcast₁ := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 pad (by scalar_tac))
    change (UScalar.hcast .I64 pad).val = (pad.val : Int) at hcast₁
    obtain ⟨exp, hexp, hev⟩ := checked (I64.add_spec (x := d.exponent) (y := UScalar.hcast .I64 pad)
      (by scalar_tac) (by scalar_tac))
    have heq : exp.val = e := by omega
    let r : core.ops.range.Range Usize := ⟨first, last⟩
    obtain ⟨digits, hindex, hdigits, hdl⟩ := checked (Array.index_SliceIndexRangeUsizeSlice.step buf r
      (by change first.val ≤ last.val; omega) (by change last.val ≤ 78; omega))
    dsimp only [r] at hindex
    have hlen : digits.len.val = ds.length := by
      rw [Slice.len_val, hdl]
      change last.val - first.val = ds.length
      omega
    have hd : digits.val.map UScalar.val = ds := by
      rw [hdigits]
      change ((buf.val.drop first.val).take (last.val - first.val)).map UScalar.val = ds
      rw [show last.val - first.val = ds.length by omega, List.map_take, hbuf, htrim]
    have hcast₂ := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I128 digits.len (by scalar_tac))
    change (UScalar.hcast .I128 digits.len).val = (digits.len.val : Int) at hcast₂
    let exp128 := IScalar.cast .I128 exp
    have hexp128 : exp128.val = e := (castI64 exp (by omega)).trans heq
    have haddBounds := smallI128 ((UScalar.hcast .I128 digits.len).val + exp128.val) (by omega)
    obtain ⟨sum, hsum, hsv⟩ := checked (I128.add_spec (x := UScalar.hcast .I128 digits.len) (y := exp128)
      haddBounds.1 haddBounds.2)
    have hsubBounds := smallI128 (sum.val - 1) (by omega)
    obtain ⟨adj, hadj, hav⟩ := checked (I128.sub_spec (x := sum) (y := 1#i128) hsubBounds.1 hsubBounds.2)
    have hav' : adj.val = ds.length + e - 1 := by
      change adj.val = sum.val - 1 at hav
      omega
    let low := core.cmp.impls.OrdI64.min exp 0#i64
    let stop := IScalar.cast .I128 low
    let start := core.cmp.impls.OrdI128.max adj 0#i128
    have hlow : low.val = min e 0 := by
      rw [← heq]
      exact core.cmp.impls.OrdI64.min_val _ _
    have hstop : stop.val = min e 0 := (castI64 low (by omega)).trans hlow
    have hstart : start.val = max (ds.length + e - 1) 0 := by
      rw [← hav']
      exact core.cmp.impls.OrdI128.max_val _ _
    let a := Array.repeat 78#usize 0#u8
    obtain ⟨a₁, i, hsign, hiv, hc⟩ := pushIf (d.negative = true) a 0#usize 45#u8 (by
      cases d.negative <;> decide)
    have hpref : writtenCodes a₁ i = (if d.negative then [45] else []) := hc
    let xs := padded ds e
    have hxs : (xs.length : Int) = start.val - stop.val + 1 := by
      rw [hstart, hstop]
      exact padded_length ds e hwidth
    have hplaced : placed d.negative raw d.exponent.val = writtenCodes a₁ i ++ dot start.val xs := by
      rw [hpref, hstart]
      exact (padded_place d.negative ds e hwidth).symm
    have hib : i.val = (writtenCodes a₁ i).length := by
      rw [hiv, hpref]
      cases d.negative <;> rfl
    have hcap := placed_length shape d.negative
    rw [hplaced, List.length_append, ← hib] at hcap
    obtain ⟨out, len, hloop, hout, hcodes⟩ :=
      runPositions lib digits adj stop (by omega) (by omega)
        xs start a₁ i (by omega) hxs
        (by intro j hj; rw [hd, hav', hstart]; exact padded_digit ds e j hj)
        (by omega) (by intro h; rw [h] at hxs; simp only [List.length_nil, Nat.cast_zero] at hxs; omega)
    refine ⟨⟨out, len⟩, ?_, by change len.val ≤ 78; omega, hcodes.trans hplaced.symm⟩
    simp only [render_public, isZero, hn, decide_false, Bool.false_eq_true, ite_false,
      Std.lift, bind_ok, hr]
    change (do
      let pad ← buf.to_slice.len - last
      _) = _
    dsimp only [exp128] at hsum
    simp only [Bind.bind, hpad, bind_ok, hexp, hindex, hsum, hadj,
      core.ops.range.RangeInclusive.new, core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default]
    change Std.bind (if d.negative = true then _ else ok (a, 0#usize)) _ = _
    rw [hsign, bind_ok]
    change Std.bind (render_public_loop ⟨⟨stop, start, false⟩⟩ a₁ digits adj i) _ = _
    rw [hloop, bind_ok]
    rfl

end Feelite.DecimalRender

#print axioms Feelite.DecimalRender.render
