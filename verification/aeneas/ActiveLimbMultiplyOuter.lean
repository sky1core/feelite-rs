import ActiveLimbMultiplyValue

open Aeneas Aeneas.Std Result ControlFlow WP

namespace feelite_decnum

abbrev outerRadix : Nat := MulRadix

abbrev outerValue := MulWords

private theorem outerValue_append (xs ys : List U64) :
    outerValue (xs ++ ys) = outerValue xs + outerRadix ^ xs.length * outerValue ys := by
  induction xs with
  | nil => simp [outerValue, MulWords]
  | cons x xs ih =>
    change x.val + outerRadix * outerValue (xs ++ ys) =
      x.val + outerRadix * outerValue xs + outerRadix ^ (xs.length + 1) * outerValue ys
    rw [ih, Nat.mul_add, pow_succ]
    ac_rfl

private theorem retExists {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

abbrev MulRows := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64)

abbrev rowNext := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorSliceIter U64)

def RowInnerContract : Prop :=
  ∀ z : Feelite.MutableSliceZip.PairIter U64, ∀ y : U64,
    z.fst.slice.val.length = z.snd.slice.val.length →
    z.fst.i = 0 → z.snd.i = 0 →
    ∃ carry e k, fixed_exact.normalized.mul_active_loop0_loop0 z id y 0#u64 =
      .ok (carry,e,k) ∧ (k e).fst.slice.val.length = z.fst.slice.val.length ∧
      outerValue (k e).fst.slice.val + outerRadix ^ z.fst.slice.val.length * carry.val =
        outerValue z.fst.slice.val + outerValue z.snd.slice.val * y.val

theorem innerContract_of_MAC (hc : MulCarryContract) : RowInnerContract := by
  intro z y hlen hix1 hix2
  simpa using mulActiveInnerValue hc z y 0#u64 hlen hix1 hix2

theorem outerBodyDone (a out : Slice U64) (it it' : MulRows)
    (hn : rowNext it = .ok (none,it')) :
    fixed_exact.normalized.mul_active_loop0.body a it out = .ok (.done out) := by
  unfold fixed_exact.normalized.mul_active_loop0.body
  unfold rowNext at hn
  rw [hn]
  simp [Std.bind_ok]

theorem outerBodyStep (inner : RowInnerContract) (a out : Slice U64) (it it' : MulRows)
    (i : Usize) (y : U64)
    (hn : rowNext it = .ok (some (i,y),it'))
    (hs : i.val + a.val.length < out.val.length)
    (hz : out.val[i.val + a.val.length] = 0#u64) :
    ∃ newOut, fixed_exact.normalized.mul_active_loop0.body a it out =
      .ok (ControlFlow.cont (it',newOut)) ∧
      newOut.val.length = out.val.length ∧
      newOut.val.drop (i.val + a.val.length + 1) = out.val.drop (i.val + a.val.length + 1) ∧
      outerValue newOut.val =
        outerValue out.val + outerRadix ^ i.val * (outerValue a.val * y.val) := by
  let range : core.ops.range.RangeFrom Usize := ⟨i⟩
  have hi : range.start ≤ out.length := by change i.val ≤ out.val.length; omega
  obtain ⟨⟨s, merge⟩, hmerger, hdrop, hslen, hmerge⟩ :=
    retExists (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec range out hi)
  have hsplitLen : a.len ≤ s.length := by
    change a.val.length ≤ s.val.length
    change s.val.length = out.val.length - i.val at hslen
    omega
  obtain ⟨⟨⟨ws, rest⟩, join⟩, hsplit, hwlen, hrlen, htake, hrest, hjoin⟩ :=
    retExists (core.slice.Slice.split_at_mut.spec s a.len hsplitLen)
  change ws.val.length = a.val.length at hwlen
  change rest.val.length = s.val.length - a.val.length at hrlen
  change s.val.length = out.val.length - i.val at hslen
  change s.val = out.val.drop i.val at hdrop
  change ws.val = s.val.take a.val.length at htake
  change rest.val = s.val.drop a.val.length at hrest
  have hr : (0#usize).val < rest.length := by change 0 < rest.val.length; omega
  obtain ⟨v,hix,hv⟩ := retExists (Slice.index_usize_spec rest 0#usize hr)
  have hvz : v = 0#u64 := by
    subst v
    change rest.val[0] = _
    simp only [hrest, hdrop, List.drop_drop, List.getElem_drop]
    simpa [Nat.add_comm] using hz
  have hiter := mulZipInitEq (⟨ws,0⟩ : core.slice.iter.IterMut U64) a
  let z : Feelite.MutableSliceZip.PairIter U64 := ⟨⟨ws,0⟩,⟨a,0⟩⟩
  obtain ⟨carry,e,k,hinner,hklen,hkval⟩ := inner z y hwlen rfl rfl
  change (k e).fst.slice.val.length = ws.val.length at hklen
  change outerValue (k e).fst.slice.val + outerRadix ^ ws.val.length * carry.val =
    outerValue ws.val + outerValue a.val * y.val at hkval
  obtain ⟨tail,hupd,htail⟩ := retExists (Slice.update_spec rest 0#usize carry hr)
  have htaillen : tail.length = s.length - a.len.val := by
    rw [htail]; simpa [Slice.length] using hrlen
  let mid := join ((k e).fst.slice,tail)
  have hj := hjoin (k e).fst.slice tail (hklen.trans hwlen) htaillen
  have hbody : fixed_exact.normalized.mul_active_loop0.body a it out =
      .ok (ControlFlow.cont (it',merge mid)) := by
    unfold fixed_exact.normalized.mul_active_loop0.body
    unfold rowNext at hn
    dsimp [z, id] at hinner
    dsimp [range] at hmerger
    rw [hn]
    simp only [Std.bind_ok]
    change (do
      let (s, index_mut_back) ← core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨i⟩ out
      let ((words, rest), split_at_mut_back) ← core.slice.Slice.split_at_mut s a.len
      let (im, iter_mut_back) ← core.slice.Slice.iter_mut words
      let (iter2, trait_default_back) ← Feelite.MutableSliceZip.init im a
      let (carry, z, back) ← fixed_exact.normalized.mul_active_loop0_loop0 iter2 id y 0#u64
      let left_val ← Slice.index_usize rest 0#usize
      massert (left_val = 0#u64)
      let s1 ← Slice.update rest 0#usize carry
      ok (ControlFlow.cont (it',index_mut_back (split_at_mut_back (iter_mut_back (trait_default_back (back z)),s1))))) = _
    rw [hmerger]
    simp only [Std.bind_tc_ok]
    rw [hsplit]
    simp only [Std.bind_tc_ok, core.slice.Slice.iter_mut]
    rw [hiter]
    simp only [Std.bind_tc_ok]
    rw [hinner]
    simp only [Std.bind_tc_ok]
    rw [hix]
    simp [hvz,massert,hupd,mid]
  have hmval : mid.val = (k e).fst.slice.val ++ tail.val := hj.1
  have hmlen : mid.val.length = out.val.length - i.val := hj.2.trans hslen
  have heq : (merge mid).val = out.val.take i.val ++ mid.val := by
    rw [hmerge]
    change List.setSlice! out.val i.val mid.val = _
    unfold List.setSlice!
    simp only [hmlen, min_self, Nat.add_sub_of_le (by omega : i.val ≤ out.val.length), List.drop_length, List.append_nil]
    rw [← hmlen, List.take_length]
  have hrestCons : rest.val = 0#u64 :: rest.val.drop 1 := by
    have hp : 0 < rest.val.length := hr
    cases h : rest.val with
    | nil => simp [h] at hp
    | cons w ws =>
      have h0 : rest.val[0] = 0#u64 := hv.symm.trans hvz
      have hw : w = 0#u64 := by simpa [h] using h0
      simp [hw]
  have htailCons : tail.val = carry :: rest.val.drop 1 := by
    rw [htail, Slice.set_val_eq]
    change List.set rest.val 0 carry = _
    rw (occs := .pos [1]) [hrestCons]
    rfl
  have hbodyval : (merge mid).val =
      out.val.take i.val ++ (k e).fst.slice.val ++ carry :: rest.val.drop 1 := by
    rw [heq, hmval, htailCons, List.append_assoc]
  have houtval : out.val = out.val.take i.val ++ ws.val ++ 0#u64 :: rest.val.drop 1 := by
    conv_lhs => rw [← List.take_append_drop i.val out.val, ← hdrop]
    rw [← List.take_append_drop a.val.length s.val, ← htake, ← hrest, List.append_assoc]
    conv_lhs => rw (occs := .pos [1]) [hrestCons]
  have htakeLen : (out.val.take i.val).length = i.val := by
    rw [List.length_take, Nat.min_eq_left (by omega : i.val ≤ out.val.length)]
  refine ⟨merge mid,hbody,?_,?_,?_⟩
  · rw [hmerge]; simp
  · have hd : out.val.drop (i.val + a.val.length + 1) = rest.val.drop 1 := by
      simp [hrest,hdrop,List.drop_drop,Nat.add_comm]
    rw [hd, hbodyval]
    have hll : (out.val.take i.val ++ (k e).fst.slice.val).length = i.val + a.val.length := by
      simp [htakeLen,hklen,hwlen]
    rw [← hll, List.drop_append, Nat.add_sub_cancel_left]
    simp
  · rw [hbodyval]
    conv_rhs => rw [houtval]
    simp only [outerValue_append, List.length_append, htakeLen, hklen, hwlen]
    change outerValue (List.take i.val out.val) + outerRadix ^ i.val * outerValue (k e).fst.slice.val +
        outerRadix ^ (i.val + a.val.length) * (carry.val + outerRadix * outerValue (rest.val.drop 1)) =
      outerValue (List.take i.val out.val) + outerRadix ^ i.val * outerValue ws.val +
        outerRadix ^ (i.val + a.val.length) * (0 + outerRadix * outerValue (rest.val.drop 1)) +
        outerRadix ^ i.val * (outerValue a.val * y.val)
    rw [hwlen] at hkval
    have hkv := congrArg (outerRadix ^ i.val * ·) hkval
    simp only [Nat.mul_add, ← Nat.mul_assoc, ← pow_add] at hkv
    simp only [pow_add, Nat.mul_add, Nat.zero_add, ← Nat.mul_assoc]
    rw [pow_add] at hkv
    omega
private theorem zeroWords (xs : List U64) (h : ∀ w ∈ xs, w.val = 0) :
    outerValue xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.val + outerRadix * outerValue xs = 0
    rw [h x (by simp), ih (by intro w hw; exact h w (by simp [hw]))]
    simp

private theorem rowNextDone (it : MulRows) (h : it.iter.slice.val.length ≤ it.iter.i) :
    rowNext it = .ok (none,it) := by
  simp [rowNext, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, Nat.not_lt_of_ge h]

private theorem rowNextStep (it : MulRows) (hc : it.count.val = it.iter.i)
    (h : it.iter.i < it.iter.slice.val.length) :
    ∃ it', rowNext it = .ok (some (it.count,it.iter.slice.val[it.iter.i]),it') ∧
      it'.iter.slice = it.iter.slice ∧ it'.iter.i = it.iter.i + 1 ∧
      it'.count.val = it.count.val + 1 := by
  have hcap := it.iter.slice.property
  rw [← UScalar.max_USize_eq] at hcap
  have hcap' : it.count.val + (1#usize).val ≤ UScalar.max .Usize := by
    change it.count.val + 1 ≤ UScalar.max .Usize
    omega
  obtain ⟨n,hn,hnv⟩ := retExists (UScalar.add_spec hcap')
  refine ⟨⟨{it.iter with i := it.iter.i+1},n⟩,?_,rfl,rfl,hnv⟩
  unfold rowNext core.iter.adapters.enumerate.IteratorEnumerate.next
  simp [core.slice.iter.IteratorSliceIter.next, h, hn]; rfl

private theorem mulOuterLoop (inner : RowInnerContract) (a b out : Slice U64)
    (space : a.val.length + b.val.length ≤ out.val.length)
    (zero : ∀ w ∈ out.val, w.val = 0) :
    ∃ r, fixed_exact.normalized.mul_active_loop0 ⟨⟨b,0⟩,0#usize⟩ a out = .ok r ∧
      r.val.length = out.val.length ∧
      outerValue r.val = outerValue a.val * outerValue b.val := by
  let B := b.val.length
  let inv : MulRows × Slice U64 → Prop := fun (it,x) =>
    it.iter.slice = b ∧ it.count.val = it.iter.i ∧ it.iter.i ≤ B ∧
    x.val.length = out.val.length ∧
    (∀ (j : Nat) (hj : j < x.val.length), it.iter.i + a.val.length ≤ j → x.val[j] = 0#u64) ∧
    outerValue x.val = outerValue a.val * outerValue (b.val.take it.iter.i)
  let post : Slice U64 → Prop := fun v =>
    v.val.length = out.val.length ∧ outerValue v.val = outerValue a.val * outerValue b.val
  have hp : fixed_exact.normalized.mul_active_loop0 ⟨⟨b,0⟩,0#usize⟩ a out ⦃ post ⦄ := by
    unfold fixed_exact.normalized.mul_active_loop0
    apply loop.spec_decr_nat (fun p => B - p.1.iter.i) inv post
    · rintro ⟨it,x⟩ hx
      obtain ⟨hb,hc,hix,hxl,hzero,hvalue⟩ := hx
      dsimp only
      by_cases ha : it.iter.i < B
      · have ht : it.iter.i < it.iter.slice.val.length := by simpa [hb] using ha
        obtain ⟨it',hn,his,hin,hcn⟩ := rowNextStep it hc ht
        have hs : it.count.val + a.val.length < x.val.length := by omega
        have hz : x.val[it.count.val + a.val.length] = 0#u64 := hzero _ hs (by omega)
        obtain ⟨np,hstep,hplen,htail,hpv⟩ := outerBodyStep inner a x it it'
          it.count it.iter.slice.val[it.iter.i] hn hs hz
        rw [hstep]
        simp only [spec_ok]
        dsimp [inv]
        refine ⟨⟨his.trans hb,hcn.trans (by omega),by omega,hplen.trans hxl,?_,?_⟩,by omega⟩
        · intro j hj hj0
          have hh : it.count.val + a.val.length + 1 ≤ j := by omega
          have hjx : j < x.val.length := by omega
          have ix : j - (it.count.val + a.val.length + 1) < (x.val.drop (it.count.val + a.val.length + 1)).length := by
            simp only [List.length_drop]
            omega
          have inp : j - (it.count.val + a.val.length + 1) < (np.val.drop (it.count.val + a.val.length + 1)).length := htail ▸ ix
          have eq := congrArg (fun z : List U64 => z[j - (it.count.val + a.val.length + 1)]?) htail
          rw [List.getElem?_eq_getElem inp, List.getElem?_eq_getElem ix] at eq
          simp only [List.getElem_drop, Option.some.injEq] at eq
          have hidx : it.count.val + a.val.length + 1 + (j - (it.count.val + a.val.length + 1)) = j := by omega
          simpa [hidx, hzero j hjx (by omega)] using eq
        · have hxidx : it.iter.i < b.val.length := ha
          rw [hin, ← List.take_concat_get' b.val it.iter.i hxidx, outerValue_append]
          have hl : (b.val.take it.iter.i).length = it.iter.i := by simp [Nat.min_eq_left (Nat.le_of_lt hxidx)]
          rw [hl]
          rw [hpv,hvalue,hc]
          have hey : it.iter.slice.val[it.iter.i] = b.val[it.iter.i] := by simp [hb]
          rw [hey]
          have hv : outerValue [b.val[it.iter.i]] = b.val[it.iter.i].val := by
            change _ + outerRadix * 0 = _; simp
          rw [hv, Nat.mul_add]
          ac_rfl
      · have hge : it.iter.slice.val.length ≤ it.iter.i := by simp [hb]; omega
        have he := outerBodyDone a x it it (rowNextDone it hge)
        rw [he]
        simp only [spec_ok]
        dsimp [post]
        exact ⟨hxl,by rw [hvalue,List.take_of_length_le (by omega : b.val.length ≤ it.iter.i)]⟩
    · dsimp [inv]
      refine ⟨rfl,rfl,by omega,rfl,?_,?_⟩
      · intro j hj _
        apply UScalar.eq_of_val_eq
        exact zero _ (List.getElem_mem hj)
      · rw [zeroWords _ zero]; rfl
  exact retExists hp

theorem mulActiveExact (hc : MulCarryContract) (a b out : Slice U64)
    (space : a.val.length + b.val.length ≤ out.val.length)
    (zero : ∀ w ∈ out.val, w.val = 0) :
    ∃ r, fixed_exact.normalized.mul_active a b out = .ok r ∧
      r.val.length = out.val.length ∧
      MulWords r.val = MulWords a.val * MulWords b.val := by
  have h := mulOuterLoop (innerContract_of_MAC hc) a b out space zero
  simpa [fixed_exact.normalized.mul_active, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using h

#print axioms mulActiveExact
end feelite_decnum
