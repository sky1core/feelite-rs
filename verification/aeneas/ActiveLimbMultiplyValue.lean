import ActiveLimbMultiplyActual
import Mathlib.Tactic.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
namespace feelite_decnum
open Aeneas.Std.WP
def MulRadix : Nat := 2^64
def MulWords (s : List U64) : Nat := s.foldr (fun w x => w.val + MulRadix*x) 0
private theorem mw_append (a b : List U64) :
    MulWords (a++b) = MulWords a + MulRadix^a.length * MulWords b := by
  induction a with
  | nil => simp [MulWords]
  | cons x xs ih =>
    change x.val + MulRadix * MulWords (xs++b) =
      x.val + MulRadix * MulWords xs + MulRadix^(xs.length+1)*MulWords b
    rw [ih,pow_succ]
    ring
private theorem mw_succ {l : List U64} {i} (h : i < l.length) :
    MulWords (l.take (i+1)) = MulWords (l.take i) + MulRadix^i*l[i].val := by
  rw [List.take_succ_eq_append_getElem h,mw_append,List.length_take_of_le (by omega)]
  rfl

private def ValueBack (left right : Slice U64) (y c0 : U64) (i : Nat) (c : U64)
    (k : Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) : Prop :=
    ∀ q : Feelite.MutableSliceZip.PairIter U64, q.fst.slice.val.length = left.val.length →
      q.fst.slice.val.take i = left.val.take i →
      let v := (k q).fst.slice.val
      v.length = left.val.length ∧ v.drop i = q.fst.slice.val.drop i ∧
      MulWords (v.take i) + MulRadix^i*c.val =
        MulWords (left.val.take i) + MulWords (right.val.take i)*y.val+c0.val

private theorem valueBackZero (left right : Slice U64) (y c0 : U64) :
    ValueBack left right y c0 0 c0 id := by
  intro q h _
  exact ⟨h,rfl,by simp [MulWords]⟩

private theorem valueBackExtend (left right : Slice U64) (y c0 c lo hi : U64)
    (i : Nat) (hl : i < left.val.length) (hr : i < right.val.length)
    (k : Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64)
    (hv : ValueBack left right y c0 i c k)
    (hmac : lo.val+MulRadix*hi.val=right.val[i].val*y.val+c.val+left.val[i].val) :
    ValueBack left right y c0 (i+1) hi
      (fun q => k {q with fst := {q.fst with slice := q.fst.slice.setAtNat i lo}}) := by
  intro q hql hqt
  let q' : Feelite.MutableSliceZip.PairIter U64 := {q with fst := {q.fst with slice := q.fst.slice.setAtNat i lo}}
  have hqv : q'.fst.slice.val = q.fst.slice.val.set i lo := by simp [q',Slice.setAtNat]
  have hq'l : q'.fst.slice.val.length = left.val.length := by simpa [hqv] using hql
  have htake : q.fst.slice.val.take i = left.val.take i := by
    have h := congrArg (List.take i) hqt
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ i)] using h
  have hq't : q'.fst.slice.val.take i = left.val.take i := by
    rw [hqv,List.take_set,htake,List.set_eq_of_length_le]
    simp
  obtain ⟨hvl,hvd,hve⟩ := hv q' hq'l hq't
  let v := (k q').fst.slice.val
  change v.length = left.val.length at hvl
  change v.drop i = q'.fst.slice.val.drop i at hvd
  change v.length = left.val.length ∧ v.drop (i + 1) = q.fst.slice.val.drop (i+1) ∧ _
  have hvI : i < v.length := by omega
  have hqI : i < q'.fst.slice.val.length := by omega
  have hiLo : v[i] = lo := by
    have h := congrArg List.head? hvd
    rw [List.head?_drop, List.head?_drop,
      List.getElem?_eq_getElem hvI, List.getElem?_eq_getElem hqI] at h
    have he : (q'.fst.slice.val)[i] = lo := by
      change (q.fst.slice.setAtNat i lo).val[i] = lo
      apply Slice.getElem_Nat_setAtNat_eq
      simpa [Slice.length] using (show i < q.fst.slice.val.length by omega)
    exact (Option.some.inj h).trans he
  refine ⟨hvl,?_,?_⟩
  · have hd := congrArg (List.drop 1) hvd
    rw [List.drop_drop,List.drop_drop,hqv] at hd
    simpa [List.drop_set] using hd
  · rw [mw_succ hvI,mw_succ hl,mw_succ hr,hiLo,pow_succ]
    change MulWords (v.take i) + MulRadix^i*c.val = _ at hve
    calc
      _ = MulWords (v.take i) + MulRadix^i*(lo.val+MulRadix*hi.val) := by ring
      _ = (MulWords (v.take i) + MulRadix^i*c.val) +
            MulRadix^i*right.val[i].val*y.val + MulRadix^i*left.val[i].val := by rw [hmac]; ring
      _ = _ := by rw [hve]; ring
end feelite_decnum

namespace feelite_decnum
open Aeneas.Std.WP

theorem mulActiveInnerValue (hc : MulCarryContract) (z : Feelite.MutableSliceZip.PairIter U64)
    (y carry : U64)
    (hlen : z.fst.slice.val.length = z.snd.slice.val.length)
    (hl0 : z.fst.i = 0) (hr0 : z.snd.i = 0) :
    ∃ c e k, fixed_exact.normalized.mul_active_loop0_loop0 z id y carry =
      .ok (c,e,k) ∧ (k e).fst.slice.val.length = z.fst.slice.val.length ∧
      MulWords ((k e).fst.slice.val) + MulRadix^z.fst.slice.val.length*c.val =
        MulWords z.fst.slice.val + MulWords z.snd.slice.val * y.val + carry.val := by
  let N := z.fst.slice.val.length
  let inv : Feelite.MutableSliceZip.PairIter U64 × (Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) × U64 → Prop :=
    fun ⟨t,k,c⟩ => t.fst.slice = z.fst.slice ∧ t.snd.slice = z.snd.slice ∧
      t.fst.i = t.snd.i ∧ t.fst.i ≤ N ∧ ValueBack z.fst.slice z.snd.slice y carry t.fst.i c k
  let post : U64 × Feelite.MutableSliceZip.PairIter U64 × (Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) → Prop :=
    fun ⟨c,t,k⟩ => (k t).fst.slice.val.length = z.fst.slice.val.length ∧
      MulWords ((k t).fst.slice.val) + MulRadix^N*c.val =
        MulWords z.fst.slice.val + MulWords z.snd.slice.val * y.val + carry.val
  have h : fixed_exact.normalized.mul_active_loop0_loop0 z id y carry ⦃ post ⦄ := by
    unfold fixed_exact.normalized.mul_active_loop0_loop0
    apply loop.spec_decr_nat (fun t => N - t.1.fst.i) inv post
    · rintro ⟨t,k,c⟩ ht
      obtain ⟨hfst,hsnd,hidx,hbound,hv⟩ := ht
      dsimp only
      by_cases hm : t.fst.i < N
      · have ha : t.fst.i < t.fst.slice.val.length := by simpa [hfst] using hm
        have hb : t.snd.i < t.snd.slice.val.length := by simpa [hsnd, ← hidx, ← hlen] using hm
        obtain ⟨lo,hi,he,hmul⟩ := mulActiveInnerStep hc y c t k ha hb
        rw [he]
        simp only [spec_ok]
        dsimp [inv]
        have hl : t.fst.i < z.fst.slice.val.length := hm
        have hr : t.fst.i < z.snd.slice.val.length := by omega
        have hmul' : lo.val + MulRadix*hi.val =
            z.snd.slice.val[t.fst.i].val*y.val+c.val+z.fst.slice.val[t.fst.i].val := by
          simpa [MulRadix,hfst,hsnd,hidx] using hmul
        refine ⟨⟨hfst,hsnd,by omega,by omega,?_⟩,by omega⟩
        exact valueBackExtend _ _ _ _ _ _ _ _ hl hr _ hv hmul'
      · have ha : t.fst.slice.val.length ≤ t.fst.i := by simpa [hfst] using Nat.le_of_not_gt hm
        have he := mulActiveInnerDone y c t k ha
        rw [he]
        simp only [spec_ok]
        dsimp [post]
        have h1 : t.fst.i = z.fst.slice.val.length := by
          change t.fst.i = N
          omega
        obtain ⟨hvl,_,heq⟩ := hv t (by simp [hfst]) (by simp [hfst])
        have hlen' : z.snd.slice.val.length ≤ t.fst.i := by omega
        have hv' : (k t).fst.slice.val.length ≤ t.fst.i := by omega
        rw [List.take_of_length_le hv', List.take_of_length_le hlen', List.take_of_length_le (by omega : z.fst.slice.val.length ≤ t.fst.i),h1] at heq
        exact ⟨hvl,heq⟩
    · exact ⟨rfl,rfl,hl0.trans hr0.symm,by simp [hl0],by simpa [hl0] using valueBackZero z.fst.slice z.snd.slice y carry⟩
  generalize eq : fixed_exact.normalized.mul_active_loop0_loop0 z id y carry = r at h ⊢
  cases r with
  | ret v =>
    rcases v with ⟨c,e,k⟩
    exact ⟨c,e,k,rfl,(spec_ok (p := post) (c,e,k)).1 h⟩
  | vis e k => exact ((spec_vis _ _).1 h).elim
  | div => exact spec_div.1 h |>.elim

#print axioms mulActiveInnerValue
end feelite_decnum
