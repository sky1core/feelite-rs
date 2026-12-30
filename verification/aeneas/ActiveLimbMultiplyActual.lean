import ExactArithmeticProbe
open Aeneas Aeneas.Std Result ControlFlow Error
namespace feelite_decnum
theorem mulZipNextSome {T : Type mul_u} (z : Feelite.MutableSliceZip.PairIter T)
    (ha : z.fst.i < z.fst.slice.val.length) (hb : z.snd.i < z.snd.slice.val.length) :
    ∃ w x back, Feelite.MutableSliceZip.next z = .ok (some (w, x),
      ⟨{ z.fst with i := z.fst.i + 1 }, { z.snd with i := z.snd.i + 1 }⟩, back) ∧
      w = z.fst.slice.val[z.fst.i] ∧ x = z.snd.slice.val[z.snd.i] ∧
      ∀ q p, back q p = match p with
        | none => q
        | some p => { q with fst := { q.fst with slice := q.fst.slice.setAtNat z.fst.i p.1 } } := by
  unfold Feelite.MutableSliceZip.next core.slice.iter.IteratorIterMut.next core.slice.iter.IteratorSliceIter.next
  simp [ha, hb]
  refine ⟨rfl, rfl, ?_⟩
  intro q p
  cases p <;> cases q <;> rfl

theorem mulZipNextDone {T : Type mul_u} (z : Feelite.MutableSliceZip.PairIter T)
    (ha : z.fst.slice.val.length ≤ z.fst.i) :
    ∃ back, Feelite.MutableSliceZip.next z = .ok (none, z, back) ∧ ∀ q p, back q p = q := by
  unfold Feelite.MutableSliceZip.next core.slice.iter.IteratorIterMut.next
  simp [Nat.not_lt_of_ge ha]

theorem mulZipInitEq {T : Type mul_u} (i : core.slice.iter.IterMut T) (a : Slice T) :
    Feelite.MutableSliceZip.init i a = .ok (⟨i, ⟨a, 0⟩⟩, fun z => z.fst) := by simp [Feelite.MutableSliceZip.init, core.slice.Slice.iter]

#print axioms mulZipNextSome
#print axioms mulZipNextDone
#print axioms mulZipInitEq
end feelite_decnum

namespace feelite_decnum
def MulCarryContract : Prop :=
  ∀ x y c w : U64, ∃ lo hi, core.num.U64.carrying_mul_add x y c w = .ok (lo,hi) ∧
    lo.val + (2^64:Nat)*hi.val = x.val*y.val+c.val+w.val

theorem mulActiveInnerStep (hc : MulCarryContract) (y carry : U64) (z : Feelite.MutableSliceZip.PairIter U64)
    (back : Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64)
    (ha : z.fst.i < z.fst.slice.val.length) (hb : z.snd.i < z.snd.slice.val.length) :
    ∃ lo hi,
      fixed_exact.normalized.mul_active_loop0_loop0.body y z back carry =
        .ok (.cont (⟨{z.fst with i:=z.fst.i+1},{z.snd with i:=z.snd.i+1}⟩,
          fun q => back { q with fst := { q.fst with slice := q.fst.slice.setAtNat z.fst.i lo } }, hi)) ∧
      lo.val + (2^64:Nat)*hi.val = z.snd.slice.val[z.snd.i].val * y.val + carry.val + z.fst.slice.val[z.fst.i].val := by
  obtain ⟨w,x,k,hzip,hw,hx,hk⟩ := mulZipNextSome z ha hb
  obtain ⟨lo,hi,hcalc,hval⟩ := hc x y carry w
  refine ⟨lo,hi,?_,?_⟩
  · simp [fixed_exact.normalized.mul_active_loop0_loop0.body, hzip, hcalc, hk]
  · simpa [hx,hw] using hval

theorem mulActiveInnerDone (y carry : U64) (z : Feelite.MutableSliceZip.PairIter U64)
    (back : Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) (ha : z.fst.slice.val.length ≤ z.fst.i) :
    fixed_exact.normalized.mul_active_loop0_loop0.body y z back carry =
        .ok (.done (carry, z, back)) := by
  obtain ⟨k,hzip,hk⟩ := mulZipNextDone z ha
  simp [fixed_exact.normalized.mul_active_loop0_loop0.body, hzip, hk]

#print axioms mulActiveInnerStep
#print axioms mulActiveInnerDone
end feelite_decnum

namespace feelite_decnum
open Aeneas.Std.WP

theorem mulActiveInnerTraverses (hc : MulCarryContract) (z : Feelite.MutableSliceZip.PairIter U64)
    (back : Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) (y carry : U64)
    (hlen : z.fst.slice.val.length = z.snd.slice.val.length)
    (hix : z.fst.i = z.snd.i) (hrange : z.fst.i ≤ z.fst.slice.val.length) :
    ∃ c e k, fixed_exact.normalized.mul_active_loop0_loop0 z back y carry =
      .ok (c,e,k) ∧ e.fst.slice = z.fst.slice ∧ e.snd.slice = z.snd.slice ∧
      e.fst.i = z.fst.slice.val.length ∧ e.snd.i = z.snd.slice.val.length := by
  let N := z.fst.slice.val.length
  let inv : Feelite.MutableSliceZip.PairIter U64 × (Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) × U64 → Prop :=
    fun ⟨t,_,_⟩ => t.fst.slice = z.fst.slice ∧ t.snd.slice = z.snd.slice ∧
      t.fst.i = t.snd.i ∧ t.fst.i ≤ N
  let post : U64 × Feelite.MutableSliceZip.PairIter U64 × (Feelite.MutableSliceZip.PairIter U64 → Feelite.MutableSliceZip.PairIter U64) → Prop :=
    fun ⟨_,t,_⟩ => t.fst.slice = z.fst.slice ∧ t.snd.slice = z.snd.slice ∧
      t.fst.i = z.fst.slice.val.length ∧ t.snd.i = z.snd.slice.val.length
  have h : fixed_exact.normalized.mul_active_loop0_loop0 z back y carry ⦃ post ⦄ := by
    unfold fixed_exact.normalized.mul_active_loop0_loop0
    apply loop.spec_decr_nat (fun t => N - t.1.fst.i) inv post
    · rintro ⟨t,k,c⟩ ht
      obtain ⟨hfst,hsnd,hidx,hbound⟩ := ht
      dsimp only
      by_cases hm : t.fst.i < N
      · have ha : t.fst.i < t.fst.slice.val.length := by simpa [hfst] using hm
        have hb : t.snd.i < t.snd.slice.val.length := by simpa [hsnd, ← hidx, ← hlen] using hm
        obtain ⟨lo,hi,he,_⟩ := mulActiveInnerStep hc y c t k ha hb
        rw [he]
        simp only [spec_ok]
        dsimp [inv]
        exact ⟨⟨hfst,hsnd,by omega,by omega⟩, by omega⟩
      · have ha : t.fst.slice.val.length ≤ t.fst.i := by simpa [hfst] using Nat.le_of_not_gt hm
        have he := mulActiveInnerDone y c t k ha
        rw [he]
        simp only [spec_ok]
        dsimp [post]
        have h1 : t.fst.i = z.fst.slice.val.length := by
          change t.fst.i = N
          omega
        exact ⟨hfst,hsnd,h1,by omega⟩
    · exact ⟨rfl,rfl,hix,hrange⟩
  generalize eq : fixed_exact.normalized.mul_active_loop0_loop0 z back y carry = r at h ⊢
  cases r with
  | ret v =>
    rcases v with ⟨c,e,k⟩
    exact ⟨c,e,k,rfl,(spec_ok (p := post) (c,e,k)).1 h⟩
  | vis e k => exact ((spec_vis _ _).1 h).elim
  | div => exact spec_div.1 h |>.elim

#print axioms mulActiveInnerTraverses
end feelite_decnum
