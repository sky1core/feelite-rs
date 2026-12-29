import ExactArithmeticProbe

namespace Feelite.RadixCombineChecked
open Aeneas Aeneas.Std Result ControlFlow WP
open Feelite.MutableSliceZip
open feelite_decnum.radix_carry (LimbOp)

def radix : Nat := 2^64
def wordsValue (l : List U64) : Nat := l.foldr (fun x high => x.val + radix * high) 0
def bit (flag : Bool) : Nat := if flag then 1 else 0

def CarryWord (f : U64 → U64 → Bool → Result (U64 × Bool)) : Prop :=
  ∀ a b c, ∃ r next, f a b c = .ok (r, next) ∧
    r.val + radix * bit next = a.val + b.val + bit c

def BorrowWord (f : U64 → U64 → Bool → Result (U64 × Bool)) : Prop :=
  ∀ a b c, ∃ r next, f a b c = .ok (r, next) ∧
    r.val + b.val + bit c = a.val + radix * bit next

def WordArithmeticForMode
    (step : U64 → U64 → Bool → LimbOp → Result (U64 × Bool)) (sub : Bool) : Prop :=
  ∀ a b c, ∃ r next, step a b c (LimbOp.ofSub sub) = .ok (r, next) ∧
    if sub then r.val + b.val + bit c = a.val + radix * bit next
    else r.val + radix * bit next = a.val + b.val + bit c

def WordArithmetic (step : U64 → U64 → Bool → LimbOp → Result (U64 × Bool)) : Prop :=
  ∀ a b c sub, ∃ r next, step a b c (LimbOp.ofSub sub) = .ok (r, next) ∧
    if sub then r.val + b.val + bit c = a.val + radix * bit next
    else r.val + radix * bit next = a.val + b.val + bit c

theorem extractedWord_arithmetic
    (ha : CarryWord feelite_decnum.core.num.U64.carrying_add)
    (hs : BorrowWord feelite_decnum.core.num.U64.borrowing_sub) :
    WordArithmetic feelite_decnum.radix_carry.combine_word := by
  intro a b c sub
  cases sub
  · obtain ⟨r,next,hr,hv⟩ := ha a b c
    exact ⟨r,next,hr,hv⟩
  · obtain ⟨r,next,hr,hv⟩ := hs a b c
    exact ⟨r,next,hr,hv⟩

private def prefixValue (xs : List U64) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixValue xs n + xs[n]!.val * radix ^ n

private theorem words_append (a b : List U64) :
    wordsValue (a ++ b) = wordsValue a + radix ^ a.length * wordsValue b := by
  induction a with
  | nil => simp [wordsValue]
  | cons a as_ ih =>
    change a.val + radix * wordsValue (as_ ++ b) =
      a.val + radix * wordsValue as_ + radix ^ (as_.length+1) * wordsValue b
    rw [ih, pow_succ]
    ring

private theorem prefixValue_eq (xs : List U64) (n : Nat) (h : n ≤ xs.length) :
    prefixValue xs n = wordsValue (xs.take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < xs.length := by omega
    rw [prefixValue, ih (by omega), List.take_succ_eq_append_getElem hn, words_append]
    simp [wordsValue, List.length_take, Nat.min_eq_left (Nat.le_of_lt hn), getElem!_pos, hn, Nat.mul_comm]

private def relation (sub carry : Bool) (out a b power : Nat) : Prop :=
  if sub then out + b = a + power * bit carry else out + power * bit carry = a + b

private theorem advance_relation {p a b k : Nat} {c sub next : Bool} {low l r : Nat}
    (hp : relation sub c p a b k)
    (hl : if sub then low + r + bit c = l + radix * bit next
          else low + radix * bit next = l + r + bit c) :
    relation sub next (p + low*k) (a + l*k) (b + r*k) (k*radix) := by
  cases sub <;> simp only [relation, Bool.false_eq_true, ↓reduceIte] at hp hl ⊢
  all_goals
    have hh := congrArg (fun x : Nat => x*k) hl
    nlinarith [hh]

private abbrev Z := PairIter U64
private abbrev W := Z × (Z → Z) × Bool

private theorem zipSome (a b : Slice U64) (i : Nat)
    (ha : i < a.val.length) (hb : i < b.val.length) :
    Feelite.MutableSliceZip.next ⟨⟨a,i⟩,⟨b,i⟩⟩ =
      .ok (some (a.val[i],b.val[i]), ⟨⟨a,i+1⟩,⟨b,i+1⟩⟩,
        fun z x => match x with
          | none => z
          | some p => { z with fst := { z.fst with slice := z.fst.slice.setAtNat i p.1 } }) := by
  unfold Feelite.MutableSliceZip.next core.slice.iter.IteratorIterMut.next
  have ha' : i < (Slice.len a).val := ha
  rw [dite_eq_left ha']
  simp only [Std.bind_ok]
  unfold core.slice.iter.IteratorSliceIter.next
  have hb' : i < (Slice.len b).val := hb
  rw [dite_eq_left hb']
  simp only [Std.bind_ok]
  simp
  refine ⟨rfl,rfl,?_⟩
  funext z x
  cases x <;> rfl

private theorem zipNone (a b : Slice U64) (i : Nat)
    (ha : ¬ i < a.val.length) :
    Feelite.MutableSliceZip.next ⟨⟨a,i⟩,⟨b,i⟩⟩ =
      .ok (none, ⟨⟨a,i⟩,⟨b,i⟩⟩, fun z _ => z) := by
  unfold Feelite.MutableSliceZip.next core.slice.iter.IteratorIterMut.next
  have ha' : ¬ i < (Slice.len a).val := ha
  rw [dite_eq_right ha', Std.bind_ok]
  rfl

private theorem width_walk
    (a b : Slice U64) (same : a.val.length = b.val.length) (sub : Bool)
    (word : WordArithmeticForMode feelite_decnum.radix_carry.combine_word sub) :
    feelite_decnum.radix_carry.combine_equal_width_loop ⟨⟨a, 0⟩, ⟨b,0⟩⟩ id (LimbOp.ofSub sub) false ⦃
      res => res.2.fst.slice.val.length = a.val.length ∧
        relation sub res.1 (wordsValue res.2.fst.slice.val) (wordsValue a.val)
          (wordsValue b.val) (radix ^ a.val.length) ⦄ := by
  let inv (s : W) : Prop :=
    let (z, back, carry) := s
    z.fst.slice = a ∧ z.snd.slice = b ∧ z.fst.i = z.snd.i ∧ z.fst.i ≤ a.val.length ∧
    ∀ tail : Z, tail.fst.slice.val.length = a.val.length →
      (back tail).fst.slice.val.length = a.val.length ∧
      relation sub carry (prefixValue (back tail).fst.slice.val z.fst.i)
        (prefixValue a.val z.fst.i) (prefixValue b.val z.fst.i) (radix ^ z.fst.i) ∧
      ∀ j, z.fst.i ≤ j → j < a.val.length →
        (back tail).fst.slice.val[j]! = tail.fst.slice.val[j]!
  unfold feelite_decnum.radix_carry.combine_equal_width_loop
  apply loop.spec_decr_nat (fun s : W => a.val.length - s.1.fst.i) inv
  · rintro ⟨⟨⟨left,i⟩,⟨right,j⟩⟩,back,carry⟩ ⟨hleft,hright,hi,hend,hback⟩
    have ha : left = a := hleft
    have hb : right = b := hright
    subst left
    subst right
    have hij : i = j := hi
    subst j
    change i ≤ a.val.length at hend
    unfold feelite_decnum.radix_carry.combine_equal_width_loop.body
    dsimp only
    by_cases hi : i < a.val.length
    · have hj : i < b.val.length := by omega
      rw [zipSome a b i hi hj, Std.bind_ok]
      obtain ⟨low, next, run, numeric⟩ := word a.val[i] b.val[i] carry
      change (Std.bind (feelite_decnum.radix_carry.combine_word a.val[i] b.val[i] carry (LimbOp.ofSub sub))
        (fun (w,c) => (.ok (.cont
          (⟨⟨a,i+1⟩,⟨b,i+1⟩⟩,fun z =>
            back { z with fst := { z.fst with slice := z.fst.slice.setAtNat i w } },c)) :
              Result (ControlFlow W (Bool × Z))))) ⦃ _ ⦄
      rw [run, Std.bind_ok]
      change (.ok (.cont (⟨⟨a,i+1⟩,⟨b,i+1⟩⟩,fun z =>
        back { z with fst := { z.fst with slice := z.fst.slice.setAtNat i low } },next))
        : Result (ControlFlow W (Bool × Z))) ⦃ _ ⦄
      rw [WP.spec_ok]
      change (a = a ∧ b = b ∧ i+1 = i+1 ∧ i+1 ≤ a.val.length ∧ _) ∧
        a.val.length - (i+1) < a.val.length - i
      refine ⟨⟨rfl, rfl, rfl, by omega, ?_⟩, by omega⟩
      intro tail htail
      let upd : Z := { tail with fst := { tail.fst with slice := tail.fst.slice.setAtNat i low } }
      have uh : upd.fst.slice.val.length = a.val.length := by
        simpa only [upd, ← show ∀ v : Slice U64, v.length = v.val.length from fun _ => rfl,
          Slice.setAtNat_length] using htail
      obtain ⟨hlen,hvalue,hsame⟩ := hback upd uh
      refine ⟨hlen, ?_, ?_⟩
      · have hw : (back upd).fst.slice.val[i]! = low := by
          rw [hsame _ (Nat.le_refl _) hi]
          exact Slice.getElem!_Nat_setAtNat_eq _ _ _ (by change i < tail.fst.slice.val.length; rw [htail]; exact hi)
        change relation sub next (prefixValue (back upd).fst.slice.val (i+1))
          (prefixValue a.val (i+1)) (prefixValue b.val (i+1)) (radix ^ (i+1))
        simp only [prefixValue, hw, pow_succ]
        rw [getElem!_pos _ i hi, getElem!_pos _ i hj]
        exact advance_relation hvalue numeric
      · intro k hki hk
        change i+1 ≤ k at hki
        rw [hsame k (Nat.le_trans (Nat.le_succ _) hki) hk]
        exact Slice.getElem!_Nat_setAtNat_ne _ _ _ _ (by omega)
    · rw [zipNone a b i hi, Std.bind_ok]
      change (.ok (.done (carry,back ⟨⟨a,i⟩,⟨b,i⟩⟩))
        : Result (ControlFlow W (Bool × Z))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have he : i = a.val.length := by omega
      obtain ⟨hlen,hvalue,_⟩ := hback ⟨⟨a,i⟩,⟨b,i⟩⟩ rfl
      refine ⟨hlen, ?_⟩
      change relation sub carry (prefixValue (back ⟨⟨a,i⟩,⟨b,i⟩⟩).fst.slice.val i)
        (prefixValue a.val i) (prefixValue b.val i) (radix^i) at hvalue
      have hta : a.val.take i = a.val := by rw [he,List.take_length]
      have htb : b.val.take i = b.val := by rw [he,same,List.take_length]
      have hto : (back (⟨⟨a,i⟩,⟨b,i⟩⟩ : Z)).fst.slice.val.take i =
          (back (⟨⟨a,i⟩,⟨b,i⟩⟩ : Z)).fst.slice.val := by
        have hix : i = (back (⟨⟨a,i⟩,⟨b,i⟩⟩ : Z)).fst.slice.val.length := he.trans hlen.symm
        exact List.take_of_length_le (Nat.le_of_eq hix.symm)
      rw [prefixValue_eq _ _ (by omega), prefixValue_eq _ _ hend,
        prefixValue_eq _ _ (by omega), hto, hta, htb, he] at hvalue
      simpa only [he] using hvalue
  · exact ⟨rfl,rfl,rfl,Nat.zero_le _,fun _ h => ⟨h,by cases sub <;> simp [prefixValue,relation,bit],fun _ _ _ => rfl⟩⟩

private theorem result_exists {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ P ⦄) : ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem repaired_correct_for_mode
    (a b : Slice U64) (same : a.val.length = b.val.length) (sub : Bool)
    (word : WordArithmeticForMode feelite_decnum.radix_carry.combine_word sub) :
    ∃ carry out, feelite_decnum.radix_carry.combine_equal_width a b sub = .ok (carry,out) ∧
      out.val.length = a.val.length ∧
      if sub then wordsValue out.val + wordsValue b.val =
        wordsValue a.val + radix ^ a.val.length * bit carry
      else wordsValue out.val + radix ^ a.val.length * bit carry =
        wordsValue a.val + wordsValue b.val := by
  have hr := width_walk a b same sub word
  obtain ⟨⟨carry,out⟩, hrun,hll,hval⟩ := result_exists hr
  refine ⟨carry,out.fst.slice,?_ ,hll,hval⟩
  unfold feelite_decnum.radix_carry.combine_equal_width
    feelite_decnum.radix_carry.combine_equal_width.byOp Feelite.MutableSliceZip.init
    core.slice.Slice.iter_mut core.slice.Slice.iter
  have he : Slice.len a = Slice.len b := by
    apply (UScalar.eq_equiv ..).mpr
    exact same
  simp only [massert, he, ↓reduceIte, Std.bind_ok]
  change Std.bind (feelite_decnum.radix_carry.combine_equal_width_loop ⟨⟨a,0⟩,⟨b,0⟩⟩ id (LimbOp.ofSub sub) false) _ = _
  rw [hrun, Std.bind_ok]
  rfl

theorem repaired_correct (word : WordArithmetic feelite_decnum.radix_carry.combine_word)
    (a b : Slice U64) (same : a.val.length = b.val.length) (sub : Bool) :
    ∃ carry out, feelite_decnum.radix_carry.combine_equal_width a b sub = .ok (carry,out) ∧
      out.val.length = a.val.length ∧
      if sub then wordsValue out.val + wordsValue b.val =
        wordsValue a.val + radix ^ a.val.length * bit carry
      else wordsValue out.val + radix ^ a.val.length * bit carry =
        wordsValue a.val + wordsValue b.val :=
  repaired_correct_for_mode a b same sub (fun x y c => word x y c sub)

#print axioms repaired_correct
end Feelite.RadixCombineChecked
