import DivisionWordProofs

namespace Feelite.DivisionProof
open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises DivisionSpec
open feelite_decnum

private abbrev Iter := core.slice.iter.IterMut U64
private abbrev WalkState := Iter × (Iter → Iter) × U64

private def prefixValue (xs : List U64) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixValue xs n + xs[n]!.val * radix ^ n

private theorem prefixValue_eq (xs : List U64) (n : Nat) (h : n ≤ xs.length) :
    prefixValue xs n = wordsValue (xs.take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < xs.length := by omega
    rw [prefixValue, ih (by omega), List.take_succ_eq_append_getElem hn, words_append]
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn), getElem!_pos, hn, Nat.mul_comm]

private theorem carry_step {p q k a b l h f c x : Nat}
    (hp : p + c * k = q * f + x)
    (hl : l + h * b = a * f + c) :
    (p + l * k) + h * (k * b) = (q + a * k) * f + x := by
  calc
    _ = p + (l + h * b) * k := by ring
    _ = p + (a * f + c) * k := by rw [hl]
    _ = (p + c * k) + (a * k) * f := by ring
    _ = _ := by rw [hp]; ring

private theorem walk_correct {β : Type}
    (orig : Slice U64) (initial : U64) (factor : Nat) (allowed : U64 → Prop)
    (valid : allowed initial)
    (step : U64 → U64 → Result (U64 × U64))
    (stepCorrect : ∀ word carry, allowed carry →
      step word carry ⦃ low high => allowed high ∧
        low.val + high.val * radix = word.val * factor + carry.val ⦄)
    (finish : U64 → Iter → (Iter → Iter) → β)
    (post : β → Prop)
    (finishCorrect : ∀ carry it back, allowed carry →
      (back it).slice.length = orig.length →
      wordsValue (back it).slice.val + carry.val * radix ^ orig.length =
        wordsValue orig.val * factor + initial.val →
      post (finish carry it back)) :
    loop (fun (it, back, carry) => do
      let (o, next, update) ← core.slice.iter.IteratorIterMut.next it
      match o with
      | none => .ok (.done (finish carry next (fun tail => back (update tail none))))
      | some word =>
        let (low, high) ← step word carry
        .ok (.cont (next, fun tail => back (update tail (some low)), high)))
      ((⟨orig, 0⟩, id, initial) : WalkState) ⦃ post ⦄ := by
  let inv (s : WalkState) : Prop :=
    let (it, back, carry) := s
    it.slice = orig ∧ it.i ≤ orig.length ∧ allowed carry ∧
    ∀ tail : Iter, tail.slice.length = orig.length →
      (back tail).slice.length = orig.length ∧
      prefixValue (back tail).slice.val it.i + carry.val * radix ^ it.i =
        prefixValue orig.val it.i * factor + initial.val ∧
      ∀ j, it.i ≤ j → j < orig.length →
        (back tail).slice.val[j]! = tail.slice.val[j]!
  apply loop.spec_decr_nat (fun s : WalkState => orig.length - s.1.i) inv post
  · rintro ⟨it, back, carry⟩ ⟨hsl, hle, hc, hb⟩
    apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
    rintro ⟨o, it1, update⟩ ⟨hs, hn, ho⟩
    cases o with
    | none =>
      have iend : it.i = orig.length := by rw [hsl] at ho; omega
      obtain ⟨hlen, hval, _⟩ := hb it1 (congrArg Slice.length (hs.trans hsl))
      change (.ok (.done (finish carry it1 (fun tail => back (update tail none)))) :
        Result (ControlFlow WalkState β)) ⦃ _ ⦄
      simp only [WP.spec_ok, hn]
      apply finishCorrect _ _ _ hc hlen
      have h₁ : it.i ≤ (back it1).slice.val.length := by simpa only [hlen] using hle
      rw [prefixValue_eq _ _ h₁, prefixValue_eq _ _ hle, iend] at hval
      have heq : (back it1).slice.val.length = orig.val.length := hlen
      have hTake : List.take orig.length (back it1).slice.val = (back it1).slice.val := by
        change List.take orig.val.length _ = _
        rw [← heq, List.take_length]
      rw [hTake, show orig.length = orig.val.length from rfl, List.take_length] at hval
      exact hval
    | some word =>
      obtain ⟨hlt, hw, hi, hback⟩ := ho
      apply WP.spec_bind (stepCorrect word carry hc)
      rintro ⟨low, high⟩ ⟨validHigh, harith⟩
      have hlt' : it.i < orig.length := by simpa only [hsl] using hlt
      change (.ok (.cont (it1, (fun tail => back (update tail (some low))), high)) :
        Result (ControlFlow WalkState β)) ⦃ _ ⦄
      simp only [WP.spec_ok, hback, inv]
      refine ⟨⟨hs.trans hsl, by omega, validHigh, ?_⟩, by omega⟩
      intro tail htail
      let upd : Iter := { tail with slice := tail.slice.setAtNat it.i low }
      have hupd : upd.slice.length = orig.length := by simp [upd, htail]
      obtain ⟨hlen, hp, hsame⟩ := hb upd hupd
      refine ⟨hlen, ?_, ?_⟩
      · have hslot : (back upd).slice.val[it.i]! = low := by
          rw [hsame _ (Nat.le_refl _) hlt']
          have hset := Slice.getElem!_Nat_setAtNat tail.slice it.i it.i low
            (by simpa only [htail] using hlt')
          simpa [upd] using hset
        rw [hi, prefixValue, prefixValue, hslot, pow_succ]
        rw [hsl] at hw
        rw [← hw]
        exact carry_step hp harith
      · intro j hj hjl
        rw [hsame j (by omega) hjl]
        have hne : j ≠ it.i := by omega
        have hset := Slice.getElem!_Nat_setAtNat tail.slice it.i j low
          (by simpa only [htail] using hlt')
        simpa [upd, hne] using hset
  · refine ⟨rfl, Nat.zero_le _, valid, ?_⟩
    intro tail htail
    exact ⟨htail, by simp [prefixValue], fun _ _ _ => rfl⟩

theorem multiply_add_correct
    (mul : ∀ a b c : U64, ∃ low high,
      feelite_decnum.core.num.U64.carrying_mul_add a b c 0#u64 = .ok (low, high) ∧
      low.val + high.val * radix = a.val * b.val + c.val)
    (s : Slice U64) (factor init : U64) :
    ∃ carry out, radix_carry.multiply_add s factor init = .ok (carry, out) ∧
      out.val.length = s.val.length ∧
      wordsValue out.val + carry.val * radix ^ s.val.length =
        wordsValue s.val * factor.val + init.val := by
  unfold radix_carry.multiply_add
  simp only [core.slice.Slice.iter_mut, Std.bind_ok]
  have w := walk_correct s init factor.val (fun _ => True) trivial
    (fun word carry => feelite_decnum.core.num.U64.carrying_mul_add word factor carry 0#u64)
    (fun word carry _ => by
      obtain ⟨lo, hi, h, hv⟩ := mul word factor carry
      rw [h, WP.spec_ok]
      exact ⟨trivial, hv⟩)
    (fun carry it back => (carry, back it))
    (fun (carry, it) => it.slice.val.length = s.val.length ∧
      wordsValue it.slice.val + carry.val * radix ^ s.val.length =
        wordsValue s.val * factor.val + init.val)
    (fun _ _ _ _ hl hv => ⟨hl, hv⟩)
  obtain ⟨⟨carry, it⟩, hr, hl, hv⟩ := checked w
  change (radix_carry.multiply_add_loop ⟨s, 0⟩ id factor init) = .ok (carry, it) at hr
  change ∃ carry out, Std.bind (radix_carry.multiply_add_loop ⟨s, 0⟩ id factor init)
    (fun z => .ok (z.1, z.2.slice)) = .ok (carry, out) ∧ _
  rw [hr, Std.bind_ok]
  exact ⟨carry, it.slice, rfl, hl, hv⟩

theorem val_and_one (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  change (x.bv &&& (1 : BitVec 64)).toNat = x.bv.toNat % 2
  simp

private def doubleWord (x carry : U64) : Result (U64 × U64) := do
  let top ← x >>> 63#i32
  let lo ← x <<< 1#i32
  .ok (lo ||| carry, top)

private theorem doubleWord_correct (x carry : U64) (hc : carry.val ≤ 1) :
    doubleWord x carry ⦃ low high => high.val ≤ 1 ∧
      low.val + high.val * radix = x.val * 2 + carry.val ⦄ := by
  unfold doubleWord
  apply WP.spec_bind (U64.ShiftRight_IScalar_spec x 63#i32 (by decide) (by decide))
  intro top htop
  apply WP.spec_bind (U64.ShiftLeft_IScalar_spec x 1#i32 (by decide) (by decide))
  intro lo hlo
  simp only [WP.spec_ok]
  have hx := U64.lt_succ_max x
  have ht : top.val = x.val / 2^63 := htop.1.trans (Nat.shiftRight_eq_div_pow ..)
  have hl : lo.val = (x.val * 2) % radix := hlo.1.trans (by
    rw [Nat.shiftLeft_eq]
    change x.val * 2 % U64.size = x.val * 2 % radix
    rw [show U64.size = radix by simp [U64.size, U64.numBits, radix]])
  have hc' : (lo ||| carry).val = lo.val + carry.val := by
    change lo.bv.toNat ||| carry.bv.toNat = _
    change lo.val ||| carry.val = _
    have hdiv : lo.val = (lo.val / 2) <<< 1 := by
      rw [Nat.shiftLeft_eq, hl]
      unfold radix
      omega
    conv_lhs => rw [hdiv]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 1) (by omega : carry.val < 2 ^ 1), ← hdiv]
  change top.val ≤ 1 ∧ (lo ||| carry).val + top.val * radix = x.val * 2 + carry.val
  rw [hc', ht, hl]
  unfold radix
  change x.val < 2^64 at hx
  omega

theorem shift_remainder_correct (a : feelite_decnum.Uint256) (incoming : U64)
    (hi : incoming.val ≤ 1) :
    ∃ carry tail back,
      fixed_division.restoring_limb_div_rem_loop0_loop0_loop0 ⟨a.to_slice, 0⟩ id incoming =
        .ok (carry, tail, back) ∧
      carry.val ≤ 1 ∧ (back tail).slice.val.length = 4 ∧
      wordsValue (back tail).slice.val + carry.val * capacity =
        DivisionSpec.coefficientValue a * 2 + incoming.val := by
  let s := a.to_slice
  have w := walk_correct s incoming 2 (fun c => c.val ≤ 1) hi doubleWord doubleWord_correct
    (fun carry it back => (carry, it, back))
    (fun (carry, it, back) => carry.val ≤ 1 ∧ (back it).slice.val.length = s.val.length ∧
      wordsValue (back it).slice.val + carry.val * radix ^ s.val.length =
        wordsValue s.val * 2 + incoming.val)
    (fun _ _ _ hc hl hv => ⟨hc, hl, hv⟩)
  have hb (it : Iter) (back : Iter → Iter) (carry : U64) :
      (do
        let (o, next, update) ← core.slice.iter.IteratorIterMut.next it
        match o with
        | none => .ok (.done (carry, next, fun t => back (update t none)))
        | some word =>
          let (low, high) ← doubleWord word carry
          .ok (.cont (next, fun t => back (update t (some low)), high))) =
      fixed_division.restoring_limb_div_rem_loop0_loop0_loop0.body it back carry := by
    unfold fixed_division.restoring_limb_div_rem_loop0_loop0_loop0.body
    congr 1
    funext x
    obtain ⟨o, next, update⟩ := x
    cases o <;> simp [doubleWord, Std.lift]
  simp_rw [hb] at w
  obtain ⟨⟨carry, tail, back⟩, h, hc, hl, hv⟩ := checked w
  exact ⟨carry, tail, back, h, hc, hl.trans (uint256_slice_length a),
    by
      change wordsValue (back tail).slice.val + carry.val * radix ^ 4 = _
      simpa only [s, uint256_slice_length, slice_array_val, uint256_length, coefficient_words] using hv⟩

end Feelite.DivisionProof
