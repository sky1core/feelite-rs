import NumberContractDefinitions

open Aeneas Aeneas.Std Result ControlFlow Error
open feelite.feelite_decnum

namespace Feelite.NumberMultiply

abbrev State := Iter × (Iter → Iter) × U64

/-- Value of the first n limbs, least-significant limb first. -/
def prefixValue (xs : List U64) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixValue xs n + xs[n]!.val * radix ^ n

def value (xs : List U64) : Nat := prefixValue xs xs.length

private def Inv (orig : Slice U64) (factor incoming : U64) (s : State) : Prop :=
  let (it, back, carry) := s
  it.slice = orig ∧ it.i ≤ orig.length ∧
  ∀ tail : Iter, tail.slice.length = orig.length →
    (back tail).slice.length = orig.length ∧
    prefixValue (back tail).slice.val it.i + carry.val * radix ^ it.i =
      prefixValue orig.val it.i * factor.val + incoming.val ∧
    ∀ j, it.i ≤ j → j < orig.length →
      (back tail).slice.val[j]! = tail.slice.val[j]!

private def Post (orig : Slice U64) (factor incoming : U64) (r : U64 × Iter) : Prop :=
  r.2.slice.length = orig.length ∧
  value r.2.slice.val + r.1.val * radix ^ orig.length =
    value orig.val * factor.val + incoming.val

private theorem carry_step {p q k a b l h f c x : Nat}
    (hp : p + c * k = q * f + x)
    (hl : l + h * b = a * f + c) :
    (p + l * k) + h * (k * b) = (q + a * k) * f + x := by
  calc
    _ = p + (l + h * b) * k := by ring
    _ = p + (a * f + c) * k := by rw [hl]
    _ = (p + c * k) + (a * k) * f := by ring
    _ = _ := by rw [hp]; ring

private theorem loop_correct (hmul : IntrinsicContract)
    (orig : Slice U64) (factor incoming : U64) :
    radix_carry.multiply_add_loop ⟨orig, 0⟩ id factor incoming
      ⦃ Post orig factor incoming ⦄ := by
  unfold radix_carry.multiply_add_loop
  apply loop.spec_decr_nat (fun s : State => orig.length - s.1.i)
    (Inv orig factor incoming) (Post orig factor incoming)
  · rintro ⟨it, back, carry⟩ ⟨hsl, hle, hb⟩
    unfold radix_carry.multiply_add_loop.body
    apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
    rintro ⟨o, it1, next_back⟩ ⟨hs, hn, ho⟩
    simp only [uncurry]
    cases o with
    | none =>
      obtain ⟨hend, -⟩ := ho
      have iend : it.i = orig.length := by rw [hsl] at hend; omega
      obtain ⟨hlen, heq, -⟩ := hb it1 (congrArg Slice.length (hs.trans hsl))
      simp only [WP.spec_ok, hn, Post]
      exact ⟨hlen, by simpa [value, hlen, iend] using heq⟩
    | some word =>
      obtain ⟨hlt, hw, hi, hback⟩ := ho
      obtain ⟨low, high, hrun, harith⟩ := hmul word factor carry
      have hlt' : it.i < orig.length := by simpa only [hsl] using hlt
      dsimp only
      rw [hrun]
      simp only [Std.bind_ok]
      change (ok (.cont (it1, (fun im => back (next_back im (some low))), high)) : Result (ControlFlow State (U64 × Iter))) ⦃ _ ⦄
      simp only [WP.spec_ok, hback, Inv]
      refine ⟨⟨hs.trans hsl, by omega, ?_⟩, by omega⟩
      intro tail htail
      let upd : Iter := { tail with slice := tail.slice.setAtNat it.i low }
      have hupd : upd.slice.length = orig.length := by simp [upd, htail]
      obtain ⟨hlen, hp, hsame⟩ := hb upd hupd
      refine ⟨hlen, ?_, ?_⟩
      · have hslot : (back upd).slice.val[it.i]! = low := by
          rw [hsame _ (Nat.le_refl _) hlt']
          exact (by
            have := Slice.getElem!_Nat_setAtNat tail.slice it.i it.i low
              (by simpa only [htail] using hlt')
            simpa [upd] using this)
        rw [hi, prefixValue, prefixValue, hslot, pow_succ]
        rw [hsl] at hw
        rw [← hw]
        exact carry_step hp harith
      · intro j hj hjl
        rw [hsame j (by omega) hjl]
        have hne : j ≠ it.i := by omega
        have := Slice.getElem!_Nat_setAtNat tail.slice it.i j low
          (by simpa only [htail] using hlt')
        simpa [upd, hne] using this
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    intro tail htail
    exact ⟨htail, by simp [prefixValue], fun _ _ _ => rfl⟩

theorem multiply_add_correct (hmul : IntrinsicContract)
    (words : Slice U64) (factor incoming : U64) :
    ∃ carry out, radix_carry.multiply_add words factor incoming = .ok (carry, out) ∧
      out.length = words.length ∧
      value out.val + carry.val * (2 : Nat) ^ (64 * words.length) =
        value words.val * factor.val + incoming.val := by
  unfold radix_carry.multiply_add
  simp only [core.slice.Slice.iter_mut, Std.bind_ok]
  change ∃ carry out,
    (radix_carry.multiply_add_loop ⟨words, 0⟩ id factor incoming >>= fun (c, it) =>
      .ok (c, it.slice)) = .ok (carry, out) ∧ _
  have hl := loop_correct hmul words factor incoming
  cases he : radix_carry.multiply_add_loop ⟨words, 0⟩ id factor incoming with
  | ret r =>
    have hp : Post words factor incoming r := by
      rw [he] at hl
      simpa only [WP.spec_ok] using hl
    refine ⟨r.1, r.2.slice, ?_, hp.1, by simpa [radix, pow_mul] using hp.2⟩
    change Std.bind (.ok r) _ = _
    rw [Std.bind_ok]
  | vis _ _ => rw [he] at hl; simp only [WP.spec_vis] at hl
  | div => rw [he] at hl; simp only [WP.spec_div] at hl

#print axioms carry_step
#print axioms loop_correct
#print axioms multiply_add_correct

end Feelite.NumberMultiply
