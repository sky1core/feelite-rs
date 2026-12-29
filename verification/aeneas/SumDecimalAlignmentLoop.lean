import SumDecimalAlignmentStep

namespace Feelite.SumDecimalAlignment

open Aeneas Aeneas.Std Result ControlFlow
open SumDecimalAlignmentSpec
open DivisionCorePremises (wordsValue)
open feelite_decnum

private theorem chunk_budget {u n d : Nat} (pos : 0 < d) (h : u + count d ≤ n) :
    u < n ∧ u + 1 + count (d - min d 19) ≤ n := by
  unfold count at *
  omega

theorem scaling : ScaleStatement := by
  intro c words used places full room
  let total := wordsValue (words.val.take used.val) * 10 ^ places.val
  let inv (st : Words × Usize × U64) : Prop :=
    st.1.val.length = words.val.length ∧ Full st.1.val st.2.1.val ∧
    st.2.1.val + count st.2.2.val ≤ st.1.val.length ∧
    wordsValue (st.1.val.take st.2.1.val) * 10 ^ st.2.2.val = total
  let post (out : Usize × U64 × Words) : Prop :=
    out.2.1 = 0#u64 ∧ out.2.2.val.length = words.val.length ∧ Full out.2.2.val out.1.val ∧
    wordsValue (out.2.2.val.take out.1.val) = total
  have hloop : decimal_limb.scale_words_loop words used places ⦃ post ⦄ := by
    unfold decimal_limb.scale_words_loop
    apply loop.spec_decr_nat (fun st : Words × Usize × U64 => st.2.2.val) inv post
    · rintro ⟨s, u, d⟩ ⟨len, h, fit, value⟩
      dsimp only [Prod.fst, Prod.snd] at len h fit value ⊢
      by_cases zero : d = 0#u64
      · subst d
        have doneStep : decimal_limb.scale_words_loop.body s u 0#u64 = .ok (done (u, 0#u64, s)) := by
          simp only [decimal_limb.scale_words_loop.body, bne_self_eq_false, Bool.false_eq_true,
            ite_false]
        rw [doneStep, WP.spec_ok]
        exact ⟨rfl, len, h, by simpa only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one] using value⟩
      have pos : 0 < d.val := Nat.pos_of_ne_zero (fun hz => zero ((UScalar.eq_equiv d 0#u64).2 hz))
      have budget := chunk_budget pos fit
      obtain ⟨t, v, r, run, len', used', left, h', product⟩ := advance c s u d h budget.1 pos
      rw [run, WP.spec_ok]
      refine ⟨⟨len'.trans len, h', ?_, ?_⟩, ?_⟩
      · change v.val + count r.val ≤ t.val.length
        rw [left, len']
        exact le_trans (Nat.add_le_add_right used' _) budget.2
      · change wordsValue (t.val.take v.val) * 10 ^ r.val = total
        rw [product, Nat.mul_assoc, ← Nat.pow_add, show min d.val 19 + r.val = d.val by omega]
        exact value
      · change r.val < d.val
        omega
    · exact ⟨rfl, full, room, rfl⟩
  obtain ⟨⟨v, carry, out⟩, run, zero, len, h, value⟩ := DivisionProof.checked hloop
  change carry = 0#u64 at zero
  subst carry
  refine ⟨v, out, ?_, len, h, value⟩
  rw [decimal_limb.scale_words, run, Std.bind_ok]
  rfl

end Feelite.SumDecimalAlignment
