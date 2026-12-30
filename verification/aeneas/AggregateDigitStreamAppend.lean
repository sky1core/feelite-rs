import AggregateDigitStreamSpec
import DivisionCarry

namespace Feelite.AggregateDigitStream

open Aeneas Aeneas.Std
open AggregateDigitStreamSpec
open DivisionCorePremises (wordsValue wordsValue_lt radix)
open DivisionProof (checked multiply_add_correct words_append words_cons words_nil)
open feelite_decnum.fixed_division.mean_quotient (append_stream_digit)

theorem satisfiable : Satisfiable := by
  obtain ⟨d, std, _⟩ := DivisionCorePremises.premisesJointlySatisfiable
  exact ⟨d.carryingMulAdd, std.carryingMulAdd⟩

theorem append_correct : AppendStatement := by
  intro mul w x len _
  obtain ⟨carry, out, run, size, value⟩ :=
    multiply_add_correct mul w.slice 10#u64 x
  change out.val.length = w.val.length at size
  change wordsValue out.val + carry.val * radix ^ w.val.length =
    wordsValue w.val * 10 + x.val at value
  rw [Nat.mul_comm (wordsValue w.val) 10] at value
  simp only [append_stream_digit, alloc.vec.Vec.deref_mut, Std.lift, Std.bind_ok]
  change ∃ y, Std.bind (feelite_decnum.radix_carry.multiply_add w.slice 10#u64 x)
    (fun (c, s) => if c != 0#u64 then alloc.vec.Vec.push ⟨s⟩ c else .ok ⟨s⟩) =
      .ok y ∧ _
  rw [run, Std.bind_ok]
  dsimp only
  by_cases h : carry = 0#u64
  · subst carry
    simp only [show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] at value
    have fits := wordsValue_lt out.val
    rw [size, value] at fits
    rw [ite_eq_left fits]
    exact ⟨_, rfl, value, size⟩
  · have nonzero : carry.val ≠ 0 := fun he => h ((UScalar.eq_equiv ..).mpr he)
    have big : ¬ 10 * wordsValue w.val + x.val < radix ^ w.val.length := by
      rw [← value]
      exact not_lt_of_ge ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nonzero)).trans
        (Nat.le_add_left _ _))
    let v : Words := ⟨out⟩
    have room : v.val.length < Usize.max := size.trans_lt len
    obtain ⟨res, pushed, data⟩ := checked (alloc.vec.Vec.push_spec v carry room)
    change res.val = out.val ++ [carry] at data
    rw [ite_eq_left (bne_iff_ne.mpr h), ite_eq_right big]
    refine ⟨res, pushed, ?_, ?_⟩
    · rw [data, words_append, words_cons, words_nil, Nat.mul_zero, Nat.add_zero, size,
        Nat.mul_comm _ carry.val]
      exact value
    · rw [data, List.length_append, size]
      rfl

end Feelite.AggregateDigitStream
