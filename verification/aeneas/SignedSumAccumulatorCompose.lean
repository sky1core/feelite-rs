import SignedSumAccumulatorSpec
import SumDecimalAlignmentProof

namespace Feelite.SignedSumAccumulator

open Aeneas Aeneas.Std
open SignedSumAccumulatorSpec
open SumDecimalAlignmentSpec (Words count)
open DivisionSpec (decimalValue)
open DivisionCorePremises (wordsValue)
open feelite_decnum.wide (Wide WideRead)

private theorem prepare (c : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted) (input : Words) (neg : Bool) (d : U64)
    (work : Words) (hn : Normal input.val)
    (cap : input.val.length + count d.val < Usize.max)
    (room : d.val ≠ 0 → work.val.length = input.val.length + count d.val) :
    ∃ rhs, Prepared input d work rhs ∧ Normal rhs.val ∧ rhs.val.length < Usize.max ∧
      signed rhs.val neg = signed input.val neg * 10 ^ d.val := by
  by_cases z : d = 0#u64
  · subst d
    refine ⟨input, ?_, hn, Nat.lt_of_le_of_lt (Nat.le_add_right ..) cap, ?_⟩
    · simp [Prepared]
    · rw [show (0#u64).val = 0 from rfl, pow_zero, mul_one]
  have size := room (fun h => z ((UScalar.eq_equiv d 0#u64).2 h))
  obtain ⟨u, out, run, len, fit, product, _, last⟩ :=
    SumDecimalAlignment.statement c input d work size.ge
  let rhs := Slice.from (out.val.take u.val)
    (by rw [List.length_take_of_le fit]; exact fit.trans out.property)
  have chosen : rhs.val = out.val.take u.val := Slice.from_val ..
  refine ⟨rhs, ?_, ?_, ?_, ?_⟩
  · rw [Prepared, ite_eq_right z]
    exact ⟨u, out, run, fit, chosen⟩
  · rw [chosen]
    exact last
  · rw [chosen, List.length_take_of_le fit]
    exact lt_of_le_of_lt fit (by rw [len, size]; exact cap)
  · cases neg <;> simp [signed, chosen, product]

private theorem value_at (v : Wide) (e : I64) (h : v.words.val = [] ∨ v.exponent = e) :
    value v = decimalValue (signed v.words.val v.negative) e.val := by
  rcases h with hz | he
  · simp [value, hz, signed, decimalValue]
  · rw [value, he]

private theorem decimal_add (x y e : Int) :
    decimalValue (x + y) e = decimalValue x e + decimalValue y e := by
  have eq (v : Int) : decimalValue v e = (v : ℚ) * (10 : ℚ) ^ e := by
    by_cases h : v = 0 <;> simp [decimalValue, h]
  simp only [eq, Int.cast_add, add_mul]

theorem composed (add : AddStatement) : Statement := by
  intro c ops a b ha hb hsort small base delta widthBound cap
  obtain ⟨plan, run, hp, he⟩ :=
    SumDecimalAlignment.shift ⟨a.words.slice, a.exponent, a.negative⟩ b hsort
  change plan.exponent = base at hp
  have hd : plan.right_shift.val = delta := by
    unfold delta
    rw [← hp]
    omega
  refine ⟨plan, run, hp, hd, ?_⟩
  intro work hw
  have width : b.words.val.length + count plan.right_shift.val < Usize.max := by
    rw [hd]
    exact cap
  have room : plan.right_shift.val ≠ 0 →
      work.val.length = b.words.val.length + count plan.right_shift.val := by
    rw [hd]
    exact hw
  obtain ⟨rhs, hprep, hnorm, hsize, product⟩ :=
    prepare c b.words b.negative plan.right_shift work hb width room
  have left : a.words.val = [] ∨ a.exponent = plan.exponent := by
    by_cases h : a.words.val = []
    · exact Or.inl h
    · exact Or.inr (by rw [hp]; simp only [base, ite_eq_right h])
  obtain ⟨out, hrun, hcanon, hsum⟩ :=
    add ops a plan.exponent ⟨rhs, b.negative⟩ ha hnorm small hsize left
  refine ⟨rhs, out, hprep, hnorm, hrun, hp ▸ hcanon, ?_⟩
  have chosen : out.words.val = [] ∨ out.exponent = plan.exponent := by
    by_cases h : out.words.val = []
    · exact Or.inl h
    · exact Or.inr (by simpa only [ite_eq_right h] using hcanon.2)
  change signed out.words.val out.negative =
    signed a.words.val a.negative + signed rhs.val b.negative at hsum
  rw [value_at out _ chosen, value_at a _ left, hsum, product, decimal_add,
    SumDecimalAlignment.exact_value _ _ _ _ he]

end Feelite.SignedSumAccumulator
