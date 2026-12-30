import SignedSumAccumulatorSpec

namespace Feelite.AddToSign

open Aeneas.Std
open SignedSumAccumulatorSpec (signed)
open DivisionCorePremises (wordsValue)

def Order (a b : List U64) (left right reversed : Bool) : Prop :=
  reversed = decide ((if left != right then compare (wordsValue a) (wordsValue b)
    else compare a.length b.length) = Ordering.lt)

theorem magnitude (a b : List U64) (left right rev : Bool)
    (h : Order a b left right rev) (different : (left != right) = true) :
    (if rev then wordsValue a else wordsValue b) ≤ (if rev then wordsValue b else wordsValue a) := by
  unfold Order at h
  rw [different] at h
  simp only [↓reduceIte, Nat.compare_eq_lt] at h
  cases rev with
  | false =>
    have notLess : ¬ wordsValue a < wordsValue b := by simpa using h
    exact Nat.le_of_not_gt notLess
  | true =>
    have less : wordsValue a < wordsValue b := by simpa using h
    exact Nat.le_of_lt less

theorem combine (a b out : List U64) (left right rev : Bool)
    (value : if left != right then
      wordsValue out + (if rev then wordsValue a else wordsValue b) =
        (if rev then wordsValue b else wordsValue a)
      else wordsValue out = wordsValue a + wordsValue b) :
    signed out (!out.isEmpty && if rev then right else left) = signed a left + signed b right := by
  have zero : wordsValue ([] : List U64) = 0 := rfl
  cases left <;> cases right <;> cases rev <;> cases out <;>
    simp [signed, zero] at value ⊢ <;> omega


end Feelite.AddToSign

#print axioms Feelite.AddToSign.magnitude
#print axioms Feelite.AddToSign.combine
