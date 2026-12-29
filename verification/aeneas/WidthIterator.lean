import WidthCalls
import PrefixCount
import LiteralSequence

namespace Feelite.NumericWidth

open Aeneas Aeneas.Std
open WidthExtract.«syntax».token (numeric_width)
open NumberInputs (checked)
open ArithmeticLiteral (Numerals written Token)

noncomputable section

def ascii (b : U8) := decide (48 ≤ b.val ∧ b.val ≤ 57)

def whole (xs : List U8) := xs.takeWhile ascii

abbrev digitTest :=
  numeric_width.predicate.Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool

abbrev Iter := core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter U8) Unit

abbrev steps :=
  WidthExtract.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter U8) digitTest

abbrev scan := numeric_width.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8Usize.call

abbrev Ends {I : Type} (ops : core.iter.traits.iterator.Iterator I U8) := PrefixCount.Ends ops

def Counts {I : Type} (ops : core.iter.traits.iterator.Iterator I U8) : Prop :=
  ∀ it n, Ends ops it n → n ≤ Usize.max →
    ∃ size, WidthExtract.core.iter.traits.iterator.Iterator.count.default ops it = .ok size ∧
      size.val = n

def Counting := Counts steps

theorem ascii_eq (b : U8) : WidthExtract.core.num.U8.is_ascii_digit b = .ok (ascii b) := by
  unfold WidthExtract.core.num.U8.is_ascii_digit ascii
  have left : b ≥ 48#u8 ↔ 48 ≤ b.val := Iff.rfl
  have right : b ≤ 57#u8 ↔ b.val ≤ 57 := Iff.rfl
  split
  next nonzero =>
    have low := left.mp nonzero
    by_cases h : b ≤ 57#u8
    · simp [low, h, right.mp h]
    · simp [low, h, mt right.mpr h]
  next small => simp [mt left.mpr small]

def cursor := PrefixCount.cursor (T := U8) ()

private theorem matchesDigit (b : U8) : digitTest.call_mut () b = .ok (ascii b, ()) := by
  simp only [digitTest,
    numeric_width.predicate.Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool,
    numeric_width.predicate.Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool.call_mut, Std.bind_ok, ascii_eq]

theorem next (s : Slice U8) (i : ℕ) :
    steps.next (cursor s i) =
      if h : i < s.val.length then
        if ascii s.val[i] then .ok (some s.val[i], cursor s (i+1))
        else .ok (none, ⟨⟨s, i + 1⟩, true, ()⟩)
      else .ok (none, cursor s i) :=
  PrefixCount.next digitTest () ascii matchesDigit s i

theorem ends (s : Slice U8) (i : ℕ) (xs : List U8) (view : s.val.drop i = xs) :
    Ends steps (cursor s i) (whole xs).length :=
  PrefixCount.ends digitTest () ascii matchesDigit s i xs view

theorem scanned (lib : Counting) (s : Slice U8) :
    ∃ n, scan () s = .ok n ∧ n.val = (whole s.val).length := by
  have trace := ends s 0 s.val (List.drop_zero)
  have le := (List.takeWhile_prefix (l := s.val) ascii).length_le.trans s.property
  obtain ⟨n, result, same⟩ := lib _ _ trace le
  refine ⟨n, ?_, same⟩
  unfold scan numeric_width.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8Usize.call
  simp only [core.slice.Slice.iter, Std.bind_ok,
    core.iter.traits.iterator.Iterator.take_while.trait_default,
    core.iter.traits.iterator.Iterator.take_while.default]
  exact result

end
end Feelite.NumericWidth
