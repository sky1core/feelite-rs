import MeanQuotientRunSpec
import MeanQuotientRunBase

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix)
open DivisionProof (words_cons words_nil)
open AggregateDigitStreamSpec (Steps)
open AggregateDecimalExpansionSpec (Applied Decision)
open MeanQuotientRunSpec
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

theorem steps_unique {digit : AggregateDigitStreamSpec.DigitFn} {append : AggregateDigitStreamSpec.AppendFn} {D : U128} :
    ∀ {k : Nat} {w r v t v' t'},
    Steps digit append D k w r v t → Steps digit append D k w r v' t' → v = v' ∧ t = t' := by
  intro k
  induction k with
  | zero =>
    intro w r v t v' t' h h'
    cases h
    cases h'
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro w r v t v' t' h h'
    cases h with
    | succ hd ha hs =>
      cases h' with
      | succ hd' ha' hs' =>
        rw [hd] at hd'
        simp only [ok.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl⟩ := hd'
        rw [ha] at ha'
        simp only [ok.injEq] at ha'
        subst ha'
        exact ih hs hs'

theorem words_parity (v : List U64) :
    (v.head?.elim false fun x => decide (x.val % 2 = 1)) = decide (wordsValue v % 2 = 1) := by
  cases v with
  | nil => simp [words_nil]
  | cons x xs =>
    have even : radix * wordsValue xs % 2 = 0 := by
      rw [show radix = 2 * 2 ^ 63 by decide, Nat.mul_assoc]
      exact Nat.mul_mod_right ..
    have same : wordsValue (x :: xs) % 2 = x.val % 2 := by
      rw [words_cons, Nat.add_mod, even, Nat.add_zero, Nat.mod_mod]
    simp only [List.head?_cons, Option.elim_some, same]

theorem word_odd (x : U64) : ((1#u64 &&& x) != 0#u64) = decide (x.val % 2 = 1) := by
  have value : (1#u64 &&& x).val = x.val % 2 := by
    simp [UScalar.val_and, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h
  · have zero : (1#u64 &&& x) = 0#u64 := (UScalar.eq_equiv ..).mpr (by rw [value, h]; rfl)
    simp [zero, h]
  · have nonzero : (1#u64 &&& x) ≠ 0#u64 := fun z => by
      have := congrArg UScalar.val z
      rw [value, h] at this
      exact absurd this (by decide)
    simp [nonzero, h]

theorem first_run (p : Premises) (v : Buffer) :
    core.slice.Slice.first (alloc.vec.Vec.deref v) = ok v.val.head? := by
  rw [p.buffer.first]
  simp [alloc.vec.Vec.deref]

theorem odd_run (v : Buffer) :
    core.option.Option.is_some_and
      calculate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool v.val.head? () =
      ok (decide (wordsValue v.val % 2 = 1)) := by
  rw [← words_parity]
  cases v.val with
  | nil => rfl
  | cons x xs =>
    simp only [List.head?_cons, Option.elim_some, core.option.Option.is_some_and,
      calculate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once,
      Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand, Std.bind_ok, word_odd]

theorem odd_run_down (v : Buffer) :
    core.option.Option.is_some_and
      calculate.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool v.val.head? () =
      ok (decide (wordsValue v.val % 2 = 1)) := by
  rw [← words_parity]
  cases v.val with
  | nil => rfl
  | cons x xs =>
    simp only [List.head?_cons, Option.elim_some, core.option.Option.is_some_and,
      calculate.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once,
      Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand, Std.bind_ok, word_odd]

end Feelite.MeanQuotientRun
