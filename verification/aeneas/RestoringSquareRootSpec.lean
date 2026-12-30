import DivisionCorePremises
import Batteries.Tactic.OpenPrivate

namespace Feelite.RestoringSquareRootSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue WordIter RevWordIter CombineFn rPositionModel mapOrModel cmpRevWords)
open private extractedMapOr extractedRPosition extractedIterCmp from DivisionCorePremises

abbrev Words := Slice U64
abbrev Outputs := Words × Words × Words
abbrev Kernel := Words → Words → Words → Words → Result Outputs
abbrev Iter := core.slice.iter.IterMut U64

structure Inputs (input root remainder trial : Words) : Prop where
  index : input.val.length * 32 ≤ Usize.max
  room : input.val.length ≤ 2 * root.val.length
  wider : root.val.length < remainder.val.length
  equal : remainder.val.length = trial.val.length
  rootZero : wordsValue root.val = 0
  remainderZero : wordsValue remainder.val = 0

structure Correct (input root remainder trial : Words) (out : Outputs) : Prop where
  rootLength : out.1.val.length = root.val.length
  remainderLength : out.2.1.val.length = remainder.val.length
  trialLength : out.2.2.val.length = trial.val.length
  exact : wordsValue input.val = wordsValue out.1.val ^ 2 + wordsValue out.2.1.val
  bound : wordsValue out.2.1.val ≤ 2 * wordsValue out.1.val
  floor : wordsValue out.1.val ^ 2 ≤ wordsValue input.val ∧
    wordsValue input.val < (wordsValue out.1.val + 1) ^ 2

def Target (kernel : Kernel) : Prop :=
  ∀ input root remainder trial, Inputs input root remainder trial →
    ∃ out, kernel input root remainder trial = .ok out ∧ Correct input root remainder trial out

structure Dependencies where
  rPosition : WordIter → Result (Option Usize × WordIter)
  mapOr : Option Usize → Result Usize
  intoIter : Words → Result (Iter × (Iter → Words))
  iterCmp : RevWordIter → RevWordIter → Result Ordering
  orderingEq : Ordering → Ordering → Result Bool
  subtract : CombineFn

structure ContractsFor (d : Dependencies) : Prop where
  rPosition : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, d.rPosition it = .ok (i, rest)
  mapOr : d.mapOr none = .ok 0#usize ∧
    ∀ i, i.val < Usize.max → d.mapOr (some i) = mapOrModel (some i)
  intoIter : ∀ s, d.intoIter s = core.slice.Slice.iter_mut s
  iterCmp : ∀ a b : WordIter, a.i = 0 → b.i = 0 →
    a.slice.val.length = b.slice.val.length → d.iterCmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩
  orderingEq : ∀ a b, d.orderingEq a b = .ok (decide (a = b))
  subtract : ∀ a b, a.val.length = b.val.length → wordsValue b.val ≤ wordsValue a.val →
    ∃ out, d.subtract a b .Subtract = .ok (false, out) ∧ out.val.length = a.val.length ∧
      wordsValue out.val + wordsValue b.val = wordsValue a.val

noncomputable def extracted : Dependencies where
  rPosition := extractedRPosition
  mapOr := extractedMapOr
  intoIter := feelite_decnum.MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  iterCmp := extractedIterCmp
  orderingEq := feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
  subtract := feelite_decnum.radix_carry.combine_equal_width.byOp

def Satisfiable : Prop := ∃ d, ContractsFor d

def Statement : Prop :=
  ContractsFor extracted → Target feelite_decnum.fixed_sqrt.restoring_root_into

end Feelite.RestoringSquareRootSpec
