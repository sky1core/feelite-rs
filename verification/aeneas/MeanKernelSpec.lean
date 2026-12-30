import MeanQuotientRunSpec
import StoredResultSpec
import Batteries.Tactic.OpenPrivate

namespace Feelite.MeanKernelSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue WordIter DivWordFn rPositionModel)
open MeanQuotientRunSpec (word NonZeroFor BufferFor)
open private extractedRPosition from DivisionCorePremises
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

abbrev Buffer := alloc.vec.Vec U64

theorem scratch_fits (words : alloc.vec.Vec U64) :
    (List.replicate (if 4 < words.val.length then words.val.length else 4) 0#u64).length ≤
      Usize.max := by
  rw [List.length_replicate]
  split
  · exact words.property
  · scalar_tac

noncomputable def finishModel (words : Buffer) (exponent : I64) (negative : Bool) :=
  fixed_exact.normalized.normalize_words words (alloc.vec.Vec.len words)
    (core.convert.num.FromI128I64.from exponent) negative

structure ContractsFor {N : Type} (search : WordIter → Result (Option Usize × WordIter))
    (absDiff : I64 → I64 → Result U64) (fromU32 : U32 → Result I64)
    (multiply : AggregateDigitStreamSpec.MulAddFn)
    (get : N → Result U64) (new : U64 → Result (Option N))
    (reserve truncate : Buffer → Usize → Result Buffer) (first : Slice U64 → Result (Option U64))
    (isGt isEq : Ordering → Result Bool) (zeros : U64 → Result U32) (divide : DivWordFn)
    (separate : Slice U64 → U64 → Slice U64 → Result (U64 × Slice U64))
    (firstMut : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T))) : Prop where
  search : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, search it = .ok (i, rest)
  absDiff : ∀ x y, ∃ z, absDiff x y = .ok z ∧ z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x, ∃ z, fromU32 x = .ok z ∧ z.val = (x.val : Int)
  multiply : AggregateDigitStreamSpec.MulAdd multiply
  nonzero : NonZeroFor get new
  buffer : BufferFor reserve truncate first
  isGt : ∀ o, isGt o = .ok (decide (o = .gt))
  isEq : ∀ o, isEq o = .ok (decide (o = .eq))
  zeros : ∀ w : U64, ∃ n : U32, zeros w = .ok n ∧ n.val ≤ 64 ∧
    ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ n.val
  divide : ∀ (words : Slice U64) (d : U64), 0 < d.val →
    ∃ r q, divide words d = .ok (r, q) ∧ q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val
  separate : ∀ (words out : Slice U64) (d : U64), 0 < words.val.length →
    (∃ k : Nat, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k) → words.val.length ≤ out.val.length →
    ∃ r written, separate words d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧
      wordsValue words.val = wordsValue (written.val.take words.val.length) * d.val + r.val ∧
      r.val < d.val
  firstMut : ∀ {T : Type} (s : Slice T), ∃ write, firstMut s = .ok (s.val.head?, write) ∧
    match s.val.head? with
    | none => write none = s
    | some _ => ∀ v, write (some v) = s.setAtNat 0 v

/-- One interpretation of the operations satisfies `ContractsFor`. -/
def Satisfiable : Prop :=
  ∃ (N : Type) (search : WordIter → Result (Option Usize × WordIter))
    (absDiff : I64 → I64 → Result U64) (fromU32 : U32 → Result I64)
    (multiply : AggregateDigitStreamSpec.MulAddFn)
    (get : N → Result U64) (new : U64 → Result (Option N))
    (reserve truncate : Buffer → Usize → Result Buffer) (first : Slice U64 → Result (Option U64))
    (isGt isEq : Ordering → Result Bool) (zeros : U64 → Result U32) (divide : DivWordFn)
    (separate : Slice U64 → U64 → Slice U64 → Result (U64 × Slice U64))
    (firstMut : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T))),
    ContractsFor search absDiff fromU32 multiply get new reserve truncate
      first isGt isEq zeros divide separate firstMut

abbrev Extracted : Prop :=
  ContractsFor extractedRPosition core.num.I64.abs_diff
    I64.Insts.CoreConvertFromU32.from core.num.U64.carrying_mul_add
    (core.num.nonzero.NonZero.get word) (core.num.nonzero.NonZero.new word)
    (alloc.vec.Vec.reserve_exact alloc.alloc.Global) (alloc.vec.Vec.truncate alloc.alloc.Global)
    core.slice.Slice.first core.cmp.Ordering.is_gt core.cmp.Ordering.is_eq
    core.num.U64.trailing_zeros div_word.div_word_in_place div_word.div_word
    core.slice.Slice.first_mut

structure Premises : Prop where
  contracts : Extracted
  finish : ∀ words exponent negative, finish words exponent negative =
    finishModel words exponent negative

def Statement : Prop :=
  Premises →
    ∀ (s : Buffer) (e : I64) (negative : Bool) (t : I32) (n : MeanQuotientRunSpec.Divisor) (d : U64),
    core.num.nonzero.NonZero.get word n = .ok d →
    (s.val.length + MeanQuotientSpec.extra d e.val t.val) * 8 ≤ Isize.max →
    ∃ y result, MeanQuotientSpec.Best (wordsValue s.val) d.val e.val t.val y ∧
      calculate ⟨s, e, negative⟩ t n = .ok result ∧
      StoredResultSpec.Stored (DivisionSpec.decimalValue (AggregateDecimalDownshiftSpec.signed y negative) t.val)
        (match result with | .Ok x => .Ok (.Wide x) | .Err e => .Err e)

end Feelite.MeanKernelSpec
