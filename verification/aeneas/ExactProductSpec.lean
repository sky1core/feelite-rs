import ExactProductControl
import StoredResultSpec
import IteratorItems

namespace Feelite.ExactProductSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue WordIter DivWordFn rPositionModel)
open DivisionSpec (FixedExactDecimal exactValue)
open StoredResultSpec (Stored)
open private extractedRPosition from DivisionCorePremises
open feelite_decnum

/-- Contracts of the operations whose bodies the statement does not cover. -/
structure ContractsFor (search : WordIter → Result (Option Usize × WordIter))
    (multiply : U64 → U64 → U64 → U64 → Result (U64 × U64))
    (zeros : U64 → Result U32) (divide : DivWordFn)
    (separate : Slice U64 → U64 → Slice U64 → Result (U64 × Slice U64))
    (firstMut : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T)))
    (unsignedAbs : I128 → Result U128) : Prop where
  search : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, search it = .ok (i, rest)
  multiply : ∀ x y c w : U64, ∃ low high, multiply x y c w = .ok (low, high) ∧
    low.val + 2 ^ 64 * high.val = x.val * y.val + c.val + w.val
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
  unsignedAbs : ∀ x : I128, ∃ z : U128, unsignedAbs x = .ok z ∧ z.val = x.val.natAbs

/-- One interpretation of the operations satisfies `ContractsFor`. -/
def Satisfiable : Prop :=
  ∃ (search : WordIter → Result (Option Usize × WordIter))
    (multiply : U64 → U64 → U64 → U64 → Result (U64 × U64))
    (zeros : U64 → Result U32) (divide : DivWordFn)
    (separate : Slice U64 → U64 → Slice U64 → Result (U64 × Slice U64))
    (firstMut : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T)))
    (unsignedAbs : I128 → Result U128),
    ContractsFor search multiply zeros divide separate firstMut unsignedAbs

def IteratorContracts : Prop :=
  let once := core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator
    fixed_exact.normalized.ExactDecimalRef
  let onceInput := core.iter.traits.collect.IntoIterator.Blanket once
  (∀ x, ∃ it, core.iter.sources.once.once x = .ok it ∧ IteratorItems.Yields onceInput it [x]) ∧
  ∀ {I : Type} (reader : core.iter.traits.iterator.Iterator I fixed_exact.normalized.ExactDecimalRef)
    (first : core.iter.sources.once.Once fixed_exact.normalized.ExactDecimalRef) (rest : I) xs ys,
    let restInput := core.iter.traits.collect.IntoIterator.Blanket reader
    let chained := core.iter.traits.collect.IntoIterator.Blanket
      { next := core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next once reader }
    IteratorItems.Yields onceInput first xs → IteratorItems.Yields restInput rest ys →
    ∃ it, core.iter.traits.iterator.Iterator.chain.default once restInput first rest = .ok it ∧
      IteratorItems.Yields chained it (xs ++ ys)

abbrev ArithmeticPremises : Prop :=
  ContractsFor extractedRPosition core.num.U64.carrying_mul_add core.num.U64.trailing_zeros
    div_word.div_word_in_place div_word.div_word core.slice.Slice.first_mut
    core.num.I128.unsigned_abs

abbrev Premises : Prop :=
  ArithmeticPremises ∧ IteratorContracts

/-- The hand control model of `fixed_product` on a first row and the list of
the rows that the iterator yields: the result stores the exact product, and
a refusal means that the exact product does not fit storage. -/
def Statement : Prop :=
  Premises → ∀ (first : FixedExactDecimal) (rest : List FixedExactDecimal),
    rest.length < 2 ^ 63 →
    ∃ result, ExactProductControl.fixedProduct first rest = .ok result ∧
      Stored ((first :: rest).map exactValue).prod
        (match result with
        | .Ok d => .Ok (.Wide d)
        | .Err e => .Err e)

end Feelite.ExactProductSpec
