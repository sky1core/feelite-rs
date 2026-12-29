import NonZeroConstruction
import MeanQuotientSpec
import DivisionLimbQuotientNarrow
import TrailingZeroWords

namespace Feelite.MeanQuotientRunSpec

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue DivWordFn)
open AggregateDecimalExpansionSpec (Terminates)
open MeanQuotientSpec (Start Path Output extra)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient (calculate finish)

abbrev Buffer := alloc.vec.Vec U64
abbrev Divisor := core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner
noncomputable abbrev word := U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner

/-- Contracts of the nonzero word type and its operations. -/
structure NonZeroFor {N : Type} (get : N → Result U64) (new : U64 → Result (Option N)) : Prop where
  positive : ∀ n, ∃ v : U64, get n = .ok v ∧ v.val ≠ 0
  wrap : ∀ x : U64, x.val ≠ 0 → ∃ n, new x = .ok (some n) ∧ get n = .ok x

/-- Contracts of the vector and slice operations. Reservation is assumed to
succeed when the requested capacity in bytes fits `isize`. -/
structure BufferFor (reserve truncate : Buffer → Usize → Result Buffer)
    (first : Slice U64 → Result (Option U64)) : Prop where
  reserve : ∀ v n, (v.val.length + n.val) * 8 ≤ Isize.max → reserve v n = .ok v
  truncate : ∀ v n, ∃ out, truncate v n = .ok out ∧ out.val = v.val.take n.val
  first : ∀ s, first s = .ok s.val.head?

structure WordFor (isGt isEq : Ordering → Result Bool) (divide : DivWordFn) : Prop where
  isGt : ∀ o, isGt o = .ok (decide (o = .gt))
  isEq : ∀ o, isEq o = .ok (decide (o = .eq))
  divide : ∀ (words : Slice U64) (d : U64), 0 < d.val →
    ∃ r q, divide words d = .ok (r, q) ∧ q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val

structure Premises : Prop where
  nonzero : NonZeroFor (core.num.nonzero.NonZero.get word) (core.num.nonzero.NonZero.new word)
  buffer : BufferFor (alloc.vec.Vec.reserve_exact alloc.alloc.Global)
    (alloc.vec.Vec.truncate alloc.alloc.Global) core.slice.Slice.first
  word : WordFor core.cmp.Ordering.is_gt core.cmp.Ordering.is_eq div_word.div_word_in_place

/-- One interpretation satisfies the contracts of `MeanQuotientSpec.Statement`
and of `MeanQuotientRunSpec.Statement` together when every constrained operation is a
parameter. `store.normalize` is one of the parameters: this does not relate
it to the body of `normalize_words`, which calls the trailing zero count
and the in-place word division. -/
def Satisfiable : Prop :=
  ∃ (store : SquareRootResultStorageSpec.Dependencies) (divide : DivWordFn) (multiply : AggregateDigitStreamSpec.MulAddFn) (N : Type)
    (get : N → Result U64) (new : U64 → Result (Option N))
    (reserve truncate : Buffer → Usize → Result Buffer) (first : Slice U64 → Result (Option U64))
    (isGt isEq : Ordering → Result Bool),
    SquareRootResultStorageSpec.ContractsFor store ∧
    AggregateDecimalDownshiftSpec.ContractsFor store.rPosition store.mapOr divide ∧
    AggregateDigitStreamSpec.MulAdd multiply ∧
    NonZeroFor get new ∧ BufferFor reserve truncate first ∧ WordFor isGt isEq divide

end Feelite.MeanQuotientRunSpec

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result
open MeanQuotientRunSpec
open DivisionCorePremises (wordsValue)
open DivisionSpec (FitsStorage decimalValue)
open AggregateDecimalDownshiftSpec (Nearest signed)
open MeanQuotientSpec (ticks)
open DecimalNormalization (NonzeroEnd)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

abbrev Answer := Result (core.result.Result fixed_exact.normalized.FixedExactDecimal
  fixed_exact.normalized.FixedExactError)

def withinRange (num den y : Nat) : Prop :=
  num = y * den ∨ y < 10 ^ 76

def roundedAt (num den : Nat) (target : Int) (negative : Bool) (run : Answer) : Prop :=
  ∃ y, Nearest num den y ∧
    ((withinRange num den y ∧ ∃ (out : Buffer) (f : I64), NonzeroEnd out.val ∧
      target ≤ f.val ∧ y = ticks (wordsValue out.val) f.val target ∧ run = finish out f negative) ∨
     ((¬ withinRange num den y ∨ ¬ FitsStorage (decimalValue (signed y negative) target)) ∧
      run = ok (.Err .Unrepresentable)))

end Feelite.MeanQuotientRun

namespace Feelite.MeanQuotientRunSpec

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue)
open MeanQuotientSpec (Start extra)
open DivisionLimbQuotientNarrow (IterCmpPremise)
open MeanQuotientRun (roundedAt)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient (calculate finish)

def Statement : Prop :=
  MeanQuotientSpec.Contracts → Premises → IterCmpPremise →
    ∀ (s : Buffer) (e : I64) (negative : Bool) (t : I32) (n : Divisor) (d : U64),
    core.num.nonzero.NonZero.get word n = ok d →
    (s.val.length + extra d e.val t.val) * 8 ≤ Isize.max →
    let run := calculate ⟨s, e, negative⟩ t n
    if s.val = [] then run = finish s 0#i64 false
    else ∃ w r, Start s.slice d w r ∧
      roundedAt (wordsValue s.val * 10 ^ (e.val - t.val).toNat)
        (d.val * 10 ^ (t.val - e.val).toNat) t.val negative run

end Feelite.MeanQuotientRunSpec
