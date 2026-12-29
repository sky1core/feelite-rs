import MeanFinish
import NormalizeFromLeaves
import MeanQuotientRunProof
import MeanAccumulatorTrim

namespace Feelite.MeanKernel

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open DivisionSpec (decimalValue)
open ScaledRadicandSpec (Buffer)
open AggregateDecimalDownshiftSpec (signed)
open MeanQuotientSpec (extra)
open MeanQuotientRunSpec (Divisor word)
open MeanKernelSpec (Extracted Premises)
open StoredResultSpec (Stored)
open Feelite.NormalizeExtractedBridge Feelite.DecimalNormalization
open private extractedMapOr from DivisionCorePremises
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

theorem leaves (c : Extracted) : NormalizeFromLeaves.Leaves :=
  ⟨c.search, c.multiply, c.zeros, c.divide,
    fun _ words out d some _ power room => c.separate words out d some power room,
    c.firstMut⟩

theorem run_premises (c : Extracted) : MeanQuotientRunSpec.Premises :=
  ⟨c.nonzero, c.buffer, c.isGt, c.isEq, c.divide⟩

theorem contracts (c : Extracted) (view : MeanFinish.Scratch) : MeanQuotientSpec.Contracts := by
  have index : extractedMapOr none = .ok 0#usize ∧
      ∀ i : Usize, i.val < Usize.max → extractedMapOr (some i) = DivisionCorePremises.mapOrModel (some i) :=
    ⟨rfl, fun _ _ => rfl⟩
  refine ⟨⟨c.search, index, ?_⟩, ⟨c.search, index, ?_⟩, c.multiply⟩
  · intro words d _ ⟨k, _, _, power⟩
    exact c.divide words d (by rw [power]; positivity)
  · intro words used e neg trimmed inside range
    obtain ⟨result, raw, run, _, mapped, stored, _⟩ :=
      NormalizeFromLeaves.normalize_words_stored c.search c.zeros c.multiply c.firstMut
        view words used e neg inside trimmed range
    refine ⟨result, run, ?_⟩
    subst result
    cases raw with
    | Ok x =>
      cases neg <;> simpa [DivisionCorePremises.normalizeInputValue, DivisionProof.decimalValue_eq, Int.cast_neg, neg_mul] using stored.1
    | Err err =>
      cases err
      intro fits
      apply stored
      apply (DivisionProof.stored_iff_fits _).mp
      cases neg <;> simpa [DivisionCorePremises.normalizeInputValue, DivisionProof.decimalValue_eq, Int.cast_neg, neg_mul] using fits

theorem finish_run (p : Premises) (view : MeanFinish.Scratch)
    (out : Buffer) (f : I64) (negative : Bool) (trimmed : NonzeroEnd out.val) :
    ∃ r, finish out f negative = .ok r ∧
      Stored (decimalValue (signed (wordsValue out.val) negative) f.val)
        (match r with | .Ok x => .Ok (.Wide x) | .Err e => .Err e) := by
  have exponent : (core.convert.num.FromI128I64.from f).val = f.val :=
    core.convert.num.FromI128I64.from_val_eq f
  have range : DistanceFits (core.convert.num.FromI128I64.from f).val := by
    rw [exponent]
    unfold DistanceFits MaxExponent
    scalar_tac
  have len : out.len.val = out.val.length := rfl
  have trim : NonzeroEnd (out.val.take out.len.val) := by
    simpa only [len, List.take_length] using trimmed
  let c := p.contracts
  obtain ⟨r, raw, run, _, mapped, stored, _⟩ :=
    NormalizeFromLeaves.normalize_words_stored c.search c.zeros c.multiply c.firstMut view
      out out.len (core.convert.num.FromI128I64.from f) negative len.le trim range
  refine ⟨r, (p.finish out f negative).trans run, ?_⟩
  subst r
  cases raw with
  | Ok x => simpa only [DivisionCorePremises.normalizeInputValue, len, List.take_length, exponent,
      AggregateDecimalDownshiftSpec.signed, Stored, DivisionSpec.toFixed] using stored
  | Err err => simpa only [DivisionCorePremises.normalizeInputValue, len, List.take_length, exponent,
      AggregateDecimalDownshiftSpec.signed, Stored] using stored

def RangeResult : Prop :=
  ∀ (s : Buffer) (e : I64) (negative : Bool) (t : I32) (n : Divisor) (d : U64),
    core.num.nonzero.NonZero.get word n = .ok d →
    (s.val.length + extra d e.val t.val) * 8 ≤ Isize.max →
    ∃ y result, MeanQuotientSpec.Best (wordsValue s.val) d.val e.val t.val y ∧
      calculate ⟨s, e, negative⟩ t n = .ok result ∧
      let inside := MeanQuotientRun.withinRange (wordsValue s.val * 10 ^ (e.val - t.val).toNat)
        (d.val * 10 ^ (t.val - e.val).toNat) y
      (inside → Stored (decimalValue (signed y negative) t.val)
        (match result with | .Ok x => .Ok (.Wide x) | .Err e => .Err e)) ∧
      (¬ inside → result = .Err .Unrepresentable)
def rangeStatement : Prop :=
  Premises → MeanFinish.Scratch → DivisionLimbQuotientNarrow.IterCmpPremise → RangeResult

theorem statement : rangeStatement := by
  intro premises view cmp s e negative t n d get room
  have contracts := contracts premises.contracts view
  have p := run_premises premises.contracts
  have positive : 0 < d.val := by
    obtain ⟨v, getV, nonzero⟩ := p.nonzero.positive n
    rw [get] at getV
    simp only [Result.ok.injEq] at getV
    subst getV
    exact Nat.pos_of_ne_zero nonzero
  have sliceVal : s.slice.val = s.val := rfl
  have capacity : s.slice.val.length + extra d e.val t.val ≤ Usize.max := by
    rw [sliceVal]
    have wider := MeanQuotientRun.isize_le_usize
    omega
  have math := MeanQuotient.statement contracts s.slice d e t positive capacity
  rw [sliceVal] at math
  have run := MeanQuotientRun.statement contracts p cmp s e negative t n d get room
  dsimp only at run
  by_cases empty : s.val = []
  · rw [ite_eq_left empty] at math run
    obtain ⟨best, _, same⟩ := math
    obtain ⟨r, finished, stored⟩ := finish_run premises view s 0#i64 false
      (by rw [empty]; intro last final; cases final)
    refine ⟨0, r, best, run.trans finished, fun _ => ?_, fun bad =>
      False.elim (bad (Or.inr (by decide)))⟩
    rw [same negative, ← same false]
    rw [empty] at stored
    exact stored
  · rw [ite_eq_right empty] at run
    obtain ⟨_, _, _, y, best, outcome⟩ := run
    rcases outcome with ⟨inside, out, f, trim, above, rfl, done⟩ | ⟨why, refused⟩
    · obtain ⟨r, finished, stored⟩ := finish_run premises view out f negative trim
      refine ⟨_, r, best, done.trans finished, fun _ => ?_, fun bad => False.elim (bad inside)⟩
      rw [← MeanQuotient.value.1 _ _ _ above negative]
      exact stored
    · exact ⟨y, .Err .Unrepresentable, best, refused,
        fun inside => why.resolve_left (not_not.mpr inside), fun _ => rfl⟩

#print axioms statement

end Feelite.MeanKernel
