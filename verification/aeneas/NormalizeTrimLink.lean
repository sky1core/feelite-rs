import TrailingZeroWords
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalNormalization
set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]
open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionProof
open private extractedMapOr from DivisionCorePremises

noncomputable abbrev localRPosition (i : WordIter) :=
  DecimalNormalizeExtract.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    DecimalNormalizeExtract.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (DecimalNormalizeExtract.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (DecimalNormalizeExtract.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64) i ()

noncomputable abbrev localMapOr (o : Option Usize) :=
  DecimalNormalizeExtract.core.option.Option.map_or
    DecimalNormalizeExtract.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
    o 0#usize ()

def RPositionContract : Prop :=
  ∀ i : WordIter, i.i = 0 →
    ∀ index rest₀, rPositionModel i = .ok (index, rest₀) → ∃ rest, localRPosition i = .ok (index, rest)

def MapOrAgreement : Prop :=
  ∀ o : Option Usize, localMapOr o = extractedMapOr o

def ReferenceMapOrContract : Prop :=
  extractedMapOr none = .ok 0#usize ∧
    ∀ i : Usize, i.val < Usize.max → extractedMapOr (some i) = mapOrModel (some i)

def RPositionContractFor (W : Nat) : Prop :=
  ∀ i : WordIter, i.i = 0 → i.slice.val.length ≤ W →
    ∀ index rest₀, rPositionModel i = .ok (index, rest₀) → ∃ rest, localRPosition i = .ok (index, rest)

def LocalMapOrContractFor (W : Nat) : Prop :=
  localMapOr none = .ok 0#usize ∧
    ∀ i : Usize, i.val < W → localMapOr (some i) = mapOrModel (some i)

theorem trim_contract_of_search {W : Nat} (search : RPositionContractFor W)
    (map : LocalMapOrContractFor W) : TrimContractFor W := by
  intro w width
  unfold DecimalNormalizeExtract.payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ used, Std.bind (localRPosition ⟨w,0⟩) (fun (o,_) => localMapOr o) =
    .ok used ∧ Trimmed w.val used.val
  rw [search_bind (search ⟨w,0⟩ rfl width) _ fun _ _ _ => rfl]
  simpa only [rPositionModel] using search_used_by localMapOr map w.val w rfl width

theorem model_trim_contract (search : RPositionContract) (agree : MapOrAgreement)
    (map : ReferenceMapOrContract) : TrimContract := by
  have agreement : localMapOr = extractedMapOr := funext agree
  refine trim_contract_of_search (fun i start _ => search i start) ⟨?_, fun i small => ?_⟩
  · rw [agreement]
    exact map.1
  · rw [agreement]
    exact map.2 i (by scalar_tac)

#print axioms model_trim_contract
end Feelite.DecimalNormalization
