import NormalizeLeafPremiseModel
import StoredResultSpec
import NormalizeWideContract
import AggregateDigitStreamSpec
import AggregateDecimalDownshiftSpec

namespace Feelite.NormalizeFromLeaves

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue NormalizeResult NormalizeObservation WidthCanonical normalizeInputValue WordIter rPositionModel)
open StoredResultSpec (Stored)
open Feelite.NormalizeExtractedBridge Feelite.DecimalNormalization
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise IntrinsicPremise)
open private extractedRPosition from DivisionCorePremises
open private widenRemoved from NormalizeInstances
open feelite_decnum

theorem stored_of {value : ℚ} {r : NormalizeResult} (h : NormalizeObservation value r) :
    Stored value r := by
  cases r with
  | Ok x =>
    refine ⟨h.1, ⟨h.2.zero, ?_⟩⟩
    intro nonzero below
    exact nonzero_signed_no_ten (DivisionSpec.toFixed x).negative
      (fun rem => h.2.reduced nonzero below (Nat.dvd_of_mod_eq_zero rem))
  | Err err =>
    cases err
    exact fun fits => h ((DivisionProof.stored_iff_fits _).2 fits)

theorem outerOf
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (zeros : @TrailingZerosContract exactPrimitives)
    (divide : ∀ (words : Slice U64) (d : U64), 0 < d.val →
      ∃ r q, div_word.div_word_in_place words d = .ok (r, q) ∧
        q.val.length = words.val.length ∧
        wordsValue words.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val)
    {W : Nat} (separate : @SeparateDivContractFor exactPrimitives W) :
    @OuterContractsFor exactPrimitives W := by
  let : DecimalNormalizeExtract.ExternalFunctions := exactPrimitives
  have map : @LocalMapOrContractFor exactPrimitives W :=
    ⟨rfl, fun _ _ => rfl⟩
  have last : @RPositionContractFor exactPrimitives W :=
    fun it fresh _ => search it fresh
  refine ⟨zeros, widenRemoved, separate, ?_,
    trim_contract_of_search last map⟩
  intro words d _ _ ⟨k, _, _, power⟩
  exact divide words d (by rw [power]; positivity)

theorem outer (l : Leaves) (W : Nat) :
    @OuterContractsFor exactPrimitives W :=
  outerOf l.search l.zeros l.divide (l.separate W)

theorem small : @I128ToI64Contract exactPrimitives := by
  intro e
  constructor
  · exact (Feelite.DivisionOperandScale.toI64 e).1
  · intro outside
    exact ⟨(), (Feelite.DivisionOperandScale.toI64 e).2 outside⟩

theorem large : @I128ToU64Contract exactPrimitives := by
  intro e lo hi
  exact (Feelite.DivisionOperandScale.toU64 e).1 ⟨lo, hi⟩

theorem refuse : @I128ToU64Refusal exactPrimitives := by
  intro e far
  exact ⟨(), (Feelite.DivisionOperandScale.toU64 e).2 (by omega)⟩

theorem scale (l : Leaves) : @ScaleModelContract exactPrimitives := by
  intro a n
  obtain ⟨b, fits, run, range, value, _⟩ := Feelite.DivisionOperandScale.scale_correct l.multiply l.firstMut a n
  rw [scaleSame]
  exact ⟨b, fits, run, range, value⟩

theorem normalize_words_stored
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (zeros : @TrailingZerosContract exactPrimitives)
    (multiply : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (trimmed : NonzeroEnd (words.val.take used.val))
    (range : DistanceFits e.val) :
    ∃ result raw, feelite_decnum.fixed_exact.normalized.normalize_words words used e negative = .ok result ∧
      feelite_decnum.fixed_exact.normalized.normalize
        (fixed_exact.normalized.WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization
          alloc.vec.VecU64.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer)
        ⟨words, used⟩ e negative = .ok raw ∧
      result = (match raw with | .Ok d => .Ok (DivisionSpec.toFixed d) | .Err e => .Err e) ∧
      Stored (normalizeInputValue (wordsValue (words.val.take used.val)) e negative) raw ∧
      WidthCanonical raw := by
  let : DecimalNormalizeExtract.ExternalFunctions := exactPrimitives
  have contracts := outerOf search zeros WordDivisionTraversal.divide
    (WordDivisionModel.separate_of_traversal used.val rfl)
  obtain ⟨result, raw, run, inner, mapped, observes, width⟩ :=
    WideDecimalNormalization.complete_normalize_contract_distance
      contracts multiply first view words used e negative inside le_rfl trimmed range
  exact ⟨result, raw, run, inner, mapped, stored_of observes, width⟩

theorem drop (l : Leaves) : AggregateDecimalDownshiftSpec.Contracts := by
  refine ⟨l.search, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
  intro words d _ ⟨k, _, _, power⟩
  exact l.divide words d (by rw [power]; positivity)

theorem normalize_fixed_stored (l : Leaves) (n : Uint256) (e : I128) (negative : Bool)
    (range : DistanceFits e.val) :
    ∃ result,
      fixed_exact.normalized.normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization
        n e negative = .ok result ∧
      Stored (DivisionProof.normalizationValue n e negative) result := by
  obtain ⟨r, run, observes, _⟩ :=
    normalize256_observes_at_distance (padding l.search l.zeros) l.multiply l.firstMut n e negative range
  exact ⟨r, run, stored_of observes⟩

#print axioms padding
#print axioms normalize_words_stored
#print axioms normalize_fixed_stored

end Feelite.NormalizeFromLeaves
