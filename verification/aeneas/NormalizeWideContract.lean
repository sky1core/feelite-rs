import NormalizeTrimLink
import NormalizeWideRefusal
import NormalizeComplete

namespace Feelite.WideDecimalNormalization
set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
open Feelite.DecimalNormalization
open Feelite.NormalizeExtractedBridge (exactPrimitives)
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise IntrinsicPremise)

section
variable [DecimalNormalizeExtract.ExternalFunctions]

abbrev SeparateDivContract := SeparateDivContractFor 8
abbrev InPlaceDivContract := InPlaceDivContractFor 8
abbrev TrimContract := TrimContractFor 8
abbrev OuterContracts := OuterContractsFor 8
abbrev RPositionContract := RPositionContractFor 8
abbrev LocalMapOrContract := LocalMapOrContractFor 8

theorem model_trim_contract (search : RPositionContract) (map : LocalMapOrContract) : TrimContract :=
  trim_contract_of_search search map

end

theorem complete_normalize_contract_in {D : Int → Prop} (domain : ExponentDomain D) {W : Nat}
    (outer : @OuterContractsFor exactPrimitives W)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (width : used.val ≤ W)
    (trim : NonzeroEnd (words.val.take used.val)) (range : D e.val) :
    NormalizeWordsObservation words used e negative :=
  finish_normalization_in domain outer mul first view words used e negative inside width trim range

theorem complete_normalize_contract_for {W : Nat}
    (outer : @OuterContractsFor exactPrimitives W)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (width : used.val ≤ W)
    (trim : NonzeroEnd (words.val.take used.val)) (range : ExponentInNormalizeDomain e.val) :
    NormalizeWordsObservation words used e negative :=
  complete_normalize_contract_in normalizeDomain outer mul first view words used e negative inside width trim range

theorem complete_normalize_contract_distance {W : Nat}
    (outer : @OuterContractsFor exactPrimitives W)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (width : used.val ≤ W)
    (trim : NonzeroEnd (words.val.take used.val)) (range : DistanceFits e.val) :
    NormalizeWordsObservation words used e negative :=
  complete_normalize_contract_in distanceDomain outer mul first view words used e negative inside width trim range

theorem complete_normalize_contract
    (outer : @OuterContractsFor exactPrimitives 8)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (width : used.val ≤ 8)
    (trim : NonzeroEnd (words.val.take used.val)) (range : ExponentInNormalizeDomain e.val) :
    NormalizeWordsObservation words used e negative :=
  complete_normalize_contract_for outer mul first view words used e negative inside width trim range

#print axioms complete_normalize_contract
#print axioms complete_normalize_contract_distance
end Feelite.WideDecimalNormalization
