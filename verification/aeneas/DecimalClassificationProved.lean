import NumberStorageSpec
import CorePadding
import CoreWorld.LimbDigitCount
import CoreWorld.DivisionWordOrder
import CoreWorld.DivisionWordSearch
import DecimalTrailingZeros
import DecimalStoredNumber

namespace Feelite.DecimalClassificationProved

open Aeneas Aeneas.Std
open PublicClassificationSpec (ClassifyNumberTarget FixedExactDecimal)
open DecimalStorage (Fits)

structure Calls : Prop where
  iteratorCmp : IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default
  referenceOrd : IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64
  search : SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find
  widen : feelite.Feelite.LimbDigitCount.Widen
  bitWidth : feelite.Feelite.LimbDigitCount.BitWidth feelite.core.num.U64.bit_width
  widening : PublicClassificationPremises.WideningPremise feelite.I128.Insts.CoreConvertFromU32.from
  trailing : @feelite.Feelite.DecimalNormalization.TrailingZerosContract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives

theorem digitCount :
  ∀ (_ : IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default)
    (_ : IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
    (_ : SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find)
    (_ : feelite.Feelite.LimbDigitCount.Widen)
    (_ : feelite.Feelite.LimbDigitCount.BitWidth feelite.core.num.U64.bit_width),
    PublicClassificationPremises.DigitCountPremise feelite.feelite_decnum.decimal_limb.Uint256.digits := by
  intro compare reference search widen bitWidth coefficient
  have scan : feelite.Feelite.DivisionLimbQuotientNarrow.CmpRPosition :=
    ⟨fun a b ha hb la lb =>
      feelite.Feelite.DivisionWordOrder.equalWidth compare reference a b ha hb (la.trans lb.symm),
      fun it start _ => feelite.Feelite.DivisionWordSearch.premise search it start⟩
  obtain ⟨digits, run, value, _⟩ :=
    feelite.Feelite.LimbDigitCount.computed scan widen bitWidth coefficient
  exact ⟨digits, run, value⟩

theorem contracts (c : Calls) : PublicClassificationPremises.Contracts :=
  ⟨digitCount c.iteratorCmp c.referenceOrd c.search c.widen c.bitWidth,
    DecimalTrailingZeros.of_padding (CorePadding.padding c.trailing c.widening c.search),
    c.widening⟩

theorem Calls.contracts : Calls → PublicClassificationPremises.Contracts :=
  DecimalClassificationProved.contracts

theorem classifyNumber :
    Calls → ClassifyNumberTarget feelite.number.decimal_text.classify_number :=
  fun c => classifyNumber_holds c.contracts

theorem fromExact :
  Calls → PublicClassificationSpec.I64ToI32Contract → ∀ slots d, RestatementView.ValidSlots slots →
    (¬ RestatementView.SelectsNarrow d → RestatementView.StoreValue) →
    RestatementView.Run (NumberStorageSpec.ReturnsAt slots d)
      (feelite.number.Number.from_exact slots d) (NumberStorageSpec.ExactFields d) :=
  fun c => NumberStorageProof.from_exact (classifyNumber c)

theorem storageContracts {fits : Prop}
    (c : PublicClassificationPremises.StorageContracts Calls fits) :
    PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts fits :=
  ⟨c.classification.contracts, c.exponent, c.branch, c.fromResidual⟩

theorem exactStoreContracts (c : NumberStorageSpec.ExactStoreContracts Calls) :
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
  ⟨fun d => storageContracts (c.1 d), c.2⟩

theorem storage :
  ∀ n : FixedExactDecimal,
    PublicClassificationPremises.StorageContracts Calls (Fits 76 (DecimalStoredNumber.rational n)) →
    DecimalStoredNumber.StorageResult n (feelite.number.decimal_text.stored_number n) := by
  intro n c
  exact DecimalStoredNumber.storage n ⟨c.classification.contracts, c.exponent, c.branch, c.fromResidual⟩

end Feelite.DecimalClassificationProved

#print axioms Feelite.DecimalClassificationProved.digitCount
#print axioms Feelite.DecimalClassificationProved.contracts
#print axioms Feelite.DecimalClassificationProved.Calls.contracts
#print axioms Feelite.DecimalClassificationProved.classifyNumber
#print axioms Feelite.DecimalClassificationProved.fromExact
#print axioms Feelite.DecimalClassificationProved.storage
