import ModuloProduct

namespace Feelite.ModuloWords

open Aeneas Aeneas.Std
open DecimalModuloPremises
open RadixCombineChecked (BorrowWord)
open ZipWriteback (Calls Contract)
open DecimalNormalization (TrailingZerosContract)
open ModuloPadding (primitives)
open feelite_decnum

noncomputable def liftModulo (f : DecimalModuloSpec.RefKernel) : DecimalModuloSpec.Kernel :=
  DecimalModuloSpec.withOperands f

def Statement : Prop :=
  ∀ lib : Calls, Contract lib BorrowedProduct.left →
  MulCarryContract →
  FirstMutPremise core.slice.Slice.first_mut →
  IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default →
  SliceSearch.LastIndex ModuloWordSearch.find →
  BorrowWord core.num.U64.borrowing_sub →
  @TrailingZerosContract primitives →
  I128ToI64Contract primitives.toI64 →
  let f := @BorrowedProduct.fixed_modulo.decimal_modulo lib
  MulActivePremise (@BorrowedProduct.fixed_exact.normalized.mul_active lib) ∧
  f = fixed_modulo.decimal_modulo ∧
  let run := liftModulo f
  DecimalModuloSpec.Target run ∧ DecimalModuloSpec.CohortTarget run

theorem modulo : Statement := by
  intro lib zip mac first compare search borrow zeros toI64
  exact BorrowedProduct.moduloKernel lib zip mac first compare search borrow zeros toI64

def DecimalModuloStatement : Prop :=
  MulCarryContract → FirstMutPremise core.slice.Slice.first_mut → IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default →
  SliceSearch.LastIndex ModuloWordSearch.find →
  BorrowWord core.num.U64.borrowing_sub → @TrailingZerosContract primitives →
  I128ToI64Contract primitives.toI64 →
  DecimalModuloSpec.Target DecimalModuloSpec.run

theorem decimalModulo : DecimalModuloStatement := fun mac first compare search borrow zeros toI64 =>
  ModuloExtractedWordProof.modulo (premises mac first compare search borrow zeros toI64)

def CohortStatement : Prop :=
  MulCarryContract → FirstMutPremise core.slice.Slice.first_mut → IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default →
  SliceSearch.LastIndex ModuloWordSearch.find →
  BorrowWord core.num.U64.borrowing_sub → @TrailingZerosContract primitives →
  I128ToI64Contract primitives.toI64 →
  DecimalModuloSpec.CohortTarget DecimalModuloSpec.run

theorem decimalModuloCohort : CohortStatement := fun mac first compare search borrow zeros toI64 =>
  ModuloExtractedWordProof.cohort (premises mac first compare search borrow zeros toI64)

end Feelite.ModuloWords

#print axioms Feelite.ModuloWords.separate
#print axioms Feelite.ModuloWords.inPlace
#print axioms Feelite.ModuloWords.modulo
#print axioms Feelite.ModuloWords.decimalModulo
#print axioms Feelite.ModuloWords.decimalModuloCohort
