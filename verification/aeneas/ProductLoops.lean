import ExactProductProof
import ProductArithmetic

namespace Feelite.ProductLoops

open Aeneas Aeneas.Std
open feelite_decnum.fixed_exact.product (fixed_product)
open feelite_decnum.fixed_exact.normalized (ExactDecimalRef FixedExactDecimal)

def OperandValue (ref : ExactDecimalRef) (d : FixedExactDecimal) : Prop :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative = .ok ref

def StoredProduct (arithmetic : Prop) : Prop :=
  ∀ {J : Type} (reader : core.iter.traits.iterator.Iterator J ExactDecimalRef)
    (copy : core.clone.Clone J), arithmetic →
    ∀ (first : FixedExactDecimal) (it : J) (xs : List FixedExactDecimal)
      (firstRef : ExactDecimalRef) (refs : List ExactDecimalRef),
      OperandValue firstRef first → List.Forall₂ OperandValue refs xs →
      (∀ rest, reader.next it = .ok (some firstRef, rest) →
        ∃ copied, copy.clone rest = .ok copied ∧
          IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) copied refs) →
      IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it (firstRef :: refs) →
      xs.length < 2 ^ 63 →
      ∃ result, fixed_product reader copy it = .ok result ∧
        StoredResultSpec.Stored ((first :: xs).map DivisionSpec.exactValue).prod
          (match result with | .Ok d => .Ok (.Wide (DivisionSpec.toFixed d)) | .Err e => .Err e)

def Checks.stored : Prop := StoredProduct ExactProductSpec.Premises

theorem stored : Checks.stored := by
  intro J reader copy p first it xs firstRef refs head tail copyRest feeds size
  obtain ⟨r, run, result⟩ :=
    ExactProduct.stored_from_yields p reader copy it firstRef refs first xs head tail copyRest feeds size
  refine ⟨r, run, ?_⟩
  cases r <;> exact result

def Checks.storedFromWords : Prop := StoredProduct ProductReader.Arithmetic

theorem storedFromWords : Checks.storedFromWords :=
  fun reader copy p => stored reader copy (ProductReader.premises p)

end Feelite.ProductLoops

#print axioms Feelite.ProductLoops.storedFromWords
#print axioms Feelite.ProductLoops.stored
