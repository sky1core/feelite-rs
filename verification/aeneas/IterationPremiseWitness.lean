import IterationCursor

namespace Feelite.IterationPremiseWitness

open Aeneas Aeneas.Std IterationNumber
open IterationExtract.number (WideNumber)

def WideReadsFor (deref : Pointer → Result WideNumber) : Prop :=
  ∀ p : Pointer, deref p = .ok p.val

theorem wideReads_iff : WideReads ↔ WideReadsFor deref := Iff.rfl

def UnsignedAbsFor (f : I64 → Result U64) : Prop :=
  ∀ v : I64, ∃ m : U64, f v = .ok m ∧ m.val = v.val.natAbs

theorem unsignedAbs_iff : UnsignedAbs ↔
    UnsignedAbsFor IterationExtract.core.num.I64.unsigned_abs := Iff.rfl

def EndpointSearchFor (f : IntegerProjectionPremises.RPositionFn) : Prop :=
  SliceSearch.LastIndex (@f Unit)

theorem endpointSearch_iff : IterationCursor.EndpointSearch ↔
    EndpointSearchFor IterationCursor.extractedRPosition := Iff.rfl

def EndpointMapOrFor (f : IntegerProjectionPremises.MapOrFn) : Prop :=
  ∀ {T U F : Type} (callback : core.ops.function.FnOnce F T U)
    (value : Option T) (defaultValue : U) (closure : F),
    f callback value defaultValue closure = IntegerProjectionPremises.mapOrModel callback value defaultValue closure

theorem endpointMapOr_iff : IterationCursor.EndpointMapOr ↔
    EndpointMapOrFor IterationExtract.core.option.Option.map_or := Iff.rfl

def Satisfiable : Prop :=
  ∃ (deref : Pointer → Result WideNumber) (abs : I64 → Result U64)
    (find : IntegerProjectionPremises.RPositionFn) (mapOr : IntegerProjectionPremises.MapOrFn),
    WideReadsFor deref ∧ UnsignedAbsFor abs ∧ EndpointSearchFor find ∧ EndpointMapOrFor mapOr

def derefModel : Pointer → Result WideNumber := fun p => .ok p.val

def absModel : I64 → Result U64 := fun v =>
  .ok (U64.ofNatCore v.val.natAbs (by scalar_tac))

def findModel : IntegerProjectionPremises.RPositionFn := fun p it state =>
  SliceSearch.model p it.slice.val.length it state

theorem satisfiable : Satisfiable :=
  ⟨derefModel, absModel, findModel, IntegerProjectionPremises.mapOrModel, fun _ => rfl,
    fun _ => ⟨_, rfl, rfl⟩, SliceSearch.model_satisfies, fun _ _ _ _ => rfl⟩

#print axioms wideReads_iff
#print axioms unsignedAbs_iff
#print axioms endpointSearch_iff
#print axioms endpointMapOr_iff
#print axioms satisfiable

end Feelite.IterationPremiseWitness
