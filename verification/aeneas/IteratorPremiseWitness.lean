import SumBoundary
import MeanBoundary
import ProductReader
import VariancePlan
import StoragePremiseWitness
import MeanScratchPremiseWitness
import ProductIteratorWitness
import CProgramPremiseWitness
import Batteries.Tactic.OpenPrivate

namespace Feelite.IteratorPremiseWitness

open Aeneas Aeneas.Std
open core.iter.traits.iterator (Iterator IteratorSliceIter)
open core.iter.traits.collect (IntoIterator)
open core.iter.traits.collect.IntoIterator (Blanket)
open core.ops.function (FnMut)
open IteratorItems (Yields)
open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open private filterCopy sumProjection mapCopy from SumBoundary
open private arrayReader arrayCopy arrayProjection arrayMapped arrayMappedCopy from MeanBoundary

abbrev Adapter := Type → Type → Type
abbrev Start (M : Adapter) (A B F : Type) :=
  ∀ {I : Type}, Iterator I A → FnMut F A B → I → F → Result (M I F)
abbrev Next (M : Adapter) (A B F : Type) :=
  ∀ {I : Type}, Iterator I A → FnMut F A B → M I F → Result (Option B × M I F)

def CloneYieldsFor {V I T : Type} (clone : I → Result I)
    (input : IntoIterator V T I) : Prop :=
  ∀ iter xs, Yields input iter xs → ∃ copied, clone iter = .ok copied ∧ Yields input copied xs

theorem cloneYields_iff {V I T : Type} (clone : core.clone.Clone I)
    (input : IntoIterator V T I) :
    IteratorItems.CloneYields clone input ↔ CloneYieldsFor clone.clone input := Iff.rfl

def MapYieldsFor {M : Adapter} (start : Start M Number ExactDecimalRef Unit)
    (next : Next M Number ExactDecimalRef Unit) {V I : Type}
    (reader : IntoIterator V Number I) (project : FnMut Unit Number ExactDecimalRef) : Prop :=
  ∀ (source : I) (xs : List Number) (refs : List ExactDecimalRef),
    Yields reader source xs →
    List.Forall₂ (fun n ref => project.call_mut () n = .ok (ref, ())) xs refs →
    ∃ operands, start reader.iteratorInst project source () = .ok operands ∧
      Yields (Blanket { next := next reader.iteratorInst project }) operands refs

noncomputable abbrev stackStart : Start core.iter.adapters.map.Map Number ExactDecimalRef Unit :=
  StackExtract.core.iter.traits.iterator.Iterator.map.default

noncomputable abbrev stackNext : Next core.iter.adapters.map.Map Number ExactDecimalRef Unit :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next

theorem mapYields_iff {V I : Type} (reader : IntoIterator V Number I)
    (project : FnMut Unit Number ExactDecimalRef) :
    SumBoundary.MapYields reader project ↔ MapYieldsFor stackStart stackNext reader project := Iff.rfl

def MapsFor {M : Adapter} (start : Start M Number ExactDecimalRef Unit)
    (next : Next M Number ExactDecimalRef Unit) {I : Type}
    (reader : Iterator I Number) (project : FnMut Unit Number ExactDecimalRef) : Prop :=
  MapYieldsFor start next (Blanket reader) project

theorem maps_iff : SumBoundary.Maps ↔ MapsFor stackStart stackNext
    (SumReader.reader SumDispatch.adapter).iteratorInst sumProjection := Iff.rfl

def ArrayMapsFor {M : Adapter} (start : Start M Number ExactDecimalRef Unit)
    (next : Next M Number ExactDecimalRef Unit) {V I : Type}
    (reader : IntoIterator V Number I) (project : FnMut Unit Number ExactDecimalRef) : Prop :=
  MapYieldsFor start next reader project

theorem arrayMaps_iff : MeanBoundary.ArrayMaps ↔ ArrayMapsFor stackStart stackNext
    MedianReader.array arrayProjection := Iff.rfl

def FilterCopiesFor {I : Type} (copy : I → Result I) (reader : Iterator I Number) : Prop :=
  CloneYieldsFor copy (Blanket reader)

theorem filterCopies_iff : SumBoundary.FilterCopies ↔ FilterCopiesFor filterCopy.clone
    (SumReader.reader SumDispatch.adapter).iteratorInst := Iff.rfl

def MapCopiesFor {I : Type} (copy : I → Result I) (reader : Iterator I ExactDecimalRef) : Prop :=
  CloneYieldsFor copy (Blanket reader)

theorem mapCopies_iff : SumBoundary.MapCopies ↔
    MapCopiesFor mapCopy.clone SumBoundary.mappedIterator := Iff.rfl

def ArrayMapCopiesFor {I : Type} (copy : I → Result I) (reader : Iterator I ExactDecimalRef) : Prop :=
  CloneYieldsFor copy (Blanket reader)

theorem arrayMapCopies_iff : MeanBoundary.ArrayMapCopies ↔
    ArrayMapCopiesFor arrayMappedCopy.clone arrayMapped := Iff.rfl

def ArrayCopiesFor {V I : Type} (copy : I → Result I) (reader : IntoIterator V Number I) : Prop :=
  CloneYieldsFor copy reader

theorem arrayCopies_iff : MedianReader.ArrayCopies ↔ ArrayCopiesFor arrayCopy.clone MedianReader.array :=
  Iff.rfl

def CopiesFor {I : Type} (copy : I → Result I) (reader : Iterator I ExactDecimalRef) : Prop :=
  CloneYieldsFor copy (Blanket reader)

theorem copies_iff : ProductReader.Copies ↔ CopiesFor ProductReader.copy.clone ProductReader.reader :=
  Iff.rfl

def VarianceMapsFor {M : Adapter} {A B : Type} (start : Start M A B Unit)
    (next : Next M A B Unit) : Prop :=
  ∀ (f : VariancePlan.Closure A B) (s : Slice A) (xs : List B),
    List.Forall₂ (fun x y => f.call_mut () x = .ok (y, ())) s.val xs →
    ∃ m, start (IteratorSliceIter A) f ⟨s, 0⟩ () = .ok m ∧
      Yields (Blanket { next := next (IteratorSliceIter A) f }) m xs

theorem varianceMaps_iff (A B : Type) : VariancePlan.Maps A B ↔
    VarianceMapsFor (M := core.iter.adapters.map.Map) (A := A) (B := B)
      RootCall.core.iter.traits.iterator.Iterator.map.default
      RootCall.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next := Iff.rfl

def cloneModel {I : Type} (it : I) : Result I := .ok it

private theorem clone_yields {V I T : Type} (input : IntoIterator V T I) :
    CloneYieldsFor cloneModel input := fun it _ h => ⟨it, rfl, h⟩

def mapStart {A B F : Type} : Start Prod A B F := fun _ _ it f => .ok (it, f)

def mapNext {A B F : Type} : Next Prod A B F := fun reader project (it, f) => do
  let (item, rest) ← reader.next it
  match item with
  | none => .ok (none, (rest, f))
  | some x =>
    let (y, nextF) ← project.call_mut f x
    .ok (some y, (rest, nextF))

private theorem mapped_yields {V I A B : Type} (reader : IntoIterator V A I)
    (project : FnMut Unit A B) {source : I} {xs : List A} {ys : List B}
    (input : Yields reader source xs)
    (maps : List.Forall₂ (fun x y => project.call_mut () x = .ok (y, ())) xs ys) :
    Yields (Blanket { next := mapNext reader.iteratorInst project }) (source, ()) ys := by
  induction maps generalizing source with
  | nil =>
    obtain ⟨tail, run⟩ := input
    refine ⟨(tail, ()), ?_⟩
    change mapNext reader.iteratorInst project (source, ()) = _
    simp only [mapNext, run, Std.bind_ok, Std.uncurry_apply_pair]
  | cons step _ ih =>
    obtain ⟨tail, run, rest⟩ := input
    refine ⟨(tail, ()), ?_, ih rest⟩
    change mapNext reader.iteratorInst project (source, ()) = _
    simp only [mapNext, run, step, Std.bind_ok, Std.uncurry_apply_pair]

private theorem slice_yields {A : Type} (it : core.slice.iter.Iter A) :
    Yields (Blanket (IteratorSliceIter A)) it (it.slice.val.drop it.i) := by
  generalize h : it.slice.val.drop it.i = xs
  induction xs generalizing it with
  | nil =>
    have ended := List.drop_eq_nil_iff.mp h
    refine ⟨it, ?_⟩
    change core.slice.iter.IteratorSliceIter.next it = _
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_right (by simpa only [Slice.len_val] using Nat.not_lt.mpr ended)]
  | cons x xs ih =>
    have bounds : it.i < it.slice.val.length := by
      by_contra! outside
      rw [List.drop_eq_nil_of_le outside] at h
      contradiction
    rw [List.drop_eq_getElem_cons bounds, List.cons.injEq] at h
    let tail : core.slice.iter.Iter A := {it with i := it.i + 1}
    refine ⟨tail, ?_, ih tail h.2⟩
    change core.slice.iter.IteratorSliceIter.next it = _
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (by simpa only [Slice.len_val] using bounds), ← h.1]
    rfl

open OperandCall.value (Value)

abbrev Source := core.slice.iter.Iter Value
abbrev FilterState := Source × Unit
abbrev FilterStart (S T : Type) := SumReader.Projection T → Source → Result S
abbrev FilterNext (S T : Type) := SumReader.Projection T → S → Result (Option T × S)

def FilterOfFor {S T : Type} (start : FilterStart S T) (next : FilterNext S T) : Prop :=
  ∀ f : SumReader.Projection T, ∃ rel : Source → S → Prop,
    (∀ it, ∃ src, start f it = .ok src ∧ rel it src) ∧
    (∀ it src after, rel it src → (IteratorSliceIter Value).next it = .ok (none, after) →
      ∃ tail, next f src = .ok (none, tail)) ∧
    (∀ it src after v n, rel it src → (IteratorSliceIter Value).next it = .ok (some v, after) →
      f.call_mut () v = .ok (some n, ()) →
      ∃ tail, next f src = .ok (some n, tail) ∧ rel after tail)

theorem filterOf_iff (T : Type) : SumReader.FilterOf T ↔
    FilterOfFor (T := T) SumReader.start (fun f => (SumReader.reader f).iteratorInst.next) := Iff.rfl

def filterStart {T : Type} : FilterStart FilterState T := fun _ it => .ok (it, ())

private def filterFrom {T : Type} (f : SumReader.Projection T) :
    Nat → FilterState → Result (Option T × FilterState)
  | 0, src => .ok (none, src)
  | n + 1, (it, state) => do
    let (item, tail) ← (IteratorSliceIter Value).next it
    match item with
    | none => .ok (none, (tail, state))
    | some v =>
      let (out, nextState) ← f.call_mut state v
      match out with
      | some x => .ok (some x, (tail, nextState))
      | none => filterFrom f n (tail, nextState)

def filterNext {T : Type} : FilterNext FilterState T :=
  fun f src => filterFrom f (src.1.slice.val.length - src.1.i) src

private theorem filter_satisfies (T : Type) : FilterOfFor (@filterStart T) (@filterNext T) := by
  intro f
  refine ⟨fun it src => src = (it, ()), fun it => ⟨(it, ()), rfl, rfl⟩, ?_, ?_⟩
  · rintro it src after rfl run
    change core.slice.iter.IteratorSliceIter.next it = _ at run
    unfold filterNext
    cases fuel : it.slice.val.length - it.i with
    | zero => exact ⟨_, rfl⟩
    | succ n =>
      exact ⟨(after, ()), by
        simp only [filterFrom, run, Std.bind_ok, Std.uncurry_apply_pair]⟩
  · rintro it src after v n rfl run step
    change core.slice.iter.IteratorSliceIter.next it = _ at run
    have inside : it.i < it.slice.val.length := by
      by_contra! ended
      unfold core.slice.iter.IteratorSliceIter.next at run
      rw [dite_eq_right (by simpa only [Slice.len_val] using Nat.not_lt.mpr ended)] at run
      cases Result.ok_injective run
    refine ⟨(after, ()), ?_, rfl⟩
    unfold filterNext
    cases fuel : it.slice.val.length - it.i with
    | zero => omega
    | succ count => simp only [filterFrom, run, step, Std.bind_ok, Std.uncurry_apply_pair]

abbrev ArrayInput := IntoIterator (Array Number 2#usize) Number (List Number)

private def listReader {T : Type} : Iterator (List T) T where
  next
  | [] => .ok (none, [])
  | x :: xs => .ok (some x, xs)

def arrayInput : ArrayInput :=
  { iteratorInst := listReader, into_iter := fun a => .ok a.val }

def ArrayReadFor {I : Type} (array : IntoIterator (Array Number 2#usize) Number I) : Prop :=
  ∀ a : Array Number 2#usize, AggregateTerms.Reads (SumLink.source array) a a.val

theorem arrayRead_iff : MedianReader.ArrayRead ↔ ArrayReadFor MedianReader.array := Iff.rfl

private theorem list_yields (xs : List Number) :
    Yields arrayInput xs xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih => exact ⟨xs, rfl, ih⟩

def Satisfiable : Prop :=
  ∃ (F : Type) (M : Adapter) (A : Type)
    (sumStart : FilterStart F Number) (sumNext : FilterNext F Number)
    (productStart : FilterStart F ExactDecimalRef) (productNext : FilterNext F ExactDecimalRef)
    (start : ∀ {A B : Type}, Start M A B Unit) (next : ∀ {A B : Type}, Next M A B Unit)
    (copyFilter : F → Result F) (copyArray : A → Result A)
    (copyMap : ∀ {I : Type}, M I Unit → Result (M I Unit))
    (array : IntoIterator (Array Number 2#usize) Number A),
    FilterOfFor sumStart sumNext ∧ FilterOfFor productStart productNext ∧
    (∀ f, FilterCopiesFor copyFilter { next := sumNext f }) ∧
    (∀ V I (reader : IntoIterator V Number I) project, MapYieldsFor start next reader project) ∧
    (∀ f project, MapsFor start next { next := sumNext f } project) ∧
    (∀ f project, MapCopiesFor copyMap { next := next { next := sumNext f } project }) ∧
    (∀ project, ArrayMapsFor start next array project) ∧
    (∀ project, ArrayMapCopiesFor copyMap { next := next array.iteratorInst project }) ∧
    ArrayCopiesFor copyArray array ∧ ArrayReadFor array ∧
    (∀ f, CopiesFor copyFilter { next := productNext f }) ∧
    (∀ A B, VarianceMapsFor (A := A) (B := B) start next)

theorem satisfiable : Satisfiable := by
  refine ⟨FilterState, Prod, List Number, filterStart, filterNext, filterStart, filterNext,
    (fun {A B} => @mapStart A B Unit), (fun {A B} => @mapNext A B Unit),
    cloneModel, cloneModel, cloneModel, arrayInput,
    filter_satisfies _, filter_satisfies _, ?_, ?_, ?_, ?_, ?_, ?_, clone_yields _,
    fun a => ⟨a.val, rfl, list_yields a.val⟩, ?_, ?_⟩
  · intro f
    exact clone_yields _
  · intro V I reader project source xs refs input maps
    exact ⟨(source, ()), rfl, mapped_yields reader project input maps⟩
  · intro f project source xs refs input maps
    exact ⟨(source, ()), rfl, mapped_yields _ project input maps⟩
  · intro f project
    exact clone_yields _
  · intro project source xs refs input maps
    exact ⟨(source, ()), rfl, mapped_yields _ project input maps⟩
  · intro project
    exact clone_yields _
  · intro f
    exact clone_yields _
  · intro A B f s xs h
    refine ⟨(⟨s, 0⟩, ()), rfl, ?_⟩
    exact mapped_yields (Blanket (IteratorSliceIter A)) f
      (by simpa only [List.drop_zero] using slice_yields ⟨s, 0⟩) h

private def numberOne : Number :=
  .Narrow ⟨.Positive, 0#i32, Array.make 2#usize [1#u64, 0#u64]⟩

example : Yields arrayInput [numberOne] [numberOne] :=
  ⟨[], rfl, [], rfl⟩

private def projectSome (n : Number) : SumReader.Projection Number :=
  { FnOnceInst := { call_once := fun _ _ => .ok (some n) }
    call_mut := fun _ _ => .ok (some n, ()) }

example :
    Yields (Blanket { next := filterNext (projectSome numberOne) })
      (⟨Slice.from [.Number numberOne] (by scalar_tac), 0⟩, ()) [numberOne] := by
  let x : Value := .Number numberOne
  let s := Slice.from [x] (by scalar_tac)
  refine ⟨(⟨s, 1⟩, ()), ?_, (⟨s, 1⟩, ()), rfl⟩
  change filterFrom (projectSome numberOne) 1 (⟨s, 0⟩, ()) = _
  have step : core.slice.iter.IteratorSliceIter.next ⟨s, 0⟩ = .ok (some x, ⟨s, 1⟩) := rfl
  have call : (projectSome numberOne).call_mut () x = .ok (some numberOne, ()) := rfl
  simp only [filterFrom, step, call, Std.bind_ok, Std.uncurry_apply_pair]

private def increment : FnMut Unit Nat Nat :=
  { FnOnceInst := { call_once := fun _ n => .ok (n + 1) }
    call_mut := fun _ n => .ok (n + 1, ()) }

example : Yields (Blanket { next := mapNext listReader increment }) ([1, 2], ()) [2, 3] := by
  have input : Yields (Blanket listReader) ([1, 2] : List Nat) [1, 2] :=
    ⟨[2], rfl, [], rfl, [], rfl⟩
  exact mapped_yields (Blanket listReader) increment input
    (.cons rfl (.cons rfl .nil))

example : Yields (Blanket (IteratorSliceIter Nat))
    ⟨Slice.from [1] (by scalar_tac), 0⟩ [1] :=
  slice_yields _

def AggregateSatisfiable : Prop :=
  StoragePremiseWitness.Satisfiable ∧ MeanScratchPremiseWitness.Satisfiable ∧
    ProductIteratorWitness.Satisfiable ∧ CProgramPremiseWitness.Satisfiable ∧ Satisfiable

theorem aggregateSatisfiable : AggregateSatisfiable :=
  ⟨StoragePremiseWitness.satisfiable, MeanScratchPremiseWitness.satisfiable,
    ProductIteratorWitness.satisfiable, CProgramPremiseWitness.satisfiable, satisfiable⟩

#print axioms cloneYields_iff
#print axioms mapYields_iff
#print axioms maps_iff
#print axioms arrayMaps_iff
#print axioms filterCopies_iff
#print axioms mapCopies_iff
#print axioms arrayMapCopies_iff
#print axioms arrayCopies_iff
#print axioms arrayRead_iff
#print axioms copies_iff
#print axioms varianceMaps_iff
#print axioms filterOf_iff
#print axioms satisfiable
#print axioms aggregateSatisfiable

end Feelite.IteratorPremiseWitness
