import PrepareInputProbe

namespace Feelite.PrepareInput
open Aeneas Aeneas.Std Result ControlFlow
open PrepareInputExtract
open PrepareInputExtract.environment

noncomputable section

abbrev Names := Slice (alloc.rcs.arc.Arc Str)
abbrev Slots := std.collections.hash.map.HashMap Usize PrepareInputExtract.value.Value
  (core.hash.BuildHasherDefault slot_map.SlotHasher) alloc.alloc.Global
abbrev InputIt (T I : Type) :=
  core.iter.traits.collect.IntoIterator T (Str × PrepareInputExtract.value.Value) I

def rawBytes (s : Str) : List U8 := s.val

def compareBytes (left right : Str) : Ordering :=
  compare ((rawBytes left).map UScalar.val) ((rawBytes right).map UScalar.val)

def RefView (view : alloc.rcs.arc.Arc Str → Str) : Prop :=
  ∀ a, alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global a =
    .ok (view a)

def StrOrder : Prop :=
  ∀ s t, Str.Insts.CoreCmpOrd.cmp s t = .ok (compareBytes s t)

abbrev lookupCmp :=
  Environment.slot.closure.Insts.CoreOpsFunctionFnMutTupleShared2ArcStrOrdering

abbrev errorMapper :=
  Environment.slot.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBindingError

theorem actual_cmp (view : alloc.rcs.arc.Arc Str → Str) (r : RefView view) (c : StrOrder)
    (raw : Str) (a : alloc.rcs.arc.Arc Str) :
    lookupCmp.call_mut raw a = .ok (compareBytes (view a) raw, raw) := by
  change Std.bind (alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global a)
    (fun s => Std.bind (Str.Insts.CoreCmpOrd.cmp s raw)
      (fun o => .ok (o, raw))) = _
  rw [r a, Std.bind_ok, c, Std.bind_ok]

theorem actual_err_map (position : Usize) :
    core.result.Result.map_err errorMapper (.Err position : core.result.Result Usize Usize) () =
      .ok (.Err BindingError.UndeclaredInput) := by
  change Std.bind
    (Environment.slot.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBindingError.call_once () position)
    (fun err => .ok (core.result.Result.Err err : core.result.Result Usize BindingError)) = _
  simp only [Environment.slot.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBindingError.call_once,
    Std.bind_ok]

def ExactName (a b : Str) : Prop :=
  rawBytes a = rawBytes b

theorem byte_equality (s t : Str) : compareBytes s t = .eq ↔ ExactName s t := by
  unfold compareBytes ExactName
  rw [Std.compare_eq_iff_eq]
  exact List.map_inj_right (fun _ _ e => UScalar.eq_of_val_eq e)

def Listed (view : alloc.rcs.arc.Arc Str → Str) (names : Names) (raw : Str) : Prop :=
  ∃ a ∈ names.val, ExactName (view a) raw

def SearchResult (view : alloc.rcs.arc.Arc Str → Str) (names : Names) (raw : Str) :
    core.result.Result Usize Usize → Prop
  | .Ok i => ∃ a, names.val[i.val]? = some a ∧ ExactName (view a) raw
  | .Err _ => ¬ Listed view names raw

def SortedNames (view : alloc.rcs.arc.Arc Str → Str) (names : Names) : Prop :=
  names.val.Pairwise (fun a b => compareBytes (view a) (view b) = .lt)

def Compared (compareName : alloc.rcs.arc.Arc Str → Ordering) (names : Names) :
    core.result.Result Usize Usize → Prop
  | .Ok i => ∃ a, names.val[i.val]? = some a ∧ compareName a = .eq
  | .Err _ => ∀ a ∈ names.val, compareName a ≠ .eq

def SearchLibraryContract (view : alloc.rcs.arc.Arc Str → Str) : Prop :=
  ∀ (F : Type) (fn : core.ops.function.FnMut F (alloc.rcs.arc.Arc Str) Ordering)
    (names : Names) (state : F) (raw : Str),
    SortedNames view names →
    (∀ a ∈ names.val, fn.call_mut state a = .ok (compareBytes (view a) raw, state)) →
    ∃ out, core.slice.Slice.binary_search_by fn names state = .ok out ∧
      Compared (fun a => compareBytes (view a) raw) names out

theorem actual_search (view : alloc.rcs.arc.Arc Str → Str) (r : RefView view) (c : StrOrder)
    (search : SearchLibraryContract view) (names : Names) (sorted : SortedNames view names)
    (raw : Str) :
    ∃ out, core.slice.Slice.binary_search_by lookupCmp names raw = .ok out ∧
      SearchResult view names raw out := by
  obtain ⟨out, run, post⟩ :=
    search _ lookupCmp names raw raw sorted (fun a _ => actual_cmp view r c raw a)
  refine ⟨out, run, ?_⟩
  cases out with
  | Ok i =>
    obtain ⟨a, idx, equal⟩ := post
    exact ⟨a, idx, (byte_equality _ _).1 equal⟩
  | Err _ =>
    rintro ⟨a, mem, eq⟩
    exact post a mem ((byte_equality _ _).2 eq)

theorem listed_has_exact_slot (view : alloc.rcs.arc.Arc Str → Str) (r : RefView view) (c : StrOrder)
    (search : SearchLibraryContract view) (names : Names) (sorted : SortedNames view names)
    (raw : Str) (present : Listed view names raw) :
    ∃ i a, core.slice.Slice.binary_search_by lookupCmp names raw = .ok (.Ok i) ∧
      names.val[i.val]? = some a ∧ ExactName (view a) raw := by
  obtain ⟨out, run, post⟩ := actual_search view r c search names sorted raw
  cases out with
  | Ok i =>
    obtain ⟨a, atIdx, equal⟩ := post
    exact ⟨i, a, run, atIdx, equal⟩
  | Err _ => exact False.elim (post present)

theorem unlisted_misses (view : alloc.rcs.arc.Arc Str → Str) (r : RefView view) (c : StrOrder)
    (search : SearchLibraryContract view) (names : Names) (sorted : SortedNames view names)
    (raw : Str) (absent : ¬ Listed view names raw) :
    ∃ i, core.slice.Slice.binary_search_by lookupCmp names raw = .ok (.Err i) := by
  obtain ⟨out, run, post⟩ := actual_search view r c search names sorted raw
  cases out with
  | Ok i =>
    obtain ⟨a, idx, equal⟩ := post
    exact False.elim (absent ⟨a, List.mem_of_getElem? idx, equal⟩)
  | Err k => exact ⟨k, run⟩

theorem unique_slot {view : alloc.rcs.arc.Arc Str → Str} {names : Names}
    (sorted : SortedNames view names) {raw : Str} {i j : Usize}
    (first : SearchResult view names raw (.Ok i))
    (second : SearchResult view names raw (.Ok j)) : i = j := by
  obtain ⟨a, ia, ea⟩ := first
  obtain ⟨b, jb, eb⟩ := second
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ia
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp jb
  apply UScalar.eq_of_val_eq
  have eq : ExactName (view names.val[i.val]) (view names.val[j.val]) :=
    Eq.trans ea (Eq.symm eb)
  rcases lt_trichotomy i.val j.val with h | h | h
  · have lower := List.pairwise_iff_getElem.mp sorted i.val j.val hi hj h
    have equal := (byte_equality _ _).2 eq
    exact False.elim (by rw [equal] at lower; contradiction)
  · exact h
  · have lower := List.pairwise_iff_getElem.mp sorted j.val i.val hj hi h
    have equal := (byte_equality (view names.val[j.val]) (view names.val[i.val])).2 (Eq.symm eq)
    exact False.elim (by rw [equal] at lower; contradiction)

end

end Feelite.PrepareInput

#print axioms Feelite.PrepareInput.actual_cmp
#print axioms Feelite.PrepareInput.actual_err_map
#print axioms Feelite.PrepareInput.byte_equality
#print axioms Feelite.PrepareInput.actual_search
#print axioms Feelite.PrepareInput.listed_has_exact_slot
#print axioms Feelite.PrepareInput.unlisted_misses
#print axioms Feelite.PrepareInput.unique_slot
