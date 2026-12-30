import PreparedInputCalls
import OrderingHost

namespace Feelite.OrderingInput

open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation (fetch)
open OperandCall.value (Value)

noncomputable section

def Stores (slots : Slots) (seen : Bindings) : Prop :=
  ∀ i : Usize, (∀ v, (i, v) ∈ seen → fetch slots i = .ok (some v)) ∧
    (¬ Present seen i → fetch slots i = .ok none)

structure MapLibrary : Prop where
  empty : ∃ slots, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Usize Value
      (core.hash.BuildHasherDefault.Insts.CoreDefaultDefault slot_map.SlotHasher) = .ok slots ∧
    ∀ i, fetch slots i = .ok none
  occupied : ∀ {slots i v}, fetch slots i = .ok (some v) →
    ∃ old back, entry slots i = .ok (.Occupied old, back)
  vacant : ∀ {slots i}, fetch slots i = .ok none →
    ∃ free back, entry slots i = .ok (.Vacant free, back) ∧
      ∀ item, ∃ stored write, std.collections.hash.map.VacantEntry.insert free item =
        .ok (stored, write) ∧
        let updated := back (.Vacant (write stored))
        fetch updated i = .ok (some item) ∧ ∀ j, j ≠ i → fetch updated j = fetch slots j

theorem extend {slots next : Slots} {i : Usize} {item : Value} {seen : Bindings}
    (before : Stores slots seen) (free : ¬ Present seen i)
    (placed : fetch next i = .ok (some item))
    (other : ∀ j, j ≠ i → fetch next j = fetch slots j) :
    Stores next ((i, item) :: seen) := by
  intro j
  constructor
  · intro v h
    rcases List.mem_cons.mp h with eq | prior
    · cases eq
      exact placed
    · have ne : j ≠ i := by rintro rfl; exact free ⟨v, prior⟩
      rw [other j ne]
      exact (before j).1 _ prior
  · intro absent
    have ne : j ≠ i := by rintro rfl; exact absent ⟨item, List.mem_cons_self⟩
    rw [other j ne]
    apply (before j).2
    rintro ⟨x, found⟩
    exact absent ⟨x, List.mem_cons_of_mem _ found⟩

def writes (lib : MapLibrary) : MapCalls where
  contents := Stores
  empty := by
    obtain ⟨slots, made, empty⟩ := lib.empty
    exact ⟨slots, made, fun i => ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ => empty i⟩⟩
  occupied := by
    rintro slots seen i stored ⟨v, h⟩
    exact lib.occupied ((stored i).1 v h)
  available := by
    intro slots seen i stored absent
    obtain ⟨free, back, entry, store⟩ := lib.vacant ((stored i).2 absent)
    refine ⟨free, back, entry, ?_⟩
    intro item
    obtain ⟨saved, write, insert, placed, other⟩ := store item
    exact ⟨saved, write, insert, extend stored absent placed other⟩

end
end Feelite.OrderingInput
