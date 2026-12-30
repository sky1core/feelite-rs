import OrderingNames
import ProgramSource

namespace Feelite.OrderingInput

open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation (fetch)
open OperandCall.value (Value)

noncomputable section

variable {T I : Type} {it : InputIt T I} {env : Environment}
  {ctx : Lookup env} {table : ShapeTable ctx}
  {input : T} {cur : I} {seen : Bindings}


variable {rows : Arguments} {last : I}

def Provided (rows : Arguments) (key : Str) : Prop :=
  ∃ v, (rawBytes key, v) ∈ supplied rows

def Agrees (ctx : Lookup env) (rows : Arguments) (slots : Slots) : Prop :=
  ∀ {key i}, ctx.Slot key i →
    (∀ v, fetch slots i = .ok (some v) ↔ (rawBytes key, v) ∈ supplied rows) ∧
    (fetch slots i = .ok none ↔ ¬ Provided rows key)

theorem agreement {slots : Slots} (stored : Stores slots seen) (actual : Corresponds ctx rows seen) :
    Agrees ctx rows slots := by
  intro key i declared
  have present : Present seen i ↔ Provided rows key := exists_congr (actual declared)
  have get : ∀ v, (rawBytes key, v) ∈ supplied rows → fetch slots i = .ok (some v) :=
    fun v h => (stored i).1 v ((actual declared v).mpr h)
  have missing : ¬ Provided rows key → fetch slots i = .ok none :=
    fun h => (stored i).2 (mt present.mp h)
  refine ⟨fun v => ⟨?_, get v⟩, ⟨?_, missing⟩⟩
  · intro hit
    by_cases existsKey : Provided rows key
    · obtain ⟨x, given⟩ := existsKey
      have eq := Option.some.inj (Result.ok_injective ((get x given).symm.trans hit))
      exact eq ▸ given
    · rw [missing existsKey] at hit
      cases Result.ok_injective hit
  · rintro absent ⟨v, given⟩
    rw [get v given] at absent
    cases Result.ok_injective absent

structure SharedInput : Prop where
  clone : ArcClone
  store : ∀ d : PreparedInputData, ∃ a, alloc.rcs.arc.Arc.new d = .ok a ∧ ProgramProof.read a = .ok d
  same : ∀ id : alloc.rcs.arc.Arc EnvironmentIdentity,
    ProgramExtract.alloc.rcs.arc.Arc.ptr_eq alloc.alloc.Global id id = .ok true

theorem build (lib : MapLibrary) (memory : SharedInput)
    (feed : Feed it input cur rows) (stop : it.iteratorInst.next cur = .ok (none, last))
    (distinct : (names rows).Nodup) (valid : ∀ r ∈ rows, Valid ctx table r) :
    ∃ arg slots, Environment.prepare_input it env input = .ok (.Ok arg) ∧
      ProgramProof.read arg.backing = .ok (⟨env, slots⟩ : PreparedInputData) ∧ Agrees ctx rows slots := by
  obtain ⟨seen, before, actual⟩ := trace feed distinct valid
  have ready := (prefix_result (writes lib) before).1
  have completed := complete ready stop memory.clone
    (fun slots _ => (memory.store ⟨env, slots⟩).imp (fun _ h => h.1))
  refine completed.elim (fun slots => ?_)
  intro result
  refine result.elim (fun backing proof => ?_)
  obtain ⟨a, same, loaded⟩ := memory.store ⟨env, slots⟩
  have eq := Result.ok_injective (same.symm.trans proof.2.1)
  subst a
  exact ⟨⟨backing⟩, slots, proof.2.2, loaded, agreement proof.1 actual⟩

end
end Feelite.OrderingInput
