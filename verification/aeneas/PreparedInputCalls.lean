import InputRow

namespace Feelite.PrepareInput
open Aeneas Aeneas.Std Result ControlFlow
open PrepareInputExtract
open PrepareInputExtract.environment

noncomputable section

abbrev Bindings := List (Usize × value.Value)

def Present (seen : Bindings) (i : Usize) : Prop := ∃ v, (i, v) ∈ seen

structure MapCalls where
  contents : Slots → Bindings → Prop
  empty : ∃ slots, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Usize
    value.Value (core.hash.BuildHasherDefault.Insts.CoreDefaultDefault slot_map.SlotHasher) =
    .ok slots ∧ contents slots []
  occupied : ∀ {slots seen i}, contents slots seen → Present seen i →
    ∃ old back, entry slots i = .ok (.Occupied old, back)
  available : ∀ {slots seen i}, contents slots seen → ¬ Present seen i →
    ∃ free back, entry slots i = .ok (.Vacant free, back) ∧
      ∀ item, ∃ stored write, std.collections.hash.map.VacantEntry.insert free item =
        .ok (stored, write) ∧ contents (back (.Vacant (write stored))) ((i, item) :: seen)

variable {T I : Type} {it : InputIt T I} {env : Environment}
    {input : T} {cur : I} {seen : Bindings}

theorem unfold_loop (iter : InputIt T I) (owner : Environment) (pos : I)
    (slots : Slots) :
    Environment.prepare_input_loop iter pos owner slots = (do
      let step ← Environment.prepare_input_loop.body iter owner pos slots
      match step with
      | cont (next, slots') =>
          Environment.prepare_input_loop iter next owner slots'
      | done r => ok r) := by
  unfold Environment.prepare_input_loop
  rw [loop.eq_1]
  congr 1
  funext step
  rcases step with ⟨next, slots'⟩ | r <;> rfl

def Reached (maps : MapCalls) (iter : InputIt T I) (owner : Environment) (values : T)
    (pos : I) (stored : Bindings) : Prop :=
  ∃ slots, maps.contents slots stored ∧
    Environment.prepare_input iter owner values =
      Environment.prepare_input_loop iter pos owner slots

theorem initial (maps : MapCalls) (iter : InputIt T I) (owner : Environment)
    (init : iter.into_iter input = .ok cur) :
    Reached maps iter owner input cur [] := by
  obtain ⟨slots, start, noItems⟩ := maps.empty
  exact ⟨slots, noItems, by
    simp [Environment.prepare_input, start, init, Std.bind_ok]⟩

variable {maps : MapCalls}

def ArcClone : Prop :=
  ∀ {α : Type} (a : alloc.rcs.arc.Arc α), alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone a = .ok a

theorem environment_clone (owner : Environment) (share : ArcClone) :
    Environment.Insts.CoreCloneClone.clone owner = .ok owner := by
  unfold ArcClone at share
  simp [Environment.Insts.CoreCloneClone.clone, share, Std.bind_ok,
    feelite_decnum.DecimalScale.Insts.CoreCloneClone.clone, DivisionMode.Insts.CoreCloneClone.clone,
    EvaluationLimits.Insts.CoreCloneClone.clone]

theorem complete (ready : Reached maps it env input cur seen) {last : I}
    (stop : it.iteratorInst.next cur = .ok (none, last)) (share : ArcClone)
    (allocate : ∀ slots : Slots, maps.contents slots seen →
      ∃ backing, alloc.rcs.arc.Arc.new (⟨env, slots⟩ : PreparedInputData) = .ok backing) :
    ∃ slots backing, maps.contents slots seen ∧
      alloc.rcs.arc.Arc.new (⟨env, slots⟩ : PreparedInputData) = .ok backing ∧
      Environment.prepare_input it env input = .ok (.Ok ⟨backing⟩) := by
  obtain ⟨slots, holds, run⟩ := ready
  obtain ⟨backing, make⟩ := allocate slots holds
  refine ⟨slots, backing, holds, make, ?_⟩
  rw [run, unfold_loop]
  simp [Environment.prepare_input_loop.body, stop, environment_clone env share, make, Std.bind_ok]

variable {next : I} {raw : Str} {item : value.Value}

theorem serve (ready : Reached maps it env input cur seen)
    (ctx : Lookup env) (table : ShapeTable ctx)
    (step : it.iteratorInst.next cur = .ok (some (raw, item), next)) :
      (¬ Listed ctx.view ctx.names raw →
        Environment.prepare_input it env input = .ok (.Err .UndeclaredInput)) ∧
      (∀ i, ctx.Slot raw i →
        (Present seen i → Environment.prepare_input it env input = .ok (.Err .DuplicateInput)) ∧
        (¬ Present seen i →
          ∃ shape, table.values.val[i.val]? = some shape ∧
            (∀ reason, host_shapes.Shape.check_prepared_value shape item env.evaluation_limits.data_units =
              .ok (.Err reason) →
              Environment.prepare_input it env input = .ok (.Err reason)) ∧
            (host_shapes.Shape.check_prepared_value shape item env.evaluation_limits.data_units =
              .ok (.Ok ()) →
              Reached maps it env input next ((i, item) :: seen)))) := by
  obtain ⟨slots, holds, run⟩ := ready
  let row : Row it := ⟨cur, next, slots, raw, item, step⟩
  have finish : ∀ reason, row.body env = .ok (.done (.Err reason)) →
      Environment.prepare_input it env input = .ok (.Err reason) := by
    intro reason terminated
    rw [run, unfold_loop]
    change Environment.prepare_input_loop.body it env cur slots = _ at terminated
    simp only [terminated, Std.bind_ok]
  refine ⟨fun absent => finish _ (unlisted_halts row ctx absent), ?_⟩
  intro i matchAt
  constructor
  · intro duplicate
    obtain ⟨old, back, taken⟩ := maps.occupied holds duplicate
    exact finish _ (duplicate_halts row ctx matchAt taken)
  intro missing
  obtain ⟨free, back, vacant, insert⟩ := maps.available holds missing
  let proof : Vacant row ctx i := ⟨matchAt, free, back, vacant⟩
  obtain ⟨shape, idx, _⟩ := shape_at table matchAt
  refine ⟨shape, idx, fun _ fail => finish _ (shape_failure proof table idx fail), ?_⟩
  intro accepted
  obtain ⟨stored, write, update, extended⟩ := insert item
  have resumed := insert_step proof table idx accepted update
  refine ⟨_, extended, ?_⟩
  rw [run, unfold_loop]
  change Environment.prepare_input_loop.body it env cur slots = _ at resumed
  simp only [resumed, Std.bind_ok]
  rfl

inductive Prefix (iter : InputIt T I) (values : T) (ctx : Lookup env) (table : ShapeTable ctx) :
    I → Bindings → Prop
  | start {first} (start : iter.into_iter values = .ok first) :
      Prefix iter values ctx table first []
  | accept {pos rest stored key val i shape}
      (before : Prefix iter values ctx table pos stored)
      (step : iter.iteratorInst.next pos = .ok (some (key, val), rest))
      (found : ctx.Slot key i) (newSlot : ¬ Present stored i)
      (atIdx : table.values.val[i.val]? = some shape)
      (valid : host_shapes.Shape.check_prepared_value shape val env.evaluation_limits.data_units = .ok (.Ok ())) :
      Prefix iter values ctx table rest ((i, val) :: stored)

variable {ctx : Lookup env} {table : ShapeTable ctx}

theorem prefix_result (memory : MapCalls)
    (before : Prefix it input ctx table cur seen) :
    Reached memory it env input cur seen ∧
      (seen.map Prod.fst).Nodup := by
  induction before with
  | start beginRows =>
    exact ⟨initial memory it env beginRows, by simp⟩
  | accept before step found newSlot atIdx valid ih =>
    obtain ⟨ready, unique⟩ := ih
    obtain ⟨s, idx, _, advance⟩ := (serve ready ctx table step).2 _ found |>.2 newSlot
    rw [atIdx] at idx
    cases idx
    refine ⟨advance valid, ?_⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, unique⟩
    rintro mem
    obtain ⟨⟨k, v⟩, atKey, same⟩ := List.mem_map.mp mem
    dsimp only at same
    exact newSlot ⟨v, same ▸ atKey⟩

theorem slot_provenance (before : Prefix it input ctx table cur seen) :
    ∀ i ∈ seen.map Prod.fst, ∃ rawKey, ctx.Slot rawKey i := by
  induction before with
  | start => simp
  | accept before step found newSlot atIdx valid ih =>
    intro i mem
    rw [List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | prior
    · exact ⟨_, found⟩
    · exact ih i prior

theorem declaration_bound (memory : MapCalls)
    (before : Prefix it input ctx table cur seen) : seen.length ≤ ctx.names.val.length := by
  have unique := (prefix_result memory before).2.map
    (f := fun i : Usize => i.val) (fun _ _ eq => UScalar.eq_of_val_eq eq)
  have included : (seen.map Prod.fst).map (fun i => i.val) ⊆ List.range ctx.names.val.length := by
    intro j hit
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hit
    obtain ⟨_, _, pos, _⟩ := slot_provenance before i mem
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose
  simpa using unique.length_le_of_subset included

theorem reject_name (memory : MapCalls)
    (before : Prefix it input ctx table cur seen)
    (step : it.iteratorInst.next cur = .ok (some (raw, item), next))
    (absent : ¬ Listed ctx.view ctx.names raw) :
    Environment.prepare_input it env input = .ok (.Err .UndeclaredInput) :=
  (serve (prefix_result memory before).1 ctx table step).1 absent

theorem reject_duplicate (memory : MapCalls)
    (before : Prefix it input ctx table cur seen)
    (step : it.iteratorInst.next cur = .ok (some (raw, item), next))
    {i : Usize} (atIdx : ctx.Slot raw i) (duplicate : Present seen i) :
    Environment.prepare_input it env input = .ok (.Err .DuplicateInput) :=
  ((serve (prefix_result memory before).1 ctx table step).2 _ atIdx).1 duplicate

end

end Feelite.PrepareInput

#print axioms Feelite.PrepareInput.unfold_loop
#print axioms Feelite.PrepareInput.initial
#print axioms Feelite.PrepareInput.serve
#print axioms Feelite.PrepareInput.environment_clone
#print axioms Feelite.PrepareInput.complete
#print axioms Feelite.PrepareInput.prefix_result
#print axioms Feelite.PrepareInput.slot_provenance
#print axioms Feelite.PrepareInput.declaration_bound
#print axioms Feelite.PrepareInput.reject_name
#print axioms Feelite.PrepareInput.reject_duplicate
