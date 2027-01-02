import OrderingStored

namespace Feelite.OrderingInput

open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation (fetch)
open OperandCall.value (Value)

noncomputable section

abbrev duplicate :=
  std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneUsize value.Value.Insts.CoreCloneClone
    (core.hash.BuildHasherDefault.Insts.CoreCloneClone slot_map.SlotHasher) core.clone.CloneGlobal

abbrev place :=
  std.collections.hash.map.HashMap.insert (V := Value) (A := alloc.alloc.Global) core.cmp.EqUsize
    Usize.Insts.CoreHashHash (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher
      slot_map.SlotHasher.Insts.CoreDefaultDefault slot_map.SlotHasher.Insts.CoreHashHasher)

abbrev unshare :=
  alloc.rcs.arc.Arc.make_mut (core.clone.CloneToUninit.Blanket PreparedInputData.Insts.CoreCloneClone)
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone

structure UpdateLibrary : Prop where
  copied : (∀ v w, value.Value.Insts.CoreCloneClone.clone v = .ok w → w = v) → ∀ {slots copy : Slots},
    duplicate slots = .ok copy → ∀ i, fetch copy i = fetch slots i
  placed : ∀ {slots : Slots} {i item old updated}, place slots i item = .ok (old, updated) →
    fetch updated i = .ok (some item) ∧ ∀ j, j ≠ i → fetch updated j = fetch slots j
  unshared : ∀ {a held data back}, ProgramProof.read a = .ok held → unshare a = .ok (data, back) →
    (data = held ∨ PreparedInputData.Insts.CoreCloneClone.clone held = .ok data) ∧
      ∀ next, ProgramProof.read (back next) = .ok next

theorem value_clone (share : ArcClone) (v w : Value)
    (copied : value.Value.Insts.CoreCloneClone.clone v = .ok w) : w = v := by
  unfold ArcClone at share
  cases v with
  | Number n =>
    cases n <;> simp only [value.Value.Insts.CoreCloneClone.clone,
      number.Number.Insts.CoreCloneClone.clone,
      number.Repr.Insts.CoreCloneClone.clone,
      number.NarrowNumber.Insts.CoreCloneClone.clone,
      share, Std.bind_ok] at copied
    all_goals exact (Result.ok_injective copied).symm
  | _ =>
    simp only [value.Value.Insts.CoreCloneClone.clone, share,
      value.Collection.Insts.CoreCloneClone.clone, value.FunctionValue.Insts.CoreCloneClone.clone, lift,
      core.clone.impls.CloneBool.clone, core.clone.CloneUnit.clone, Std.bind_ok] at copied
    exact (Result.ok_injective copied).symm

variable {input : PreparedInput} {env : Environment} {slots : Slots} {ctx : Lookup env} {key : Str} {item : Value}

theorem set_undeclared (bound : ProgramProof.read input.backing = .ok ⟨env, slots⟩)
    (absent : ¬ Listed ctx.view ctx.names key) :
    input.set key item = .ok (.Err .UndeclaredInput, input) := by
  unfold ProgramProof.read at bound
  simp only [PreparedInput.set, bound, Std.bind_ok, unlisted_slot ctx absent,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  exact (congrArg (Std.bind · _) (Std.bind_ok _ _)).trans (Std.bind_ok _ _)

variable {table : ShapeTable ctx} {i : Usize} {shape : host_shapes.Shape}

theorem set_refused (bound : ProgramProof.read input.backing = .ok ⟨env, slots⟩) (found : ctx.Slot key i)
    (idx : table.values.val[i.val]? = some shape) {reason : BindingError}
    (bad : shape.check_prepared_value item env.evaluation_limits.data_units = .ok (.Err reason)) :
    input.set key item = .ok (.Err reason, input) := by
  obtain ⟨s, pos, load⟩ := shape_at table found
  rw [idx] at pos
  cases pos
  unfold ProgramProof.read at bound
  simp only [PreparedInput.set, bound, Std.bind_ok, at_slot ctx found, table.deref, load, bad,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  exact (congrArg (Std.bind · _) (Std.bind_ok _ _)).trans (Std.bind_ok _ _)

private theorem returned {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : Std.bind x f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | ret z => exact ⟨z, rfl, by simpa only [Std.bind_ok] using run⟩
  | vis e k => simp only [Std.bind_vis, vis_not_ok] at run
  | div => simp only [Std.bind_div, div_not_ok] at run

private theorem clone_lookups (lib : UpdateLibrary) (share : ArcClone) {data : PreparedInputData}
    (copied : PreparedInputData.Insts.CoreCloneClone.clone ⟨env, slots⟩ = .ok data) :
    data.environment = env ∧ ∀ j, fetch data.slots j = fetch slots j := by
  simp only [PreparedInputData.Insts.CoreCloneClone.clone, environment_clone _ share, Std.bind_ok] at copied
  obtain ⟨copy, copies, built⟩ := returned copied
  cases Result.ok_injective built
  exact ⟨rfl, lib.copied (value_clone share) copies⟩

theorem set_stored (lib : UpdateLibrary) (share : ArcClone)
    (bound : ProgramProof.read input.backing = .ok ⟨env, slots⟩) (found : ctx.Slot key i)
    (idx : table.values.val[i.val]? = some shape)
    (valid : shape.check_prepared_value item env.evaluation_limits.data_units = .ok (.Ok ())) {reply next}
    (run : input.set key item = .ok (reply, next)) :
    reply = .Ok () ∧ ∃ updated, ProgramProof.read next.backing = .ok ⟨env, updated⟩ ∧
      fetch updated i = .ok (some item) ∧ ∀ j, j ≠ i → fetch updated j = fetch slots j := by
  obtain ⟨s, pos, load⟩ := shape_at table found
  rw [idx] at pos
  cases pos
  have reading := bound
  unfold ProgramProof.read at reading
  simp only [PreparedInput.set, reading, Std.bind_ok, at_slot ctx found, table.deref, load, valid,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨⟨data, back⟩, own, run⟩ := returned run
  obtain ⟨⟨old, updated⟩, insert, run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨origin, write⟩ := lib.unshared bound own
  obtain ⟨new, others⟩ := lib.placed insert
  have kept : data.environment = env ∧ ∀ j, fetch data.slots j = fetch slots j := by
    rcases origin with rfl | copied
    · exact ⟨rfl, fun _ => rfl⟩
    · exact clone_lookups lib share copied
  exact ⟨rfl, updated, kept.1 ▸ write _, new, fun j other => (others j other).trans (kept.2 j)⟩

end
end Feelite.OrderingInput

#print axioms Feelite.OrderingInput.set_undeclared
#print axioms Feelite.OrderingInput.set_refused
#print axioms Feelite.OrderingInput.set_stored
