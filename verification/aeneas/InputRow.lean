import InputCapacity
import InputLookup

namespace Feelite.PrepareInput
open Aeneas Aeneas.Std Result ControlFlow
open PrepareInputExtract
open PrepareInputExtract.environment

noncomputable section

variable {T I : Type} {it : InputIt T I} {env : Environment}

structure Row (iter : InputIt T I) where
  cur : I
  next : I
  slots : Slots
  raw : Str
  item : value.Value
  step : iter.iteratorInst.next cur = .ok (some (raw, item), next)

abbrev Row.body (row : Row it) (self : Environment) :=
  Environment.prepare_input_loop.body it self row.cur row.slots

structure Lookup (owner : Environment) where
  names : Names
  view : alloc.rcs.arc.Arc Str → Str
  read : RefView view
  order : StrOrder
  search : SearchLibraryContract view
  sorted : SortedNames view names
  deref : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global owner.names = .ok names

abbrev Lookup.Slot (ctx : Lookup env) (raw : Str) (i : Usize) :=
  SearchResult ctx.view ctx.names raw (.Ok i)

theorem unlisted_slot (ctx : Lookup env) {raw : Str} (absent : ¬ Listed ctx.view ctx.names raw) :
    Environment.slot env raw = .ok (.Err .UndeclaredInput) := by
  obtain ⟨k, miss⟩ := unlisted_misses ctx.view ctx.read ctx.order ctx.search ctx.names
    ctx.sorted raw absent
  simp only [Environment.slot, ctx.deref, Std.bind_ok, miss, actual_err_map]

theorem at_slot (ctx : Lookup env) {raw : Str} {i : Usize} (matchAt : ctx.Slot raw i) :
    Environment.slot env raw = .ok (.Ok i) := by
  obtain ⟨a, idx, eq⟩ := matchAt
  obtain ⟨j, b, hit, pos, beq⟩ := listed_has_exact_slot ctx.view ctx.read ctx.order
    ctx.search ctx.names ctx.sorted raw ⟨a, List.mem_of_getElem? idx, eq⟩
  have same : j = i := unique_slot (raw := raw) ctx.sorted ⟨b, pos, beq⟩ ⟨a, idx, eq⟩
  subst same
  simp only [Environment.slot, ctx.deref, Std.bind_ok, hit, core.result.Result.map_err]

theorem unlisted_halts (row : Row it) (ctx : Lookup env)
    (absent : ¬ Listed ctx.view ctx.names row.raw) :
    row.body env = .ok (.done (.Err .UndeclaredInput)) := by
  simp [Row.body, Environment.prepare_input_loop.body, row.step, Std.bind_ok,
    unlisted_slot ctx absent, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

abbrev entry (slots : Slots) (i : Usize) :=
  std.collections.hash.map.HashMap.entry core.cmp.EqUsize Usize.Insts.CoreHashHash
    (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher
      slot_map.SlotHasher.Insts.CoreDefaultDefault slot_map.SlotHasher.Insts.CoreHashHasher)
    slots i

theorem duplicate_halts (row : Row it) (ctx : Lookup env)
    {i : Usize} (matchAt : ctx.Slot row.raw i) {occupied back}
    (existsAt : entry row.slots i = .ok (.Occupied occupied, back)) :
    row.body env = .ok (.done (.Err .DuplicateInput)) := by
  have hit := at_slot ctx matchAt
  unfold entry at existsAt
  simp [Row.body, Environment.prepare_input_loop.body, row.step, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hit, existsAt]

abbrev Shapes := Slice host_shapes.Shape

structure ShapeTable (ctx : Lookup env) where
  values : Shapes
  same_length : values.val.length = ctx.names.val.length
  deref : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global env.shapes = .ok values

theorem shape_at {ctx : Lookup env} (table : ShapeTable ctx) {raw : Str} {i : Usize}
    (matchAt : ctx.Slot raw i) :
    ∃ shape, table.values.val[i.val]? = some shape ∧
      Slice.index_usize table.values i = .ok shape := by
  obtain ⟨a, atIdx, _⟩ := matchAt
  have bound : i.val < table.values.val.length := by
    rw [table.same_length]
    exact (List.getElem?_eq_some_iff.mp atIdx).choose
  have found := Slice.index_usize_spec table.values i bound
  refine ⟨table.values.val[i.val], List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩, ?_⟩
  generalize Slice.index_usize table.values i = res at *
  cases res with
  | ret x => rw [(WP.spec_ok x).1 found]
  | vis _ _ => simp only [WP.spec_vis] at found
  | div => simp only [WP.spec_div] at found

structure Vacant (row : Row it) (ctx : Lookup env) (i : Usize) where
  matchAt : ctx.Slot row.raw i
  free : std.collections.hash.map.VacantEntry Usize value.Value alloc.alloc.Global
  back : std.collections.hash.map.Entry Usize value.Value alloc.alloc.Global → Slots
  empty : entry row.slots i = .ok (.Vacant free, back)

theorem shape_failure {row : Row it} {ctx : Lookup env} {i : Usize}
    (vacant : Vacant row ctx i) (table : ShapeTable ctx) {shape reason}
    (atIdx : table.values.val[i.val]? = some shape)
    (reject : host_shapes.Shape.check_prepared_value shape row.item env.evaluation_limits.data_units =
      .ok (.Err reason)) :
    row.body env = .ok (.done (.Err reason)) := by
  obtain ⟨s, pos, fetch⟩ := shape_at table vacant.matchAt
  rw [atIdx] at pos
  cases pos
  have hit := at_slot ctx vacant.matchAt
  have empty := vacant.empty
  unfold entry at empty
  simp [Row.body, Environment.prepare_input_loop.body, row.step, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hit, empty, table.deref, fetch, reject,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem insert_step {row : Row it} {ctx : Lookup env} {i : Usize}
    (vacant : Vacant row ctx i) (table : ShapeTable ctx) {shape stored write}
    (atIdx : table.values.val[i.val]? = some shape)
    (accept : host_shapes.Shape.check_prepared_value shape row.item env.evaluation_limits.data_units =
      .ok (.Ok ()))
    (insert : std.collections.hash.map.VacantEntry.insert vacant.free row.item =
      .ok (stored, write)) :
    row.body env =
      .ok (.cont (row.next, vacant.back (.Vacant (write stored)))) := by
  obtain ⟨s, pos, fetch⟩ := shape_at table vacant.matchAt
  rw [atIdx] at pos
  cases pos
  have hit := at_slot ctx vacant.matchAt
  have empty := vacant.empty
  unfold entry at empty
  simp [Row.body, Environment.prepare_input_loop.body, row.step, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hit, empty, table.deref, fetch, accept, insert]

end

end Feelite.PrepareInput

#print axioms Feelite.PrepareInput.unlisted_slot
#print axioms Feelite.PrepareInput.at_slot
#print axioms Feelite.PrepareInput.unlisted_halts
#print axioms Feelite.PrepareInput.duplicate_halts
#print axioms Feelite.PrepareInput.shape_at
#print axioms Feelite.PrepareInput.shape_failure
#print axioms Feelite.PrepareInput.insert_step
