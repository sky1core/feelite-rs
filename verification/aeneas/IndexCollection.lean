import IndexInstructions

namespace Feelite.IndexCollection

open Aeneas Aeneas.Std
open OperandCall.value (Value ValueLayout LayoutUse Collection CollectionBacking)
open StackExtract.value (ValueKind)
open StackExtract.iteration.iteration_output (Size)
open LinearIndexExtract.eval.source_eval (Machine)

noncomputable section

private theorem invert {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← r; f a) = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ret a => exact ⟨a, rfl, (bind_tc_ok a f).symm.trans h⟩
  | vis e k =>
    rw [bind_tc_vis] at h
    simp at h
  | div => simp only [bind_tc_div, div_not_ok] at h

private theorem stored (a b z : ValueLayout) (k : ValueKind) (usage : LayoutUse) (ht : Usize)
    (run : StackExtract.value.ValueLayout.push_sized a b k none usage ht = .ok z) :
    z.usage = usage ∧ z.height = ht := by
  unfold StackExtract.value.ValueLayout.push_sized at run
  obtain ⟨⟨a', b'⟩, _, run⟩ := invert run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := invert run
  obtain ⟨_, _, run⟩ := invert run
  obtain ⟨_, _, run⟩ := invert run
  replace run := Result.ok_injective run
  cases run
  exact ⟨rfl, rfl⟩

private theorem bounded (z : ValueLayout)
    (check : StackExtract.value.ValueLayout.check_size z = .ok (.Ok ())) : z.usage.items.val < Usize.max := by
  unfold StackExtract.value.ValueLayout.check_size at check
  split at check
  · simp only [Result.ok.injEq, reduceCtorEq] at check
  split at check
  · simp only [Result.ok.injEq, reduceCtorEq] at check
  next h =>
    have le : z.usage.items.val ≤ (100000#usize).val := not_lt.mp h
    exact lt_of_le_of_lt le (by scalar_tac)

private theorem measures (a c z : ValueLayout) (k : ValueKind)
    (run : StackExtract.value.ValueLayout.push_checked a c k none = .ok (.Ok (), z)) :
    z.usage.items = core.num.Usize.saturating_add a.usage.items c.usage.items ∧
    z.height = core.cmp.impls.OrdUsize.max a.height (core.num.Usize.saturating_add c.height 1#usize) ∧
    z.usage.items.val < Usize.max := by
  unfold StackExtract.value.ValueLayout.push_checked at run
  simp only [feelite.core.option.Option.map_or, Std.bind_ok] at run
  obtain ⟨next, source, run⟩ := invert run
  obtain ⟨test, check, run⟩ := invert run
  cases test with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨written, push, run⟩ := invert run
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at run
    obtain ⟨usage, ht⟩ := stored a c written k next.usage next.height push
    subst z
    rw [usage, ht]
    refine ⟨?_, ?_, bounded next check⟩ <;>
      simp only [StackExtract.value.ValueLayout.with_child_size, StackExtract.value.ValueLayout.child_size,
        StackExtract.value.LayoutUse.append, lift, Std.bind_ok, Std.uncurry_apply_pair,
        Result.ok.injEq] at source <;> rw [← source]

private theorem total (m n : Usize) :
    (core.num.Usize.saturating_add m n).val = min Usize.max (m.val + n.val) := by
  change min (UScalar.max .Usize) (m.val + n.val) % 2 ^ UScalarTy.Usize.numBits = _
  have below : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalar.max_def]
    exact Nat.sub_lt (by positivity) (by decide)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_left _ _) below)]
  rw [show UScalar.max .Usize = Usize.max by scalar_tac]

def initial : Size :=
  ⟨⟨⟨1#usize, 0#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩⟩

theorem begin_size : LinearIndexExtract.iteration.iteration_output.Size.new = .ok initial := by
  simp only [LinearIndexExtract.iteration.iteration_output.Size.new, LinearIndexExtract.value.ValueLayout.empty,
    StackExtract.value.ValueLayout.empty, StackExtract.value.LayoutUse.scalar, StackExtract.value.ValueLayout.scalar,
    StackExtract.value.Kinds.EMPTY, Std.bind_ok, initial]

inductive Checked : List Value → Size → Prop
  | empty : Checked [] initial
  | append {xs : List Value} {size next : Size} {v : Value} {child : ValueLayout} :
      Checked xs size →
      StackExtract.value.Value.layout v = .ok child →
      0 < child.usage.items.val → 0 < child.height.val →
      Size.check_value size v = .ok (.Ok (), next) →
      Checked (xs ++ [v]) next

theorem layout_contract {xs : List Value} {size : Size} (trace : Checked xs size) :
    xs.length < size.layout.usage.items.val ∧
      (size.layout.height = 1#usize ↔ xs.isEmpty = true) := by
  induction trace with
  | empty => exact ⟨by decide, by simp [initial]⟩
  | @append xs size next item child before layout items height checked ih =>
    unfold Size.check_value at checked
    simp only [layout, Std.bind_ok] at checked
    obtain ⟨kind, _, checked⟩ := invert checked
    unfold Size.check_child_layout at checked
    obtain ⟨⟨result, final⟩, accepted, checked⟩ := invert checked
    simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at checked
    obtain ⟨rfl, rfl⟩ := checked
    obtain ⟨count, high, bound⟩ := measures size.layout child final kind accepted
    have itemsVal : final.usage.items.val = min Usize.max
        (size.layout.usage.items.val + child.usage.items.val) := by rw [count, total]
    constructor
    · have before := ih.1
      simp only [List.length_append, List.length_singleton]
      omega
    · have larger : (1#usize).val < (core.num.Usize.saturating_add child.height 1#usize).val := by
        rw [total]
        exact lt_min (by scalar_tac) (by omega)
      have deep : final.height ≠ 1#usize := by
        rw [high]
        unfold core.cmp.impls.OrdUsize.max
        split
        next h => exact ne_of_gt (lt_trans larger h)
        exact ne_of_gt larger
      simp [deep]

def singletonSize : Size :=
  ⟨⟨⟨2#usize, 1#usize, 0#usize⟩, 2#usize, 2#u8, 2#u8, false, none⟩⟩

theorem check_boolean (b : Bool)
    (domains : StackExtract.core.option.Option.or
      (none : Option feelite.number.render_segments.DigitDomain) none = .ok none) :
    Size.check_value initial (.Boolean b) = .ok (.Ok (), singletonSize) ∧
      Checked [.Boolean b] singletonSize := by
  let child : ValueLayout :=
    ⟨⟨1#usize, 1#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩
  have view : StackExtract.value.Value.layout (.Boolean b) = .ok child := by
    simp only [StackExtract.value.Value.layout, StackExtract.value.LayoutUse.scalar,
      StackExtract.value.ValueLayout.scalar, StackExtract.value.Kinds.EMPTY,
      StackExtract.value.LayoutUse.ATOM_BYTES, Std.bind_ok, child]
  have safe : StackExtract.value.ValueLayout.check_size
      {initial.layout with usage := singletonSize.layout.usage, height := singletonSize.layout.height} =
      .ok (.Ok ()) := by
    have fits : (20 : ℤ) < (System.Platform.numBits : ℤ) := by
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    obtain ⟨stringLimit, strings, _, _⟩ := NumberInputs.checked
      (UScalar.ShiftLeft_IScalar_spec 64#usize 10#i32 (UScalar.size .Usize) (by decide)
        (by rw [UScalarTy.Usize_numBits_eq]; exact lt_trans (by decide : (10 : ℤ) < 20) fits) rfl)
    obtain ⟨byteLimit, bytes, value, _⟩ := NumberInputs.checked
      (UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32 (UScalar.size .Usize) (by decide) fits rfl)
    change byteLimit.val = (1 * (2 : ℕ)^20) % UScalar.size .Usize at value
    have bound : 1 * 2^20 < UScalar.size .Usize := by
      rw [UScalar.size, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    rw [Nat.mod_eq_of_lt bound] at value
    simp (disch := scalar_tac) [StackExtract.value.ValueLayout.check_size, singletonSize,
      StackExtract.limits.MAX_VALUE_DEPTH, StackExtract.limits.MAX_VALUE_ITEMS,
      StackExtract.limits.MAX_VALUE_STRING_BYTES, StackExtract.limits.MAX_VALUE_BYTES, strings, bytes, value]
  have kind : StackExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq .Boolean .List = .ok false := by
    simp [ValueKind.Insts.CoreCmpPartialEqValueKind.eq, ValueKind.read_discriminant]
  have measured : StackExtract.value.ValueLayout.with_child_size initial.layout child 0#usize =
      .ok {initial.layout with usage := singletonSize.layout.usage, height := singletonSize.layout.height} := by
    have add11 : core.num.Usize.saturating_add 1#usize 1#usize = 2#usize := by
      apply UScalar.eq_of_val_eq
      rw [total]
      scalar_tac
    have add01 : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [total]
      scalar_tac
    have add00 : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize := by
      apply UScalar.eq_of_val_eq
      rw [total]
      scalar_tac
    simp only [StackExtract.value.ValueLayout.with_child_size, StackExtract.value.ValueLayout.child_size,
      StackExtract.value.LayoutUse.append, initial, child, singletonSize, lift, Std.bind_ok,
      Std.uncurry_apply_pair, add11, add01, add00]
    rfl
  have check : Size.check_value initial (.Boolean b) = .ok (.Ok (), singletonSize) := by
    simp only [Size.check_value, Size.check_child_layout, view, StackExtract.value.Value.kind,
      StackExtract.value.ValueLayout.push_checked, feelite.core.option.Option.map_or, measured, safe,
      core.result.Result.Insts.CoreOpsTry.branch, StackExtract.value.ValueLayout.push_sized,
      Std.bind_ok, core.option.Option.is_none, kind]
    have mask : StackExtract.value.Kinds.of .Boolean = .ok 2#u8 := by
      have discr : read_discriminant ValueKind.Boolean = 1#isize := by
        simp [read_discriminant, ValueKind.read_discriminant]
      have cast : IScalar.hcast .U8 1#isize = 1#u8 := by apply UScalar.eq_of_val_eq; scalar_tac
      obtain ⟨v, run, _, h⟩ := NumberInputs.checked (U8.ShiftLeft_spec 1#u8 1#u8 (by decide))
      simp only [StackExtract.value.Kinds.of, discr, cast, lift, Std.bind_ok, run]
      exact congrArg Result.ok ((U8.eq_equiv_bv_eq v 2#u8).mpr h)
    have union : StackExtract.value.Kinds.union 0#u8 2#u8 = .ok 2#u8 := by
      simp only [StackExtract.value.Kinds.union, lift, Std.bind_ok]
      rfl
    simp [Option.isNone_none, mask, Std.bind_assoc, initial, child, domains, singletonSize]
    erw [Std.bind_ok, union, Std.bind_ok, Std.bind_ok, union, Std.bind_ok]
  exact ⟨check, Checked.append Checked.empty view (by decide) (by decide) check⟩

def ArcCreate : Prop :=
  ∀ backing : CollectionBacking Value,
    StackExtract.alloc.rcs.arc.Arc.new backing = .ok ⟨backing⟩

theorem assemble (create : ArcCreate) (rows : alloc.vec.Vec Value) (size : Size)
    (checked : Checked rows.val size) :
    LinearIndexExtract.value.Collection.with_layout rows size.layout =
      .ok ⟨⟨⟨rows, size.layout⟩⟩⟩ := by
  obtain ⟨extra, height⟩ := layout_contract checked
  have items : rows.len < size.layout.usage.items := by simpa using extra
  have shape : (size.layout.height = 1#usize) = (rows.length = 0) := by
    apply propext
    rw [height]
    simp [alloc.vec.Vec.length]
  unfold ArcCreate at create
  simp only [LinearIndexExtract.value.Collection.with_layout, StackExtract.value.Collection.with_layout,
    items, shape, alloc.vec.Vec.is_empty, massert, decide_eq_true_eq, eq_self, ↓reduceIte, Std.bind_ok, create]

abbrev Registers := core.ops.range.Range U32

abbrev nextRegister := core.iter.range.IteratorRange.next core.iter.range.StepU32

inductive Reads : Registers → Machine → List Value → Machine → Prop
  | done {range rest : Registers} {m : Machine} :
      nextRegister range = .ok (none, rest) → Reads range m [] m
  | more {range rest : Registers} {m after last : Machine} {reg : U32} {value : Value} {vs : List Value} :
      nextRegister range = .ok (some reg, rest) →
      m.take_temp reg = .ok (value, after) →
      Reads rest after vs last →
      Reads range m (value :: vs) last

theorem take_registers {range : Registers} {before after : Machine} {xs : List Value}
    (reads : Reads range before xs after) (rows : alloc.vec.Vec Value)
    (room : rows.val.length + xs.length ≤ Usize.max) :
    ∃ out, before.take_list_loop range rows = .ok (after, out) ∧ out.val = rows.val ++ xs := by
  induction reads generalizing rows with
  | done stop =>
    exact ⟨rows, by rw [Machine.take_list_loop.eq_def]; simp only [stop, Std.bind_ok, Std.uncurry_apply_pair],
      (List.append_nil _).symm⟩
  | @more range rest before middle after reg value values next take tail ih =>
    have available : rows.val.length < Usize.max := by simp only [List.length_cons] at room; omega
    obtain ⟨inserted, pushed, contents⟩ := NumberInputs.checked (alloc.vec.Vec.push_spec rows value available)
    have fits : inserted.val.length + values.length ≤ Usize.max := by
      simp only [contents, List.length_append, List.length_cons, List.length_nil] at ⊢ room
      omega
    obtain ⟨out, run, saved⟩ := ih inserted fits
    refine ⟨out, ?_, by simpa only [contents, List.append_assoc, List.singleton_append] using saved⟩
    rw [Machine.take_list_loop.eq_def]
    simp only [next, take, pushed, run, Std.bind_ok, Std.uncurry_apply_pair]

theorem take_checked (create : ArcCreate) (m after : Machine) (first count stop : U32)
    (xs : List Value) (size : Size) (remaining : alloc.vec.Vec Size)
    (checked : Checked xs size)
    (endReg : (first + count : Result U32) = .ok stop)
    (reads : Reads ⟨first, stop⟩ m xs after)
    (pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global after.collections = .ok (some size, remaining)) :
    ∃ (rows : alloc.vec.Vec Value), rows.val = xs ∧
      m.take_list first count =
        .ok (.List ⟨⟨⟨rows, size.layout⟩⟩⟩, {after with collections := remaining}) := by
  let empty := alloc.vec.Vec.with_capacity Value (UScalar.cast .Usize count)
  have room : empty.val.length + xs.length ≤ Usize.max := by
    have sz := (layout_contract checked).1
    have bounded : size.layout.usage.items.val ≤ Usize.max := by scalar_tac
    simpa [empty, alloc.vec.Vec.with_capacity] using (Nat.le_of_lt (lt_of_lt_of_le sz bounded))
  obtain ⟨rows, take, contents⟩ := take_registers reads empty room
  have order : rows.val = xs := by simpa [empty, alloc.vec.Vec.with_capacity] using contents
  have permitted : Checked rows.val size := order ▸ checked
  refine ⟨rows, order, ?_⟩
  simp only [Machine.take_list, lift, endReg, Std.bind_ok, Std.uncurry_apply_pair,
    show alloc.vec.Vec.with_capacity Value (UScalar.cast .Usize count) = empty by rfl,
    take, pop, core.option.Option.expect, Result.ofOption,
    LinearIndexExtract.iteration.iteration_output.Size.collection_layout, assemble create rows size permitted]

end
end Feelite.IndexCollection
