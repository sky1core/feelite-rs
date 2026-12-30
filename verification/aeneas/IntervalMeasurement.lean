import IntervalBuilder

open Aeneas Aeneas.Std

namespace Feelite.IntervalMeasurement

open OperandCall.value (Value ValueLayout LayoutUse Collection CollectionBacking)
open StackExtract.value (ValueKind)
open LinearIntervalExtract.iteration.iteration_output (Size)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open IntervalBuilder (Shared Owned)

noncomputable section

def room {α : Type} (xs : alloc.vec.Vec α) : Prop := xs.val.length < Usize.max

def extend {α : Type} (xs : alloc.vec.Vec α) (v : α) (h : room xs) : alloc.vec.Vec α :=
  alloc.vec.Vec.from (xs.val.concat v) (by simp; exact h)

theorem append {α : Type} (xs : alloc.vec.Vec α) (v : α) (h : room xs) :
    alloc.vec.Vec.push xs v = .ok (extend xs v h) := by
  unfold alloc.vec.Vec.push
  dsimp only
  rw [dite_eq_left (by simp [show xs.val.length + 1 ≤ Usize.max from h])]
  rfl


def saved (output : ListBuilder) (v : Value) (sz : Size) (ho : room output.values) : ListBuilder :=
  ⟨extend output.values v ho, sz⟩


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


def Valid (xs : alloc.vec.Vec Value) (sz : Size) : Prop :=
  xs.val.length < sz.layout.usage.items.val ∧ sz.layout.usage.items.val < Usize.max

def positive (c : ValueLayout) : Prop := 0 < c.usage.items.val ∧ 0 < c.height.val

def Measured (v : Value) : Prop :=
  match v with
  | .List _ | .Context _ => ∀ c, StackExtract.value.Value.layout v = .ok c → positive c
  | _ => True

private theorem child (v : Value) (h : Measured v) (c : ValueLayout)
    (get : StackExtract.value.Value.layout v = .ok c) : positive c := by
  cases v with
  | List _ | Context _ => exact h c get
  | String _ | Number _ =>
    simp only [StackExtract.value.Value.layout] at get
    obtain ⟨_, _, get⟩ := invert get
    obtain ⟨_, _, get⟩ := invert get
    simp only [StackExtract.value.LayoutUse.scalar, StackExtract.value.ValueLayout.scalar,
      Std.bind_ok, Result.ok.injEq] at get
    subst c
    change 0 < (1#usize).val ∧ 0 < (1#usize).val
    decide
  | Null | Boolean _ | Function _ =>
    simp only [StackExtract.value.Value.layout, StackExtract.value.LayoutUse.scalar,
      StackExtract.value.ValueLayout.scalar, Std.bind_ok, Result.ok.injEq] at get
    subst c
    change 0 < (1#usize).val ∧ 0 < (1#usize).val
    decide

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
  obtain ⟨key, _, run⟩ := invert run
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

theorem grow (output : ListBuilder) (v : Value) (sz : Size) (ho : room output.values)
    (h : Valid output.values output.logical_size) (m : Measured v)
    (run : Size.check_value output.logical_size v = .ok (.Ok (), sz)) :
    Valid (extend output.values v ho) sz ∧ sz.layout.height ≠ 1#usize := by
  unfold Size.check_value at run
  obtain ⟨c, layout, run⟩ := invert run
  obtain ⟨k, _, run⟩ := invert run
  unfold StackExtract.iteration.iteration_output.Size.check_child_layout at run
  obtain ⟨⟨r, z⟩, push, run⟩ := invert run
  simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  obtain ⟨items, ht, max⟩ := measures output.logical_size.layout c z k push
  obtain ⟨ci, ch⟩ := child v m c layout
  obtain ⟨base, cap⟩ := h
  refine ⟨⟨?_, max⟩, ?_⟩
  · have count : z.usage.items.val =
        min Usize.max (output.logical_size.layout.usage.items.val + c.usage.items.val) := by
      rw [items, BinaryText.total]
    simp only [extend, alloc.vec.Vec.from_val, List.length_concat]
    omega
  · change z.height ≠ 1#usize
    rw [ht]
    have larger : (1#usize).val < (core.num.Usize.saturating_add c.height 1#usize).val := by
      rw [BinaryText.total]
      exact lt_min (by scalar_tac) (by omega)
    unfold core.cmp.impls.OrdUsize.max
    split
    next h => exact ne_of_gt (lt_trans larger h)
    exact ne_of_gt larger


def Fits (xs : alloc.vec.Vec Value) (sz : Size) : Prop :=
  sz.layout.usage.items > xs.len ∧ sz.layout.height ≠ 1#usize

theorem finish (lib : Shared) (output : ListBuilder) (v : Value) (sz : Size) (ho : room output.values)
    (ok : Fits (extend output.values v ho) sz) :
    ∃ c, Owned (extend output.values v ho) sz c ∧
      StackExtract.value.Collection.with_layout (extend output.values v ho) sz.layout = .ok c := by
  obtain ⟨a, build, owns⟩ := lib ⟨extend output.values v ho, sz.layout⟩
  refine ⟨⟨a⟩, owns, ?_⟩
  have ne : (extend output.values v ho).length ≠ 0 := by simp [extend]
  simp only [StackExtract.value.Collection.with_layout,
    ok.1, ok.2, alloc.vec.Vec.is_empty, ne, decide_false, Bool.false_eq_true, eq_self, massert, ite_true, build, Std.bind_ok]


end
end Feelite.IntervalMeasurement
