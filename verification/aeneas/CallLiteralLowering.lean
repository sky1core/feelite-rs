import CallInstructions
import NumberInputs

open Aeneas Aeneas.Std

namespace Feelite.CallLowering

open feelite.number (Number)
open RestatementView (CloneReturns WideCopyValue cloneWide)
open feelite.diagnostic (Span)
open OperandCall.value (Value)
open OperandCall.alloc.rcs.arc (Arc)
open OutcomeCall.«syntax».ast (Arguments Expr NamedArguments)
open LinearScalarExtract.eval.linear (CallSite Instr LinearProgram Lower Operand Operation Site Target)

set_option linter.unusedSimpArgs false

noncomputable section

structure Library : Prop where
  copyReturns : ∀ p, CloneReturns p
  copyValue : WideCopyValue

theorem copy (lib : Library) (n : Number) :
    LinearScalarExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n := by
  cases n with
  | Narrow n =>
    simp only [LinearScalarExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearScalarExtract.number.Repr.Insts.CoreCloneClone.clone,
      LinearScalarExtract.number.NarrowNumber.Insts.CoreCloneClone.clone, Std.bind_ok]
  | Wide p =>
    obtain ⟨q, run⟩ := lib.copyReturns p
    have same := lib.copyValue p q run
    change Std.bind (Std.bind (cloneWide p) (fun q => .ok (.Wide q : Number)))
      (fun n => .ok n) = .ok (.Wide p : Number)
    simp only [run, same, Std.bind_ok]

theorem push_small {T : Type} (items : List T) (item : T)
    (room : items.length < 5) (bound : items.length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from items bound) item =
      .ok (alloc.vec.Vec.from (items ++ [item]) (by simp; scalar_tac)) := by
  unfold alloc.vec.Vec.push
  rw [dite_eq_left (by simp; scalar_tac)]
  simp [List.concat_eq_append]

structure BorrowedNone : Prop where
  result : LinearScalarExtract.core.option.Option.as_deref (core.ops.deref.DerefBoxInst NamedArguments)
    none = .ok none

structure ClonedNone : Prop where
  result : LinearScalarExtract.core.option.OptionShared0T.cloned
    LinearScalarExtract.syntax.ast.NamedArguments.Insts.CoreCloneClone none = .ok none

theorem push_empty {T : Type} (value : T) :
    alloc.vec.Vec.push (alloc.vec.Vec.new T) value =
      .ok (alloc.vec.Vec.from [value] (by simp; scalar_tac)) :=
  push_small [] value (by simp) _

theorem push_single {T : Type} (a value : T) (bound : [a].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a] bound) value =
      .ok (alloc.vec.Vec.from [a,value] (by simp; scalar_tac)) :=
  push_small [a] value (by simp) bound

theorem push_pair {T : Type} (a b value : T) (bound : [a,b].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a,b] bound) value =
      .ok (alloc.vec.Vec.from [a,b,value] (by simp; scalar_tac)) :=
  push_small [a,b] value (by simp) bound

theorem push_triple {T : Type} (a b c value : T) (bound : [a,b,c].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a,b,c] bound) value =
      .ok (alloc.vec.Vec.from [a,b,c,value] (by simp; scalar_tac)) :=
  push_small [a,b,c] value (by simp) bound

theorem append_small {T : Type} (items : List T) (item : T) (index : U32)
    (room : items.length < 5) (bound : items.length ≤ Usize.max) (size : items.length = index.val) :
    LinearScalarExtract.eval.linear.append (alloc.vec.Vec.from items bound) item =
      .ok (index, alloc.vec.Vec.from (items ++ [item]) (by simp; scalar_tac)) := by
  have len : (alloc.vec.Vec.len (alloc.vec.Vec.from items bound)).val = index.val := by
    simpa using size
  have cast : UScalar.cast .U32 (alloc.vec.Vec.len (alloc.vec.Vec.from items bound)) = index := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq, len]
    rw [len]
    scalar_tac
  have fits : (alloc.vec.Vec.len (alloc.vec.Vec.from items bound)).val ≤ U32.max := by
    rw [len]
    scalar_tac
  have converted : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
      (alloc.vec.Vec.len (alloc.vec.Vec.from items bound)) = .ok (.Ok index) := by
    simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar,
      UScalar.max_UScalarTy_U32_eq, fits, ite_true, cast]
  unfold LinearScalarExtract.eval.linear.append
  dsimp only
  rw [converted]
  simp [core.result.Result.expect, push_small items item room bound]

theorem append_empty {T : Type} (value : T) :
    LinearScalarExtract.eval.linear.append (alloc.vec.Vec.new T) value =
      .ok (0#u32, alloc.vec.Vec.from [value] (by simp; scalar_tac)) :=
  append_small [] value 0#u32 (by simp) _ (by scalar_tac)

theorem append_single {T : Type} (first second : T) (bound : [first].length ≤ Usize.max) :
    LinearScalarExtract.eval.linear.append (alloc.vec.Vec.from [first] bound) second =
      .ok (1#u32, alloc.vec.Vec.from [first, second] (by simp; scalar_tac)) :=
  append_small [first] second 1#u32 (by simp) bound (by scalar_tac)

theorem append_pair {T : Type} (a b c : T) (bound : [a,b].length ≤ Usize.max) :
    LinearScalarExtract.eval.linear.append (alloc.vec.Vec.from [a,b] bound) c =
      .ok (2#u32, alloc.vec.Vec.from [a,b,c] (by simp; scalar_tac)) :=
  append_small [a,b] c 2#u32 (by simp) bound (by scalar_tac)

theorem append_triple {T : Type} (a b c d : T) (bound : [a,b,c].length ≤ Usize.max) :
    LinearScalarExtract.eval.linear.append (alloc.vec.Vec.from [a,b,c] bound) d =
      .ok (3#u32, alloc.vec.Vec.from [a,b,c,d] (by simp; scalar_tac)) :=
  append_small [a,b,c] d 3#u32 (by simp) bound (by scalar_tac)

theorem lower_empty_bodies (program : LinearProgram) (registers : U32) :
    (do
      let iter ← alloc.vec.IntoIteratorVec.into_iter
        (alloc.vec.Vec.new (Expr × U32 × U32))
      let (body, _) ← alloc.vec.into_iter.IteratorIntoIter.next iter
      match body with
      | none => .ok { program with registers }
      | some _ => .fail .panic) = .ok { program with registers } := by
  let iter : alloc.vec.into_iter.IntoIter (Expr × U32 × U32) := alloc.vec.Vec.new _
  have start : alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32)) =
      .ok iter := rfl
  have done : alloc.vec.into_iter.IteratorIntoIter.next iter = .ok (none, iter) := rfl
  rw [start]
  simp only [bind_tc_ok, done]

def vector (xs : List α) (limit : xs.length ≤ Usize.max := by simp <;> scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs limit

def unaryArgs (child : Expr) : Arguments :=
  ⟨Slice.from [child] (by simp; scalar_tac), none⟩

def binaryArgs (left right : Expr) : Arguments :=
  ⟨Slice.from [left, right] (by simp; scalar_tac), none⟩

def site (child : Expr) : Site := ⟨child.span, .Static (toStr "evaluate")⟩

def program (span : Span)
    (values : alloc.vec.Vec Value) (names : alloc.vec.Vec (Arc Str)) (operation : Operation)
    (target : Target) (count registers : U32)
    (code : alloc.vec.Vec Instr) (sites : alloc.vec.Vec Site) : LinearProgram :=
  { code, sites, constants := values, names
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := vector [⟨target, count, none⟩]
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.new _
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    registers
    origin := ⟨span, operation⟩ }

abbrev cursor (args : Arguments) (position : Nat) (index : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Expr) :=
  ⟨⟨args.exprs, position⟩, index⟩

abbrev pull := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorSliceIter Expr)

private theorem pull_item (args : Arguments) (position : Nat) (index nextIndex : Usize)
    (child : Expr)
    (next : core.slice.iter.IteratorSliceIter.next ⟨args.exprs, position⟩ =
      .ok (some child, ⟨args.exprs, position + 1⟩))
    (successor : nextIndex.val = index.val + 1) :
    pull (cursor args position index) =
      .ok (some (index, child), cursor args (position + 1) nextIndex) := by
  obtain ⟨result, increment, value⟩ := NumberInputs.checked (Usize.add_spec
    (x := index) (y := 1#usize) (by scalar_tac))
  have increment : (index + 1#usize : Result Usize) = .ok nextIndex := by
    rw [increment, UScalar.eq_of_val_eq (by scalar_tac : result.val = nextIndex.val)]
  simp only [pull, cursor, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.iter.traits.iterator.IteratorSliceIter, next, Std.bind_ok, Std.uncurry_apply_pair, increment]

private theorem pull_end (args : Arguments) (position : Nat) (index : Usize)
    (next : core.slice.iter.IteratorSliceIter.next ⟨args.exprs, position⟩ =
      .ok (none, ⟨args.exprs, position⟩)) :
    pull (cursor args position index) = .ok (none, cursor args position index) := by
  simp only [pull, cursor, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.iter.traits.iterator.IteratorSliceIter, next, Std.bind_ok, Std.uncurry_apply_pair]

theorem pull_one (child : Expr) :
    pull (cursor (unaryArgs child) 0 0#usize) =
      .ok (some (0#usize, child), cursor (unaryArgs child) 1 1#usize) :=
  pull_item _ _ _ _ _ rfl (by scalar_tac)

theorem pull_done (child : Expr) :
    pull (cursor (unaryArgs child) 1 1#usize) =
      .ok (none, cursor (unaryArgs child) 1 1#usize) :=
  pull_end _ _ _ rfl

theorem pull_left (left right : Expr) :
    pull (cursor (binaryArgs left right) 0 0#usize) =
      .ok (some (0#usize, left), cursor (binaryArgs left right) 1 1#usize) :=
  pull_item _ _ _ _ _ rfl (by scalar_tac)

theorem pull_right (left right : Expr) :
    pull (cursor (binaryArgs left right) 1 1#usize) =
      .ok (some (1#usize, right), cursor (binaryArgs left right) 2 2#usize) :=
  pull_item _ _ _ _ _ rfl (by scalar_tac)

theorem pull_two_done (left right : Expr) :
    pull (cursor (binaryArgs left right) 2 2#usize) =
      .ok (none, cursor (binaryArgs left right) 2 2#usize) :=
  pull_end _ _ _ rfl

theorem argument_register (first count reg : U32) (index : Usize)
    (allocated : first.val + count.val ≤ U32.max) (within : index.val < count.val)
    (offset : reg.val = first.val + index.val) :
    (first + UScalar.cast .U32 index : Result U32) = .ok reg := by
  have fits : index.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
  have cast : (UScalar.cast .U32 index).val = index.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ fits
  obtain ⟨result, added, value⟩ := NumberInputs.checked (U32.add_spec
    (x := first) (y := UScalar.cast .U32 index) (by rw [cast]; omega))
  rw [added, UScalar.eq_of_val_eq (by rw [value, cast, offset] : result.val = reg.val)]

theorem cast_one : UScalar.cast .U32 (1#usize) = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> scalar_tac

theorem cast_two : UScalar.cast .U32 (2#usize) = 2#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> scalar_tac


end
end Feelite.CallLowering
