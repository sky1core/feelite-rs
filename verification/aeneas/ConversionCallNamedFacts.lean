import StringCallLiteralLowering
import ObservedCallRegisters
import PowerAccountSpend
import BinaryText

open Aeneas Aeneas.Std

namespace Feelite.CallLowering

open OperandCall.value (Value)
open feelite.number (Number)
open OutcomeCall.«syntax».ast (Arguments Expr NamedArguments)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearStringNamedExtract.eval.linear (LinearProgram Lower Site)

set_option linter.unusedSimpArgs false

noncomputable section

def namedInfo : NamedArguments := ⟨Slice.from [0#usize] (by simp; scalar_tac), 1#usize, 0#usize⟩

def namedArgs (child : Expr) : Arguments := ⟨(unaryArgs child).exprs, some namedInfo⟩

def conversionOne (root child : Expr) (value : Value) : LinearProgram :=
  let atCall : Site := ⟨root.span, .Static (toStr "string")⟩
  let base := program root.span (vector [value]) (vector []) (.Static (toStr "string")) (.Conversion .String)
    1#u32 2#u32
    (vector [.Copy 1#u32 (.Constant 0#u32), .Call 0#u32 1#u32 0#u32, .Finish 0#u32])
    (vector [site child, atCall, atCall])
  { base with calls := vector [⟨.Conversion .String, 1#u32, some namedInfo⟩] }

def Borrowed : Prop :=
  StackExtract.core.option.Option.as_deref (core.ops.deref.DerefBoxInst NamedArguments)
    (some namedInfo) = .ok (some namedInfo)

def Cloned : Prop :=
  let inst := LinearStringNamedExtract.syntax.ast.NamedArguments.Insts.CoreCloneClone
  LinearStringNamedExtract.core.option.OptionShared0T.cloned inst (some namedInfo) =
    (do
      let copy ← inst.clone namedInfo
      .ok (some copy))

def PositionsClone : Prop :=
  LinearStringNamedExtract.BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneUsize
    core.clone.CloneGlobal namedInfo.positions = .ok namedInfo.positions

def NamedPlacement (a : feelite.number.Number) : Prop :=
  let machine := CallInstructions.registers 2#u32 (vector [.Null, .Number a])
  machine.place_named 1#usize namedInfo = .ok machine

section

open LinearStringNamedExtract.eval.source_eval (Machine)
open LinearStringNamedExtract.eval.source_eval.Machine
open CallInstructions (oneWindow oneArgument registers)

private theorem index_named (v : Value) :
    ∃ put, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Value)
      (vector [.Null, v]) oneWindow = .ok (oneArgument v, put) ∧
      put (oneArgument .Null) = vector [.Null, .Null] := by
  let values : alloc.vec.Vec Value := vector [.Null, v]
  obtain ⟨⟨read, put⟩, found, vals, length, splice⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_mut_Range_spec values oneWindow (by decide) (by change (2#usize).val ≤ 2; scalar_tac))
  have read_eq : read = oneArgument v := by
    apply Slice.ext
    rw [vals, oneArgument, Slice.from_val]
    rfl
  refine ⟨put, ?_, ?_⟩
  · rw [← read_eq]; exact found
  · apply alloc.vec.Vec.ext
    rw [splice, alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]
    rfl

private theorem one_add_one : (1#usize + 1#usize : Result Usize) = .ok 2#usize := by
  obtain ⟨w, done, value⟩ := NumberInputs.checked (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  rw [done]
  congr 1
  apply UScalar.eq_of_val_eq
  scalar_tac

private theorem place_loop (a : feelite.number.Number) :
    place_named_loop ⟨vector [Value.Number a], ⟨namedInfo.positions, 0⟩⟩
      (vector [.Null, .Null]) 1#usize = .ok (vector [.Null, .Number a]) := by
  have first : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorVecIntoIter Value)
      (core.iter.traits.iterator.IteratorSliceIter Usize)
      ⟨vector [Value.Number a], ⟨namedInfo.positions, 0⟩⟩ =
      .ok (some (Value.Number a, 0#usize), ⟨vector [], ⟨namedInfo.positions, 1⟩⟩) := by
    have va : alloc.vec.into_iter.IteratorIntoIter.next (vector [Value.Number a]) =
        .ok (some (Value.Number a), vector []) := rfl
    have vb : core.slice.iter.IteratorSliceIter.next (⟨namedInfo.positions, 0⟩ : core.slice.iter.Iter Usize) =
        .ok (some 0#usize, ⟨namedInfo.positions, 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      have positive : 0 < namedInfo.positions.len.val := by
        rw [Slice.len_val]
        decide
      rw [dite_eq_left positive]
      rfl
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, va, vb, Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  rw [place_named_loop.eq_1, first]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have add0 : (1#usize + 0#usize : Result Usize) = .ok 1#usize := by
    obtain ⟨w, done, value⟩ := NumberInputs.checked (Usize.add_spec (x := 1#usize) (y := 0#usize) (by scalar_tac))
    rw [done]
    congr 1
    apply UScalar.eq_of_val_eq
    scalar_tac
  have found : Slice.index_usize (vector [Value.Null, Value.Null]).slice 1#usize = .ok .Null := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq]
    rfl
  simp only [add0, Std.bind_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq, Slice.set, Slice.setAtNat]
  have exhausted : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorVecIntoIter Value)
      (core.iter.traits.iterator.IteratorSliceIter Usize)
      ⟨vector [], ⟨namedInfo.positions, 1⟩⟩ =
      .ok (none, ⟨vector [], ⟨namedInfo.positions, 1⟩⟩) := by
    have empty : alloc.vec.into_iter.IteratorIntoIter.next (vector ([] : List Value)) =
        .ok (none, vector []) := rfl
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, empty, Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  rw [place_named_loop.eq_1, exhausted]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  congr 1

private theorem one_bound : 1 ≤ Usize.max := by scalar_tac

theorem namedPlacement (a : feelite.number.Number) : NamedPlacement a := by
  unfold NamedPlacement
  have nlen : Slice.len namedInfo.positions = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    rfl
  obtain ⟨put, initial, cleared⟩ := index_named (Value.Number a)
  obtain ⟨put0, empty, unchanged⟩ := index_named Value.Null
  have callback : place_named.closure.Insts.CoreOpsFunctionFnMutTupleMut2ValueValue.call_mut () (Value.Number a) =
      .ok (Value.Number a, (), Value.Null) := rfl
  have collected := NamedPlacementIter.collect_single _ () () (Value.Number a) Value.Null (Value.Number a) callback
  simp only [Machine.place_named, nlen, one_add_one, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [CallInstructions.registers]
  rw [show ({ start := 1#usize, «end» := 2#usize } : core.ops.range.Range Usize) = oneWindow from rfl, initial]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, core.slice.Slice.iter_mut, NamedPlacementIter.map]
  simp only [oneArgument] at collected cleared
  simp only [oneArgument]
  rw [collected]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [cleared]
  have params : namedInfo.parameters = 1#usize := rfl
  simp only [params, one_add_one, Std.bind_ok]
  have len : alloc.vec.Vec.len (vector [Value.Null, Value.Null]) = 2#usize := by
    apply UScalar.eq_of_val_eq
    rfl
  simp only [Machine.extend_registers, len, lt_self_iff_false, ite_false, Std.bind_ok]
  rw [show ({ start := 1#usize, «end» := 2#usize } : core.ops.range.Range Usize) = oneWindow from rfl, empty]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have clone : (LinearStringNamedExtract.value.Value.Insts.CoreCloneClone.clone Value.Null : Result Value)
      ⦃ fun v => v = .Null ⦄ := by
    rw [show LinearStringNamedExtract.value.Value.Insts.CoreCloneClone.clone Value.Null = .ok .Null by rfl]
    simp [Aeneas.Std.WP.spec_ok]
  obtain ⟨filled, fill_ok, _, elements⟩ := NumberInputs.checked
    (core.slice.Slice.fill.spec LinearStringNamedExtract.value.Value.Insts.CoreCloneClone (oneArgument Value.Null) .Null clone)
  have fill_eq : filled = oneArgument Value.Null := by
    apply Slice.ext
    rw [elements]
    rfl
  rw [fill_ok, fill_eq]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, unchanged]
  have bound : 1 ≤ Usize.max := one_bound
  have vin : alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.from [Value.Number a] bound) =
      .ok (vector [Value.Number a] bound) := rfl
  have zit : core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorVecIntoIter Value)
      (LinearStringNamedExtract.SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter Usize alloc.alloc.Global)
      (vector [Value.Number a] bound) namedInfo.positions =
      .ok ⟨vector [Value.Number a] bound, ⟨namedInfo.positions, 0⟩⟩ := by
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default, LinearStringNamedExtract.SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter, LinearStringNamedExtract.SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter, Std.bind_ok]
  rw [vin]
  erw [Std.bind_ok]
  erw [zit]
  erw [Std.bind_ok]
  erw [place_loop]
  simp only [Std.bind_ok]

end

theorem named_units : BinaryExtract.eval.data_units namedInfo.parameters 0#usize = .ok 0#usize := by
  obtain ⟨u, run, measured⟩ := BinaryText.data_units namedInfo.parameters 0#usize
  have unsaturated : ¬ (namedInfo.parameters.val = Usize.max ∨ (0#usize).val = Usize.max) := by
    change ¬ ((1#usize).val = Usize.max ∨ (0#usize).val = Usize.max)
    scalar_tac
  rw [BinaryText.unitCount, ite_eq_right unsaturated] at measured
  rw [run]
  exact congrArg Result.ok (UScalar.eq_of_val_eq measured)

theorem named_admission (s : Evaluation) (span : feelite.diagnostic.Span) :
    PowerBudgetExtract.eval.account_data s span (toStr "string") 0#usize = .ok (.Ok (), s) :=
  PowerAccountSpend.zero s span (toStr "string")

theorem lower_conversion_named (lib : Library)
    (borrowed : Borrowed) (cloned : Cloned) (positions : PositionsClone)
    (root child : Expr) (a : Number)
    (kind : root.kind = .Conversion .String (namedArgs child)) (arg : child.kind = .Number a) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (conversionOne root child (.Number a)) := by
  have original : Expr.mk root.span root.kind root.height = root := by cases root; rfl
  simp only [LinearProgram.lower, original]
  simp only [Lower.operation, kind, LinearStringNamedExtract.syntax.ast.Conversion.text,
    Std.bind_ok, Std.uncurry_apply_pair, lift,
    Lower.allocate, show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [kind, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  have clonedInfo : LinearStringNamedExtract.core.option.OptionShared0T.cloned
      LinearStringNamedExtract.syntax.ast.NamedArguments.Insts.CoreCloneClone (some namedInfo) =
        .ok (some namedInfo) := by
    unfold Cloned at cloned
    unfold PositionsClone at positions
    rw [cloned]
    simp only [LinearStringNamedExtract.syntax.ast.NamedArguments.Insts.CoreCloneClone,
      LinearStringNamedExtract.syntax.ast.NamedArguments.Insts.CoreCloneClone.clone,
      positions, core.clone.impls.CloneUsize.clone, lift, Std.bind_ok, bind_tc_ok]
  unfold Borrowed at borrowed
  rw [Lower.call]
  simp only [show Slice.len (unaryArgs child).exprs = 1#usize by rfl, cast_one, lift,
    Std.bind_ok, Std.uncurry_apply_pair, Lower.allocate,
    show (namedArgs child).named = some namedInfo by rfl, borrowed, clonedInfo,
    show (namedArgs child).exprs = (unaryArgs child).exprs by rfl,
    append_empty, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.collect.IntoIterator.Blanket, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  simp only [show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 by rfl,
    Std.bind_ok, Std.uncurry_apply_pair, append_empty]
  rw [Lower.call_loop]
  simp only [pull_one child,
    argument_register 1#u32 1#u32 1#u32 0#usize
      (by scalar_tac) (by scalar_tac) (by scalar_tac), lift, Std.bind_ok, Std.uncurry_apply_pair]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [arg, copy lib, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    Lower.place_constant, Lower.constant, append_empty, Lower.place_leaf, Lower.emit,
    Lower.operation, Lower.emit_at, push_small]
  simp only [show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl,
    Std.bind_ok, Std.uncurry_apply_pair, Lower.place_constant, Lower.constant, append_empty,
    Lower.place_leaf, Lower.emit, Lower.operation, arg, Lower.emit_at, push_small, lift,
    push_empty, kind]
  rw [Lower.call_loop]
  simp only [pull_done child, Std.bind_ok, Std.uncurry_apply_pair, Lower.emit, Lower.operation,
    kind, LinearStringNamedExtract.syntax.ast.Conversion.text, lift, append_pair, append_triple, Lower.emit_at,
    Lower.finish_expr, append_single, append_pair, push_single, push_pair, push_triple, push_empty,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    LinearStringNamedExtract.core.mem.take, LinearStringNamedExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact lower_empty_bodies (conversionOne root child (.Number a)) 2#u32

end
end Feelite.CallLowering
