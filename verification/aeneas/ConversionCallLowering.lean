import StringCallLiteralLowering

open Aeneas Aeneas.Std

namespace Feelite.CallLowering

open feelite.number (Number)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open LinearStringExtract.eval.linear (LinearProgram Lower)

set_option linter.unusedSimpArgs false

noncomputable section

def conversionOne (root child : Expr) (value : Value) : LinearProgram :=
  let atCall : LinearStringExtract.eval.linear.Site := ⟨root.span, .Static (toStr "string")⟩
  program root.span (vector [value]) (vector []) (.Static (toStr "string")) (.Conversion .String)
    1#u32 2#u32
    (vector [.Copy 1#u32 (.Constant 0#u32), .Call 0#u32 1#u32 0#u32, .Finish 0#u32])
    (vector [site child, atCall, atCall])

theorem lower_conversion_one (borrowed : BorrowedNone) (cloned : ClonedNone)
    (lib : Library)
    (root child : Expr) (a : Number)
    (kind : root.kind = .Conversion .String (unaryArgs child)) (arg : child.kind = .Number a) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (conversionOne root child (.Number a)) := by
  have original : Expr.mk root.span root.kind root.height = root := by cases root; rfl
  simp only [LinearProgram.lower, original]
  simp only [Lower.operation, kind, LinearStringExtract.syntax.ast.Conversion.text,
    Std.bind_ok, Std.uncurry_apply_pair, lift,
    Lower.allocate, show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [kind, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  rw [Lower.call]
  simp only [show Slice.len (unaryArgs child).exprs = 1#usize by rfl, cast_one, lift,
    Std.bind_ok, Std.uncurry_apply_pair, Lower.allocate,
    show (unaryArgs child).named = none by rfl, borrowed.result, cloned.result, append_empty, core.slice.Slice.iter,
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
    kind, LinearStringExtract.syntax.ast.Conversion.text, lift, append_pair, append_triple, Lower.emit_at,
    Lower.finish_expr, append_single, append_pair, push_single, push_pair, push_triple, push_empty,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    LinearStringExtract.core.mem.take, LinearStringExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact lower_empty_bodies (conversionOne root child (.Number a)) 2#u32


end
end Feelite.CallLowering
