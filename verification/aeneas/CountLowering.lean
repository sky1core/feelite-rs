import CallRegisters
import OrderingHost

namespace Feelite.CountLowering

open Aeneas Aeneas.Std
open CallLowering
open OperandCall.alloc.rcs.arc (Arc)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin)
open OrderingEvaluation (SharedCopy)
open LinearCountExtract.eval.linear (LinearProgram Lower)

set_option linter.unusedSimpArgs false

noncomputable section

def hostCall (root child : Expr) (fn : Builtin) (operation : Str) (slot : Usize)
    (hostKey : Arc Str) : LinearProgram :=
  let callSite : LinearCountExtract.eval.linear.Site := ⟨root.span, .Static operation⟩
  program root.span (vector []) (vector [hostKey])
    (.Static operation) (.Builtin fn) 1#u32 2#u32
    (vector [.Input 1#u32 (UScalar.cast .U32 slot) 0#u32, .Call 0#u32 1#u32 0#u32,
      .Finish 0#u32])
    (vector [site child, callSite, callSite])

theorem origin_text (root child : Expr) (fn : Builtin) (operation : Str) (slot : Usize)
    (hostKey : Arc Str) :
    let p := hostCall root child fn operation slot hostKey
    p.origin.operation.text p = .ok operation := rfl

theorem lower_host_call (borrowed : BorrowedNone) (cloned : ClonedNone)
    (shared : SharedCopy)
    (root child : Expr) (fn : Builtin) (operation : Str) (slot : Usize) (hostKey : Arc Str)
    (kind : root.kind = .Builtin fn (unaryArgs child))
    (spelling : LinearCountExtract.syntax.names.Builtin.text fn = .ok operation)
    (host : child.kind = .Host slot hostKey) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (hostCall root child fn operation slot hostKey) := by
  have hostCopy := shared hostKey
  have original : Expr.mk root.span root.kind root.height = root := by cases root; rfl
  simp only [LinearProgram.lower, original]
  simp only [Lower.operation, kind, spelling,
    append_empty, Std.bind_ok, Std.uncurry_apply_pair, lift,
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
  simp only [host, hostCopy, lift, core.option.Option.unwrap_or, Std.bind_ok, Std.uncurry_apply_pair,
    show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl,
    Lower.emit, Lower.operation, Lower.emit_at, Lower.finish_expr, append_empty, push_empty]
  rw [Lower.call_loop]
  simp only [pull_done child, Std.bind_ok, Std.uncurry_apply_pair, Lower.emit, Lower.operation,
    kind, spelling, lift, Lower.emit_at,
    Lower.finish_expr, append_single, append_pair, push_single, push_pair, push_empty,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    LinearCountExtract.core.mem.take, LinearCountExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact lower_empty_bodies (hostCall root child fn operation slot hostKey) 2#u32

end
end Feelite.CountLowering
