import CallLiteralLowering

open Aeneas Aeneas.Std

namespace Feelite.CallLowering

open feelite.number (Number)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin)
open LinearScalarExtract.«syntax».names (Builtin.text)
open LinearScalarExtract.eval.linear (LinearProgram Lower Site)

set_option linter.unusedSimpArgs false

noncomputable section

/-- Each builtin in this call-lowering model has its exact FEEL function name.
The separately lowered functions `number`, `string` and `not` are not members of this enum;
`div` and `divround` are explicit builtins. -/
def builtinName : Builtin → Str
  | .BooleanList .All => toStr "all"
  | .BooleanList .Any => toStr "any"
  | .Regular (.Scalar .Decimal) => toStr "decimal"
  | .Regular (.Scalar .Floor) => toStr "floor"
  | .Regular (.Scalar .Ceiling) => toStr "ceiling"
  | .Regular (.Scalar .RoundUp) => toStr "round up"
  | .Regular (.Scalar .RoundDown) => toStr "round down"
  | .Regular (.Scalar .RoundHalfUp) => toStr "round half up"
  | .Regular (.Scalar .RoundHalfDown) => toStr "round half down"
  | .Regular (.Scalar .Abs) => toStr "abs"
  | .Regular (.Scalar .Odd) => toStr "odd"
  | .Regular (.Scalar .Even) => toStr "even"
  | .Regular (.Scalar .Modulo) => toStr "modulo"
  | .Regular (.Scalar .Div) => toStr "div"
  | .Regular (.Scalar .Divround) => toStr "divround"
  | .Regular (.Transcendental .Sqrt) => toStr "sqrt"
  | .Regular (.Transcendental .Log) => toStr "log"
  | .Regular (.Transcendental .Exp) => toStr "exp"
  | .Regular (.Aggregate (.Extremum .Minimum)) => toStr "min"
  | .Regular (.Aggregate (.Extremum .Maximum)) => toStr "max"
  | .Regular (.Aggregate (.Numeric .Sum)) => toStr "sum"
  | .Regular (.Aggregate (.Numeric .Mean)) => toStr "mean"
  | .Regular (.Aggregate (.Numeric .Product)) => toStr "product"
  | .Regular (.Aggregate (.Numeric .Median)) => toStr "median"
  | .Regular (.Aggregate (.Numeric .Stddev)) => toStr "stddev"
  | .Regular (.Aggregate (.Numeric .Mode)) => toStr "mode"
  | .Regular (.Collection (.List .Count)) => toStr "count"
  | .Regular (.Collection (.List .Sublist)) => toStr "sublist"
  | .Regular (.Collection (.List .Append)) => toStr "append"
  | .Regular (.Collection (.List .InsertBefore)) => toStr "insert before"
  | .Regular (.Collection (.List .Remove)) => toStr "remove"
  | .Regular (.Collection (.List .Replace)) => toStr "list replace"
  | .Regular (.Collection (.List .Reverse)) => toStr "reverse"
  | .Regular (.Collection (.List .Flatten)) => toStr "flatten"
  | .Regular (.Collection (.BulkList .Concatenate)) => toStr "concatenate"
  | .Regular (.Collection (.BulkList .Distinct)) => toStr "distinct values"
  | .Regular (.Collection (.BulkList .Union)) => toStr "union"
  | .Regular (.Collection (.String .Substring)) => toStr "substring"
  | .Regular (.Collection (.String .Length)) => toStr "string length"
  | .Regular (.Collection (.String .UpperCase)) => toStr "upper case"
  | .Regular (.Collection (.String .LowerCase)) => toStr "lower case"
  | .Regular (.Collection (.String .Join)) => toStr "string join"
  | .Regular (.Collection (.String .Before)) => toStr "substring before"
  | .Regular (.Collection (.String .After)) => toStr "substring after"
  | .Regular (.Collection (.String .Contains)) => toStr "contains"
  | .Regular (.Collection (.String .StartsWith)) => toStr "starts with"
  | .Regular (.Collection (.String .EndsWith)) => toStr "ends with"
  | .Regular (.Collection (.Context .GetValue)) => toStr "get value"
  | .Regular (.Collection (.Context .GetEntries)) => toStr "get entries"
  | .Regular (.Collection (.Context .FromEntries)) => toStr "context"
  | .Regular (.Collection (.Context .Put)) => toStr "context put"
  | .Regular (.Collection (.Context .Merge)) => toStr "context merge"
  | .Regular (.Collection (.Regex .Matches)) => toStr "matches"
  | .Regular (.Collection (.Regex .Replace)) => toStr "replace"
  | .Regular (.Collection (.Regex .Split)) => toStr "split"
  | .Regular (.Collection (.Relation .Before)) => toStr "before"
  | .Regular (.Collection (.Relation .After)) => toStr "after"
  | .Regular (.Collection (.Relation .Coincides)) => toStr "coincides"
  | .Regular (.Collection (.CollectionRelation .Contains)) => toStr "list contains"
  | .Regular (.Collection (.CollectionRelation .IndexOf)) => toStr "index of"
  | .Regular (.Collection (.CollectionRelation .Is)) => toStr "is"

theorem builtin_text (fn : Builtin) : Builtin.text fn = .ok (builtinName fn) := by
  cases fn
  all_goals
    repeat first | rfl | (rename_i kind; cases kind)

def builtinSite (root : Expr) (fn : Builtin) : Site :=
  ⟨root.span, .Static (builtinName fn)⟩

def builtinOne (root child : Expr) (fn : Builtin) (value : Value) : LinearProgram :=
  program root.span (vector [value]) (vector []) (.Static (builtinName fn)) (.Builtin fn) 1#u32 2#u32
    (vector [.Copy 1#u32 (.Constant 0#u32), .Call 0#u32 1#u32 0#u32, .Finish 0#u32])
    (vector [site child, builtinSite root fn, builtinSite root fn])

def builtinTwo (root left right : Expr) (fn : Builtin) (a b : Value) : LinearProgram :=
  program root.span (vector [a,b]) (vector []) (.Static (builtinName fn)) (.Builtin fn) 2#u32 3#u32
    (vector [.Copy 1#u32 (.Constant 0#u32), .Copy 2#u32 (.Constant 1#u32),
      .Call 0#u32 1#u32 0#u32, .Finish 0#u32])
    (vector [site left, site right, builtinSite root fn, builtinSite root fn])

theorem lower_builtin_one (borrowed : BorrowedNone) (cloned : ClonedNone)
    (lib : Library)
    (root child : Expr) (fn : Builtin) (a : Number)
    (kind : root.kind = .Builtin fn (unaryArgs child)) (arg : child.kind = .Number a) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (builtinOne root child fn (.Number a)) := by
  have original : Expr.mk root.span root.kind root.height = root := by cases root; rfl
  simp only [LinearProgram.lower, original]
  simp only [Lower.operation, kind, builtin_text,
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
    kind, builtin_text, lift, append_pair, append_triple, Lower.emit_at,
    Lower.finish_expr, append_single, append_pair, push_single, push_pair, push_triple, push_empty,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    LinearScalarExtract.core.mem.take, LinearScalarExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact lower_empty_bodies (builtinOne root child fn (.Number a)) 2#u32

theorem lower_builtin_two (borrowed : BorrowedNone) (cloned : ClonedNone)
    (lib : Library)
    (root left right : Expr) (fn : Builtin) (a b : Number)
    (kind : root.kind = .Builtin fn (binaryArgs left right)) (lhs : left.kind = .Number a)
    (rhs : right.kind = .Number b) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (builtinTwo root left right fn (.Number a) (.Number b)) := by
  have original : Expr.mk root.span root.kind root.height = root := by cases root; rfl
  simp only [LinearProgram.lower, original]
  simp only [Lower.operation, kind, builtin_text,
    append_empty, Std.bind_ok, Std.uncurry_apply_pair, lift,
    Lower.allocate, show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [kind, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  rw [Lower.call]
  simp only [show Slice.len (binaryArgs left right).exprs = 2#usize by rfl, cast_two, lift,
    Std.bind_ok, Std.uncurry_apply_pair, Lower.allocate,
    show (binaryArgs left right).named = none by rfl, borrowed.result, cloned.result, append_empty, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.collect.IntoIterator.Blanket, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  simp only [show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    show (1#u32 + 2#u32 : Result U32) = .ok 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 3#u32 = 3#u32 by rfl,
    Std.bind_ok, Std.uncurry_apply_pair, append_empty]
  rw [Lower.call_loop]
  simp only [pull_left left right,
    argument_register 1#u32 2#u32 1#u32 0#usize
      (by scalar_tac) (by scalar_tac) (by scalar_tac), lift, Std.bind_ok, Std.uncurry_apply_pair]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [lhs, copy lib, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    Lower.place_constant, Lower.constant, append_empty, Lower.place_leaf, Lower.emit,
    Lower.operation, Lower.emit_at, push_small]
  simp only [show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 2#u32 = 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 3#u32 = 3#u32 by rfl,
    Std.bind_ok, Std.uncurry_apply_pair, Lower.place_constant, Lower.constant, append_empty,
    Lower.place_leaf, Lower.emit, Lower.operation, lhs, Lower.emit_at, push_small, lift,
    push_empty, kind]
  rw [Lower.call_loop]
  simp only [pull_right left right,
    argument_register 1#u32 2#u32 2#u32 1#usize
      (by scalar_tac) (by scalar_tac) (by scalar_tac), lift, Std.bind_ok, Std.uncurry_apply_pair]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [rhs, copy lib, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 3#u32 = 3#u32 by rfl,
    Lower.place_constant, Lower.constant, append_single, Lower.place_leaf, Lower.emit,
    Lower.operation, Lower.emit_at, push_single, kind]
  rw [Lower.call_loop]
  simp only [pull_two_done left right, Std.bind_ok, Std.uncurry_apply_pair, Lower.emit, Lower.operation,
    kind, builtin_text, lift, append_pair, append_triple, Lower.emit_at,
    Lower.finish_expr, append_single, append_pair, push_single, push_pair, push_triple, push_empty,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    LinearScalarExtract.core.mem.take, LinearScalarExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact lower_empty_bodies (builtinTwo root left right fn (.Number a) (.Number b)) 3#u32

end
end Feelite.CallLowering
