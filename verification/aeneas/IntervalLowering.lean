import LinearInterval

namespace Feelite.IntervalLowering

open Aeneas Aeneas.Std
open feelite.number (Number)
open feelite.diagnostic (Span)
open OutcomeCall.syntax.ast (Expr)
open LinearIntervalExtract.eval.linear (Instr IterationSite LinearProgram Lower Scope Site)

noncomputable section

def point (l r : Expr) : IterationSite :=
  ⟨.For, l.span, some (r.span, .Constant 1#u32), 1#u32, 1#u32, 2#u32⟩

def site (root : Expr) : Site := ⟨root.span, .Static (toStr "for")⟩

def program (root l r : Expr) (a b n : Number) : LinearProgram :=
  {
    code := alloc.vec.Vec.from [.Outlined (.BeginIteration 0#u32 (.Constant 0#u32) 0#u32),
      .Outlined (.IterationNext 0#u32 (.Constant 2#u32) 0#u32), .Finish 0#u32] (by simp; scalar_tac)
    sites := alloc.vec.Vec.from [site root, site root, site root] (by simp; scalar_tac)
    constants := alloc.vec.Vec.from [.Number a, .Number b, .Number n] (by simp; scalar_tac)
    names := alloc.vec.Vec.new _
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.new _
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.from [point l r] (by simp; scalar_tac)
    registers := 3#u32
    origin := site root
  }

private theorem zero_add_one : (0#u32 + 1#u32 : Result U32) = .ok 1#u32 := rfl
private theorem one_add_one : (1#u32 + 1#u32 : Result U32) = .ok 2#u32 := rfl

private theorem push_small {T : Type} (items : List T) (item : T)
    (room : items.length < 4) (bound : items.length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from items bound) item =
      .ok (alloc.vec.Vec.from (items ++ [item]) (by simp; scalar_tac)) := by
  unfold alloc.vec.Vec.push
  rw [dite_eq_left (by simp; scalar_tac)]
  simp [List.concat_eq_append]

private theorem two_add_one : (2#u32 + 1#u32 : Result U32) = .ok 3#u32 := rfl

private theorem push_empty {T : Type} (value : T) :
    alloc.vec.Vec.push (alloc.vec.Vec.new T) value =
      .ok (alloc.vec.Vec.from [value] (by simp; scalar_tac)) :=
  push_small [] value (by simp) _

private theorem push_single {T : Type} (first second : T) (bound : [first].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [first] bound) second =
      .ok (alloc.vec.Vec.from [first, second] (by simp; scalar_tac)) :=
  push_small [first] second (by simp) bound

private theorem push_pair {T : Type} (first second third : T) (bound : [first, second].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [first, second] bound) third =
      .ok (alloc.vec.Vec.from [first, second, third] (by simp; scalar_tac)) :=
  push_small [first, second] third (by simp) bound

private theorem append_small {T : Type} (items : List T) (item : T) (index : U32)
    (room : items.length < 4) (bound : items.length ≤ Usize.max) (size : items.length = index.val) :
    LinearIntervalExtract.eval.linear.append (alloc.vec.Vec.from items bound) item =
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
  unfold LinearIntervalExtract.eval.linear.append
  dsimp only
  rw [converted]
  simp [core.result.Result.expect, push_small items item room bound]

private theorem append_empty {T : Type} (value : T) :
    LinearIntervalExtract.eval.linear.append (alloc.vec.Vec.new T) value =
      .ok (0#u32, alloc.vec.Vec.from [value] (by simp; scalar_tac)) :=
  append_small [] value 0#u32 (by simp) _ (by scalar_tac)

private theorem append_single {T : Type} (first second : T) (bound : [first].length ≤ Usize.max) :
    LinearIntervalExtract.eval.linear.append (alloc.vec.Vec.from [first] bound) second =
      .ok (1#u32, alloc.vec.Vec.from [first, second] (by simp; scalar_tac)) :=
  append_small [first] second 1#u32 (by simp) bound (by scalar_tac)

private theorem lower_empty_bodies (program : LinearProgram) (registers : U32) :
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

private theorem append_pair {T : Type} (first second third : T)
    (bound : [first, second].length ≤ Usize.max) :
    LinearIntervalExtract.eval.linear.append (alloc.vec.Vec.from [first, second] bound) third =
      .ok (2#u32, alloc.vec.Vec.from [first, second, third] (by simp; scalar_tac)) :=
  append_small [first, second] third 2#u32 (by simp) bound (by scalar_tac)

private theorem update_only {T : Type} (x : T) (bound : [x].length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.from [x] bound) (UScalar.cast .Usize 0#u32) =
        .ok (x, fun z => alloc.vec.Vec.from [z] bound) := by
  have zero : UScalar.cast .Usize 0#u32 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  have found : Slice.index_usize (alloc.vec.Vec.from [x] bound).slice 0#usize = .ok x := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq]
    rfl
  simp only [zero, alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq,
    Slice.set, show (0#usize).val = 0 by scalar_tac, Slice.setAtNat]
  rfl

private theorem len_single {T : Type} (item : T) (bound : [item].length ≤ Usize.max) :
    (alloc.vec.Vec.from [item] bound).len = 1#usize := by
  apply UScalar.eq_of_val_eq
  simp

private theorem len_pair {T : Type} (first second : T) (bound : [first, second].length ≤ Usize.max) :
    (alloc.vec.Vec.from [first, second] bound).len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp

private theorem pc_one (l : Lower) (count : l.program.code.len = 1#usize) :
    l.pc = .ok 1#u32 := by
  have bound : 1 ≤ U32.max := by scalar_tac
  have cast : UScalar.cast .U32 1#usize = 1#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    all_goals scalar_tac
  simp [Lower.pc, count, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    core.num.tryFromUScalar, core.result.Result.expect, bound, cast]

private theorem pc_two (l : Lower) (count : l.program.code.len = 2#usize) :
    l.pc = .ok 2#u32 := by
  have bound : 2 ≤ U32.max := by scalar_tac
  have cast : UScalar.cast .U32 2#usize = 2#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    all_goals scalar_tac
  simp [Lower.pc, count, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    core.num.tryFromUScalar, core.result.Result.expect, bound, cast]

def namedProgram (root l r : Expr) (slot : Usize) (nameArc : OperandCall.alloc.rcs.arc.Arc Str)
    (b n : Number) : LinearProgram :=
  let site := site root
  {
    code := alloc.vec.Vec.from [.Input 1#u32 (UScalar.cast .U32 slot) 0#u32,
      .Outlined (.BeginIteration 0#u32 (.Temp 1#u32) 0#u32),
      .Outlined (.IterationNext 0#u32 (.Constant 1#u32) 0#u32), .Finish 0#u32] (by simp; scalar_tac)
    sites := alloc.vec.Vec.from [⟨l.span, .Static (toStr "evaluate")⟩, site, site, site] (by simp; scalar_tac)
    constants := alloc.vec.Vec.from [.Number b, .Number n] (by simp; scalar_tac)
    names := alloc.vec.Vec.from [nameArc] (by simp; scalar_tac)
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.new _
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.from [⟨.For, l.span, some (r.span, .Constant 0#u32),
      2#u32, 2#u32, 3#u32⟩] (by simp; scalar_tac)
    registers := 4#u32
    origin := site
  }

private theorem three_add_one : (3#u32 + 1#u32 : Result U32) = .ok 4#u32 := rfl

private theorem push_three {T : Type} (a b c d : T) (bound : [a, b, c].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b, c] bound) d =
      .ok (alloc.vec.Vec.from [a, b, c, d] (by simp; scalar_tac)) :=
  push_small [a, b, c] d (by simp) bound

private theorem append_three {T : Type} (a b c d : T) (bound : [a, b, c].length ≤ Usize.max) :
    LinearIntervalExtract.eval.linear.append (alloc.vec.Vec.from [a, b, c] bound) d =
      .ok (3#u32, alloc.vec.Vec.from [a, b, c, d] (by simp; scalar_tac)) :=
  append_small [a, b, c] d 3#u32 (by simp) bound (by scalar_tac)

private theorem len_three {T : Type} (a b c : T) (bound : [a, b, c].length ≤ Usize.max) :
    (alloc.vec.Vec.from [a, b, c] bound).len = 3#usize := by
  apply UScalar.eq_of_val_eq
  simp

private theorem pc_three (l : Lower) (count : l.program.code.len = 3#usize) :
    l.pc = .ok 3#u32 := by
  have bound : 3 ≤ U32.max := by scalar_tac
  have cast : UScalar.cast .U32 3#usize = 3#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    all_goals scalar_tac
  simp [Lower.pc, count, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    core.num.tryFromUScalar, core.result.Result.expect, bound, cast]

private theorem operand_number_effect (l : Lower) (e : Expr) (n : Number)
    (kind : e.kind = .Number n) :
    l.operand e = (do
      let next ← l.next + 1#u32
      let high := core.cmp.impls.OrdU32.max l.registers (core.cmp.impls.OrdU32.max l.next next)
      let copied ← LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n
      let (id, values) ← LinearIntervalExtract.eval.linear.append l.program.constants (.Number copied)
      .ok (.Constant id, {l with program := {l.program with constants := values}, registers := high})) := by
  rw [Lower.operand, Lower.lower_expr, kind]
  simp only [core.option.Option.unwrap_or, lift, Std.bind_ok, Lower.place_constant,
    Lower.constant, Lower.place_leaf]
  simp only [Std.bind_assoc]
  congr 1
  funext next
  congr 1
  funext copied
  congr 1
  funext result
  rcases result with ⟨id, constants⟩
  simp

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
theorem literal_range_effect (root l r body : Expr) (a b n : Number)
    (form : root.kind = .Iteration .For (.mk l (some r)) body)
    (lhs : l.kind = .Number a) (rhs : r.kind = .Number b) (term : body.kind = .Number n)
    (pop : let scope : Scope := ⟨1#u32, .Local⟩
      LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global
        (alloc.vec.Vec.from [scope] (by simp; scalar_tac)) =
      .ok (some scope, alloc.vec.Vec.new Scope)) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = (do
      let a' ← LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone a
      let b' ← LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone b
      let n' ← LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n
      .ok (program root l r a' b' n')) := by
  have spelling : LinearIntervalExtract.eval.iteration_operation .For = .ok (toStr "for") := rfl
  simp only [LinearProgram.lower, Lower.operation, Expr.kind._simpLemma_, Expr.span._simpLemma_,
    form, spelling, Std.bind_ok,
    Lower.allocate, lift, core.cmp.impls.OrdU32.max, zero_add_one, Std.uncurry_apply_pair,
    core.option.Option.unwrap_or, ↓reduceIte, Lower.lower_into]
  rw [Lower.lower_expr]
  have left (state : Lower) := operand_number_effect state l a lhs
  have right (state : Lower) := operand_number_effect state r b rhs
  have literal (state : Lower) := operand_number_effect state body n term
  simp only [left, right, literal, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    OutcomeCall.syntax.ast.IterationBinding.source._simpLemma_, OutcomeCall.syntax.ast.IterationBinding.end._simpLemma_,
    LinearIntervalExtract.syntax.ast.IterationBinding.source._simpLemma_,
    LinearIntervalExtract.syntax.ast.IterationBinding.end._simpLemma_,
    zero_add_one, one_add_one, two_add_one, core.cmp.impls.OrdU32.max, ite_self,
    show ¬ (1#u32 < 0#u32) by decide, show 1#u32 < 2#u32 by decide,
    show ¬ (2#u32 < 1#u32) by decide, ↓reduceIte]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  congr 1
  funext a'
  simp (disch := first | rfl | scalar_tac) only [append_empty, append_single, append_pair, Std.bind_ok,
    Prod.casesOn, Std.uncurry_apply_pair, Lower.allocate, Std.bind_assoc, zero_add_one, one_add_one, two_add_one,
    core.cmp.impls.OrdU32.max, ite_self,
    show ¬ (1#u32 < 0#u32) by decide, show 1#u32 < 2#u32 by decide,
    show ¬ (2#u32 < 1#u32) by decide, ↓reduceIte]
  congr 1
  funext b'
  simp only [lift, Std.bind_ok, Std.bind_assoc, Prod.casesOn, Std.uncurry_apply_pair,
    Lower.emit, Lower.operation, Expr.kind._simpLemma_, Expr.span._simpLemma_, form, spelling, Lower.emit_at, zero_add_one,
    one_add_one, two_add_one, append_empty, push_empty]
  simp (disch := simp only [len_single]) only [pc_one, Std.bind_ok, Prod.casesOn, update_only]
  simp only [Lower.lower_in_scope, Prod.casesOn, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair,
    push_empty, one_add_one, two_add_one, lift]
  simp only [literal, Prod.casesOn, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair,
    core.cmp.impls.OrdU32.max, ite_self, show 2#u32 < 3#u32 by decide,
    show ¬ (2#u32 < 1#u32) by decide, show ¬ (3#u32 < 2#u32) by decide,
    show (3#u32 + 1#u32 : Result U32) = .ok 4#u32 by rfl,
    one_add_one, two_add_one, lift]
  congr 1
  funext n'
  simp only [append_pair, lift, Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair,
    Prod.casesOn, pop, ite_false, show ¬ (3#u32 < 2#u32) by decide, ↓reduceIte,
    push_single, append_single]
  simp (disch := simp only [len_pair]) only [pc_two, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn, update_only]
  simp only [Lower.finish_expr, Lower.allocate, Lower.emit, Lower.operation,
    Expr.kind._simpLemma_, Expr.span._simpLemma_, form, spelling, Lower.emit_at,
    lift, zero_add_one, one_add_one, Std.bind_ok, Std.uncurry_apply_pair, core.cmp.impls.OrdU32.max,
    show ¬ (3#u32 < 1#u32) by decide, ite_self, ↓reduceIte,
    push_pair, append_pair, LinearIntervalExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    LinearIntervalExtract.core.mem.take, Prod.casesOn]
  exact lower_empty_bodies (program root l r a' b' n') 3#u32

set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
theorem named_source_effect (root l r body : Expr) (slot : Usize) (nameArc : OperandCall.alloc.rcs.arc.Arc Str)
    (b n : Number)
    (form : root.kind = .Iteration .For (.mk l (some r)) body)
    (lhs : l.kind = .Host slot nameArc) (rhs : r.kind = .Number b) (term : body.kind = .Number n)
    (nameCopied : LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      LinearIntervalExtract.alloc.alloc.Global.Insts.CoreAllocAllocatorClone nameArc = .ok nameArc)
    (pop : let scope : Scope := ⟨2#u32, .Local⟩
      LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global
        (alloc.vec.Vec.from [scope] (by simp; scalar_tac)) =
      .ok (some scope, alloc.vec.Vec.new Scope)) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = (do
      let b' ← LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone b
      let n' ← LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n
      .ok (namedProgram root l r slot nameArc b' n')) := by
  have spelling : LinearIntervalExtract.eval.iteration_operation .For = .ok (toStr "for") := rfl
  simp only [LinearProgram.lower, Lower.operation, Expr.kind._simpLemma_, Expr.span._simpLemma_,
    form, spelling, Std.bind_ok,
    Lower.allocate, lift, core.cmp.impls.OrdU32.max, zero_add_one, Std.uncurry_apply_pair,
    core.option.Option.unwrap_or, ↓reduceIte, Lower.lower_into]
  rw [Lower.lower_expr]
  have right (state : Lower) := operand_number_effect state r b rhs
  have literal (state : Lower) := operand_number_effect state body n term
  simp only [right, literal, bind_tc_eq, core.option.Option.unwrap_or, lift, Std.bind_ok,
    Std.uncurry_apply_pair, OutcomeCall.syntax.ast.IterationBinding.source._simpLemma_,
    OutcomeCall.syntax.ast.IterationBinding.end._simpLemma_,
    LinearIntervalExtract.syntax.ast.IterationBinding.source._simpLemma_,
    LinearIntervalExtract.syntax.ast.IterationBinding.end._simpLemma_]
  simp only [Lower.operand, Lower.lower_expr, lhs, nameCopied, lift, one_add_one,
    append_empty, Lower.emit, Lower.operation, Expr.kind._simpLemma_, Expr.span._simpLemma_, Lower.emit_at, Lower.finish_expr,
    core.option.Option.unwrap_or, Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn,
    core.cmp.impls.OrdU32.max, ite_self, show 1#u32 < 2#u32 by decide,
    show ¬ (1#u32 < 0#u32) by decide, show ¬ (2#u32 < 1#u32) by decide, push_empty, ↓reduceIte]
  simp only [zero_add_one, one_add_one, two_add_one, ite_self, show 1#u32 < 2#u32 by decide,
    show ¬ (2#u32 < 1#u32) by decide, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn, ↓reduceIte]
  congr 1
  funext b'
  simp only [append_empty, append_single, append_pair, push_single, push_pair, Std.bind_ok,
    Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn, Lower.allocate, zero_add_one, one_add_one,
    two_add_one, ite_self, show 2#u32 < 3#u32 by decide, show ¬ (3#u32 < 2#u32) by decide, lift,
    ↓reduceIte]
  simp only [Expr.kind._simpLemma_, Expr.span._simpLemma_, form, spelling, lift,
    Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn,
    push_single, append_single, one_add_one, two_add_one, three_add_one, ite_self, ↓reduceIte,
    show 2#u32 < 3#u32 by decide, show ¬ (3#u32 < 2#u32) by decide]
  simp (disch := simp only [len_pair]) only [pc_two, Std.bind_ok, Prod.casesOn, update_only]
  simp only [Lower.lower_in_scope, Prod.casesOn, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair,
    push_empty, one_add_one, two_add_one, lift]
  simp only [literal, Prod.casesOn, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair,
    core.cmp.impls.OrdU32.max, ite_self, show 2#u32 < 3#u32 by decide,
    show ¬ (3#u32 < 2#u32) by decide, show 3#u32 < 4#u32 by decide,
    show ¬ (4#u32 < 3#u32) by decide, one_add_one, two_add_one, three_add_one, lift, ↓reduceIte]
  congr 1
  funext n'
  simp only [append_single, lift, Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair,
    Prod.casesOn, pop, ite_false, show ¬ (4#u32 < 3#u32) by decide, ↓reduceIte,
    push_pair, append_pair]
  simp (disch := simp only [len_three]) only [pc_three, Std.bind_ok, Std.uncurry_apply_pair,
    Prod.casesOn, update_only]
  simp only [Lower.finish_expr, Lower.allocate, Lower.emit, Lower.operation,
    Expr.kind._simpLemma_, Expr.span._simpLemma_, form, spelling, Lower.emit_at,
    lift, zero_add_one, one_add_one, Std.bind_ok, Std.uncurry_apply_pair, core.cmp.impls.OrdU32.max,
    show ¬ (4#u32 < 1#u32) by decide, ite_self, ↓reduceIte, push_three, append_three,
    LinearIntervalExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    LinearIntervalExtract.core.mem.take, Prod.casesOn]
  exact lower_empty_bodies (namedProgram root l r slot nameArc b' n') 4#u32

theorem literal_range (root l r body : Expr) (a b n : Number)
    (form : root.kind = .Iteration .For (.mk l (some r)) body)
    (lhs : l.kind = .Number a) (rhs : r.kind = .Number b) (term : body.kind = .Number n)
    (cloned : ∀ x, LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone x = .ok x)
    (pop : let scope : Scope := ⟨1#u32, .Local⟩
      LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global
        (alloc.vec.Vec.from [scope] (by simp; scalar_tac)) =
      .ok (some scope, alloc.vec.Vec.new Scope)) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (program root l r a b n) := by
  rw [literal_range_effect root l r body a b n form lhs rhs term pop]
  simp only [cloned a, cloned b, cloned n, Std.bind_ok]


end
end Feelite.IntervalLowering
