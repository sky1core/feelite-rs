import OrderingHost

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Number Span)
open OperandCall.value (Value)
open OperandCall.syntax.ast (Op)
open OutcomeCall.syntax.ast (Expr ExprKind)
open LinearOrderingExtract.eval.linear (Instr Operand Site LinearProgram Lower)

noncomputable section

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

inductive OperandShape where
  | number (n : Number)
  | null
  | boolean (b : Bool)
  | input (slot : Usize) (key : Key)

def OperandShape.kind : OperandShape → ExprKind
  | .number n => .Number n
  | .null => .Null
  | .boolean b => .Boolean b
  | .input slot key => .Host slot key

def OperandShape.code (dest spellingText : U32) : OperandShape → List Instr
  | .input slot _ => [.Input dest (UScalar.cast .U32 slot) spellingText]
  | _ => []

def OperandShape.sites (span : Span) : OperandShape → List Site
  | .input .. => [⟨span, .Static (toStr "evaluate")⟩]
  | _ => []

def OperandShape.names : OperandShape → List Key
  | .input _ key => [key]
  | _ => []

def OperandShape.constants : OperandShape → List Value
  | .number n => [.Number n]
  | .null => [.Null]
  | .boolean b => [.Boolean b]
  | .input .. => []

def OperandShape.copiesName : OperandShape → Prop
  | .input _ key =>
      StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
        StackExtract.Global.Insts.CoreAllocAllocatorClone key = .ok key
  | _ => True

def OperandShape.operand (dest constant : U32) : OperandShape → Operand
  | .input .. => .Temp dest
  | _ => .Constant constant

def OperandShape.rightRegister : OperandShape → U32
  | .input .. => 2#u32
  | _ => 1#u32

def orderedProgram (root lhs rhs : Span) (op : Op) (spellingText : Str) (left right : OperandShape) :
    LinearProgram :=
  let r := left.rightRegister
  let leftOperand := left.operand 1#u32 0#u32
  let rightOperand := right.operand r (if left.constants.isEmpty then 0#u32 else 1#u32)
  let site : Site := ⟨root, .Static spellingText⟩
  {
    code := alloc.vec.Vec.from (left.code 1#u32 0#u32 ++
      right.code r (if left.names.isEmpty then 0#u32 else 1#u32) ++
      [.Binary op 0#u32 leftOperand rightOperand, .Finish 0#u32])
      (by cases left <;> cases right <;> simp [OperandShape.code] <;> scalar_tac)
    sites := alloc.vec.Vec.from (left.sites lhs ++ right.sites rhs ++ [site, site])
      (by cases left <;> cases right <;> simp [OperandShape.sites] <;> scalar_tac)
    constants := alloc.vec.Vec.from (left.constants ++ right.constants)
      (by cases left <;> cases right <;> simp [OperandShape.constants] <;> scalar_tac)
    names := alloc.vec.Vec.from (left.names ++ right.names)
      (by cases left <;> cases right <;> simp [OperandShape.names] <;> scalar_tac)
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.new _
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    registers := if left.names.isEmpty then 2#u32 else 3#u32
    origin := site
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

private theorem push_0 {T : Type} (x : T)  :
    alloc.vec.Vec.push (alloc.vec.Vec.new T) x =
      .ok (alloc.vec.Vec.from [x] (by simp; scalar_tac)) :=
  push_small [] x (by simp) _

private theorem push_1 {T : Type} (a x : T) (bound : [a].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a] bound) x =
      .ok (alloc.vec.Vec.from [a, x] (by simp; scalar_tac)) :=
  push_small [a] x (by simp) bound

private theorem push_2 {T : Type} (a b x : T) (bound : [a, b].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b] bound) x =
      .ok (alloc.vec.Vec.from [a, b, x] (by simp; scalar_tac)) :=
  push_small [a, b] x (by simp) bound

private theorem push_3 {T : Type} (a b c x : T) (bound : [a, b, c].length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b, c] bound) x =
      .ok (alloc.vec.Vec.from [a, b, c, x] (by simp; scalar_tac)) :=
  push_small [a, b, c] x (by simp) bound

private theorem append_small {T : Type} (items : List T) (item : T) (index : U32)
    (room : items.length < 4) (bound : items.length ≤ Usize.max) (size : items.length = index.val) :
    LinearOrderingExtract.eval.linear.append (alloc.vec.Vec.from items bound) item =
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
  unfold LinearOrderingExtract.eval.linear.append
  dsimp only
  rw [converted]
  simp [core.result.Result.expect, push_small items item room bound]

private theorem append_empty {T : Type} (value : T) :
    LinearOrderingExtract.eval.linear.append (alloc.vec.Vec.new T) value =
      .ok (0#u32, alloc.vec.Vec.from [value] (by simp; scalar_tac)) :=
  append_small [] value 0#u32 (by simp) _ (by scalar_tac)

private theorem append_single {T : Type} (first second : T) (bound : [first].length ≤ Usize.max) :
    LinearOrderingExtract.eval.linear.append (alloc.vec.Vec.from [first] bound) second =
      .ok (1#u32, alloc.vec.Vec.from [first, second] (by simp; scalar_tac)) :=
  append_small [first] second 1#u32 (by simp) bound (by scalar_tac)

private theorem append_pair {T : Type} (a b c : T) (bound : [a, b].length ≤ Usize.max) :
    LinearOrderingExtract.eval.linear.append (alloc.vec.Vec.from [a, b] bound) c =
      .ok (2#u32, alloc.vec.Vec.from [a, b, c] (by simp; scalar_tac)) :=
  append_small [a, b] c 2#u32 (by simp) bound (by scalar_tac)

private theorem append_three {T : Type} (a b c d : T) (bound : [a, b, c].length ≤ Usize.max) :
    LinearOrderingExtract.eval.linear.append (alloc.vec.Vec.from [a, b, c] bound) d =
      .ok (3#u32, alloc.vec.Vec.from [a, b, c, d] (by simp; scalar_tac)) :=
  append_small [a, b, c] d 3#u32 (by simp) bound (by scalar_tac)

private def emptyBodies : alloc.vec.into_iter.IntoIter (Expr × U32 × U32) :=
  alloc.vec.Vec.new _

private theorem start_empty_bodies :
    alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32)) =
      .ok emptyBodies := rfl

private theorem next_empty_body :
    alloc.vec.into_iter.IteratorIntoIter.next emptyBodies =
      .ok (none, emptyBodies) := rfl

private theorem finish_lowering (p : LinearProgram) :
    Std.bind (alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32)))
      (fun iter => Std.bind (alloc.vec.into_iter.IteratorIntoIter.next iter) (fun result =>
        match result.1 with
        | none => .ok p
        | some _ => .fail .panic)) = .ok p := by
  rw [start_empty_bodies, Std.bind_ok, next_empty_body, Std.bind_ok]

private theorem two_add_one : (2#u32 + 1#u32 : Result U32) = .ok 3#u32 := rfl

def OperandShape.copiesNumber : OperandShape → Prop
  | .number n => LinearOrderingExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n
  | _ => True

theorem literal_copy (n : Number) (returns : ValueCopyReturns (.Number n))
    (content : ValueCopyContent (.Number n)) : (OperandShape.number n).copiesNumber := by
  have copied := numeric_copy_returned n returns content
  rw [numeric_copy_call] at copied
  obtain ⟨m, run, same⟩ := NumberStorageProof.bind_returned copied
  have hn : m = n := Value.Number.inj (Result.ok_injective same)
  have sameClone :
      LinearOrderingExtract.number.Number.Insts.CoreCloneClone.clone n =
        LinearExactExtract.number.Number.Insts.CoreCloneClone.clone n := by
    cases n <;> rfl
  rw [OperandShape.copiesNumber, sameClone, run, hn]

def OperandShape.lowered : OperandShape → Result OperandShape
  | .number n =>
    Std.bind (LinearOrderingExtract.number.Number.Insts.CoreCloneClone.clone n)
      (fun value => .ok (.number value))
  | shape => .ok shape

theorem lowering_reads_names
    (e l r : Expr) (op : Op) (spellingText : Str) (left right : OperandShape)
    (root : e.kind = .Binary op l r) (lhs : l.kind = left.kind) (rhs : r.kind = right.kind)
    (spelling : op.text = .ok spellingText)
    (leftName : left.copiesName) (rightName : right.copiesName) :
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ =
      Std.bind left.lowered (fun a => Std.bind right.lowered
        (fun b => .ok (orderedProgram e.span l.span r.span op spellingText a b))) := by
  cases left <;> cases right <;>
    simp only [OperandShape.kind] at lhs rhs <;>
    simp only [OperandShape.copiesName] at leftName rightName <;>
    simp only [LinearProgram.lower, Lower.operation, Expr.kind._simpLemma_, Expr.span._simpLemma_,
      root, spelling, Std.bind_ok,
      Lower.allocate, Lower.lower_into, Lower.lower_expr, Lower.operand, lhs, rhs,
      Lower.place_constant, Lower.constant, Lower.place_leaf, Lower.finish_expr, Lower.emit, Lower.emit_at,
      LinearOrderingExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default, LinearOrderingExtract.core.mem.take,
      leftName, rightName, OperandShape.lowered, Std.bind_assoc] <;>
    simp only [lift, core.option.Option.unwrap_or,
      (show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 2#u32 1#u32 = 2#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 2#u32 3#u32 = 3#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 3#u32 2#u32 = 3#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 3#u32 3#u32 = 3#u32 from rfl),
      (show core.cmp.impls.OrdU32.max 1#u32 0#u32 = 1#u32 from rfl),
      Std.bind_ok, Std.uncurry_apply_pair, bind_tc_eq, Prod.casesOn, List.nil_append, List.append_nil,
      List.cons_append, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      zero_add_one, one_add_one, two_add_one, append_empty, append_single, append_pair, append_three, push_0, push_1, push_2, push_3,
      Std.bind_assoc] <;>
    (try (congr 1; funext)) <;>
    (try (congr 1; funext)) <;>
    simp only [orderedProgram, OperandShape.code, OperandShape.sites, OperandShape.constants,
      OperandShape.names, OperandShape.operand, OperandShape.rightRegister]
  all_goals exact finish_lowering _

theorem lowering_names
    (e l r : Expr) (op : Op) (spellingText : Str) (left right : OperandShape)
    (root : e.kind = .Binary op l r) (lhs : l.kind = left.kind) (rhs : r.kind = right.kind)
    (spelling : op.text = .ok spellingText)
    (leftName : left.copiesName) (rightName : right.copiesName)
    (leftNumber : left.copiesNumber) (rightNumber : right.copiesNumber) :
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok (orderedProgram e.span l.span r.span op spellingText left right) := by
  have copies (shape : OperandShape) (copied : shape.copiesNumber) : shape.lowered = .ok shape := by
    cases shape <;> simp only [OperandShape.copiesNumber] at copied <;>
      simp only [OperandShape.lowered, copied, Std.bind_ok]
  simp only [lowering_reads_names e l r op spellingText left right root lhs rhs spelling leftName rightName,
    copies left leftNumber, copies right rightNumber, Std.bind_ok]

theorem lowering_returned
    (e l r : Expr) (op : Op) (spellingText : Str) (left right : OperandShape) (p : LinearProgram)
    (root : e.kind = .Binary op l r) (lhs : l.kind = left.kind) (rhs : r.kind = right.kind)
    (spelling : op.text = .ok spellingText)
    (leftName : left.copiesName) (rightName : right.copiesName)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p) :
    ∃ a b, left.lowered = .ok a ∧ right.lowered = .ok b ∧
      p = orderedProgram e.span l.span r.span op spellingText a b := by
  rw [lowering_reads_names e l r op spellingText left right root lhs rhs spelling leftName rightName] at compiled
  obtain ⟨a, first, rest⟩ := NumberStorageProof.bind_returned compiled
  obtain ⟨b, second, result⟩ := NumberStorageProof.bind_returned rest
  exact ⟨a, b, first, second, (Result.ok_injective result).symm⟩

theorem OperandShape.name_copied (shape : OperandShape) (share : SharedCopy) : shape.copiesName := by
  cases shape <;> first | exact trivial | exact share _

theorem OperandShape.lowered_number {n : Number} {shape : OperandShape}
    (copied : (OperandShape.number n).lowered = .ok shape)
    (content : ValueCopyContent (.Number n)) : shape = .number n := by
  obtain ⟨m, done, same⟩ := NumberStorageProof.bind_returned copied
  have eq : m = n := by
    cases n with
    | Narrow n => exact Result.ok_injective (done.symm.trans (ExactStack.copy (.Narrow n)))
    | Wide p => exact (ExactStack.copy (.Wide p) content).1 m done
  exact (Result.ok_injective same).symm.trans (congrArg OperandShape.number eq)

theorem lowering (shared : SharedCopy)
    (e l r : Expr) (op : Op) (spellingText : Str) (left right : OperandShape)
    (root : e.kind = .Binary op l r) (lhs : l.kind = left.kind) (rhs : r.kind = right.kind)
    (spelling : op.text = .ok spellingText)
    (leftNumber : left.copiesNumber) (rightNumber : right.copiesNumber) :
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok (orderedProgram e.span l.span r.span op spellingText left right) :=
  lowering_names e l r op spellingText left right root lhs rhs spelling
    (left.name_copied shared) (right.name_copied shared) leftNumber rightNumber

end
end Feelite.OrderingEvaluation
