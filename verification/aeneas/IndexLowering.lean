import IndexInstructions
import OrderingLowering

namespace Feelite.IndexLowering

open Aeneas Aeneas.Std
open OutcomeCall.syntax.ast (Bracket Expr ExprKind ParsedTree RowName)
open LinearIndexExtract.eval.linear
open OrderingEvaluation (OperandShape SharedCopy)

noncomputable section

structure IndexShape (tree : ParsedTree) (receiver selector : Expr) where
  bracket : Usize
  entry : Bracket
  kind : tree.root.kind = .Filter receiver selector bracket
  lookup : Slice.index_usize tree.brackets.deref bracket = .ok entry
  mode : entry.mode = .Index

private def selectorKind (bracket : Usize) (parent : Option Usize) (kind : ExprKind) : ExprKind :=
  match kind with
  | .RowName (.mk _ candidate _ (.Definition (.mk _ (.Host slot key) _))) =>
    if candidate = bracket ∧ parent = none then .Host slot key else kind
  | _ => kind

def IndexShape.query {tree receiver selector} (shape : IndexShape tree receiver selector) : Expr :=
  ⟨selector.span, selectorKind shape.bracket shape.entry.parent selector.kind, selector.height⟩

theorem IndexShape.query_number {tree receiver selector} (shape : IndexShape tree receiver selector)
    (n : BoundarySpec.Number) (kind : selector.kind = .Number n) : shape.query.kind = .Number n := by
  change selectorKind _ _ selector.kind = .Number n
  rw [kind]
  rfl

private theorem selector_cases (bracket : Usize) (parent : Option Usize)
    (kind : ExprKind) (shape : OperandShape)
    (effective : selectorKind bracket parent kind = shape.kind) :
    kind = shape.kind ∨ ∃ (spelling : OrderingEvaluation.Key) (depth : Usize) (span : BoundarySpec.Span)
      (height : U32) (slot : Usize) (key : OrderingEvaluation.Key),
      kind = .RowName (.mk spelling bracket depth (.Definition (.mk span (.Host slot key) height))) ∧
        shape.kind = .Host slot key ∧ parent = none := by
  cases kind <;> try exact Or.inl effective
  case RowName row =>
    cases row with
    | mk spelling candidate depth fallback =>
      cases fallback <;> try exact Or.inl effective
      case Definition definition =>
        cases definition with
        | mk span kind height =>
          cases kind <;> try exact Or.inl effective
          case Host slot key =>
            by_cases same : candidate = bracket ∧ parent = none
            · obtain ⟨rfl, closed⟩ := same
              simp only [selectorKind, and_self, eq_self, closed, ↓reduceIte] at effective
              exact .inr ⟨spelling, depth, span, height, slot, key, rfl, effective.symm, closed⟩
            · exact .inl (by simpa only [selectorKind, ite_eq_right same] using effective)

private theorem max_repeat (a b : U32) :
    core.cmp.impls.OrdU32.max (core.cmp.impls.OrdU32.max a b) b = core.cmp.impls.OrdU32.max a b := by
  simp only [core.cmp.impls.OrdU32.max]
  split <;> simp_all

private theorem index_row_registers (l : Lower) (row : RowName) (entry : Bracket)
    (lookup : Slice.index_usize l.brackets row.bracket = .ok entry)
    (mode : entry.mode = .Index) (parent : entry.parent = none) :
    l.row_registers row = .ok none := by
  have noRow : LinearIndexExtract.syntax.ast.RowName.next_row row l.brackets (some row.bracket) =
      .ok none := by
    rw [LinearIndexExtract.syntax.ast.RowName.next_row]
    simp only [lookup, Std.bind_ok]
    split
    · rfl
    · simp only [mode, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, parent]
      rw [LinearIndexExtract.syntax.ast.RowName.next_row]
  simp [Lower.row_registers, noRow, LinearIndexExtract.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    LinearIndexExtract.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

private theorem selector_operand {tree : ParsedTree} {receiver selector : Expr}
    (form : IndexShape tree receiver selector) (shape : OperandShape)
    (effective : form.query.kind = shape.kind) (l : Lower) (brackets : l.brackets = tree.brackets.deref) :
    l.operand selector = l.lower_expr selector shape.kind none := by
  rw [Lower.operand]
  rcases selector_cases form.bracket form.entry.parent selector.kind shape effective with
    raw | ⟨spelling, depth, span, height, slot, key, raw, host, parent⟩
  · rw [raw]
  · rw [raw, host]
    let row : RowName := .mk spelling form.bracket depth (.Definition (.mk span (.Host slot key) height))
    change l.lower_expr selector (.RowName row) none = _
    have empty (state : Lower) (same : state.brackets = l.brackets) : state.row_registers row = .ok none := by
      apply index_row_registers state row form.entry _ form.mode parent
      rw [same, brackets]
      exact form.lookup
    conv_lhs => rw [Lower.lower_expr]
    conv_rhs => rw [Lower.lower_expr]
    have advance : (∃ next, (l.next + 1#u32 : Result U32) = .ok next) ∨
        (l.next + 1#u32 : Result U32) = .fail .integerOverflow := by
      change (∃ next, UScalar.tryMk .U32 (l.next.val + (1#u32).val) = .ok next) ∨
        UScalar.tryMk .U32 (l.next.val + (1#u32).val) = .fail .integerOverflow
      unfold UScalar.tryMk
      cases UScalar.tryMkOpt .U32 (l.next.val + (1#u32).val)
      · exact .inr rfl
      · exact .inl ⟨_, rfl⟩
    rcases advance with ⟨next, increment⟩ | increment
    · simp (disch := rfl) only [core.option.Option.unwrap_or, increment, Std.bind_ok,
        lift, empty, LinearIndexExtract.syntax.ast.RowName.definition,
        OutcomeCall.syntax.ast.RowName.fallback._simpLemma_, OutcomeCall.syntax.ast.Expr.kind._simpLemma_,
        core.option.Option.expect, Result.ofOption, row]
      rw [Lower.lower_expr]
      simp only [core.option.Option.unwrap_or, increment, lift, Std.bind_ok, max_repeat]
    · simp only [core.option.Option.unwrap_or, increment, Std.bind_ok, Std.bind_fail, lift]

private theorem selector_operation {tree : ParsedTree} {receiver selector : Expr}
    (form : IndexShape tree receiver selector) (shape : OperandShape)
    (effective : form.query.kind = shape.kind) (l : Lower) :
    l.operation selector = .ok (.Static (toStr "evaluate"), l) := by
  rw [Lower.operation]
  rcases selector_cases form.bracket form.entry.parent selector.kind shape effective with
    raw | ⟨_, _, _, _, _, _, raw, _, _⟩
  · cases shape <;> simp only [raw, OperandShape.kind]
  · simp only [raw]

private def operand (shape : OperandShape) (register constant : U32) : Operand :=
  match shape with
  | .input .. => .Temp register
  | _ => .Constant constant

def code (left right : OperandShape) : List Instr :=
  let r := left.rightRegister
  let lhs := operand left 1#u32 0#u32
  let rhs := operand right r (if left.constants.isEmpty then 0#u32 else 1#u32)
  let leftInput := match left with
    | .input slot _ => [.Input 1#u32 (UScalar.cast .U32 slot) 0#u32]
    | _ => []
  let rightInput := match right with
    | .input slot _ => [.Input r (UScalar.cast .U32 slot) (if left.names.isEmpty then 0#u32 else 1#u32)]
    | _ => []
  leftInput ++ [.Outlined (.BeginIndex 0#u32 lhs 0#u32)] ++
    rightInput ++ [.Outlined (.Index 0#u32 rhs 0#u32), .Finish 0#u32]

def program (root l r : Expr) (left right : OperandShape) : LinearProgram :=
  let origin : Site := ⟨root.span, .Static (toStr "[")⟩
  let sites (e : Expr) (shape : OperandShape) : List Site := match shape with
    | .input .. => [⟨e.span, Operation.Static (toStr "evaluate")⟩]
    | _ => []
  {
    code := alloc.vec.Vec.from (code left right)
      (by cases left <;> cases right <;> simp [code] <;> scalar_tac)
    sites := alloc.vec.Vec.from (sites l left ++ [origin] ++ sites r right ++ [origin, origin])
      (by cases left <;> cases right <;> simp <;> scalar_tac)
    constants := alloc.vec.Vec.from (left.constants ++ right.constants)
      (by cases left <;> cases right <;> simp [OperandShape.constants] <;> scalar_tac)
    names := alloc.vec.Vec.from (left.names ++ right.names)
      (by cases left <;> cases right <;> simp [OperandShape.names] <;> scalar_tac)
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.from [⟨l.span, r.span,
      UScalar.cast .U32 (alloc.vec.Vec.len (alloc.vec.Vec.from ((code left right).dropLast) (by
        cases left <;> cases right <;> simp [code] <;> scalar_tac)))⟩] (by simp; scalar_tac)
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    registers := if left.names.isEmpty then 2#u32 else 3#u32
    origin
  }

private theorem push_small {T : Type} (xs : List T) (v : T) (room : xs.length < 7)
    (bound : xs.length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from xs bound) v =
      .ok (alloc.vec.Vec.from (xs ++ [v]) (by simp; scalar_tac)) := by
  unfold alloc.vec.Vec.push
  rw [dite_eq_left (by simp; scalar_tac)]
  simp [List.concat_eq_append]

private theorem short_length {T : Type} (xs : List T) (room : xs.length < 7)
    (b : xs.length ≤ Usize.max) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
      (alloc.vec.Vec.from xs b).len =
      .ok (.Ok (UScalar.cast .U32 (alloc.vec.Vec.from xs b).len)) := by
  have fits : (alloc.vec.Vec.from xs b).len.val ≤ U32.max := by simp; scalar_tac
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    core.num.tryFromUScalar, UScalar.max_UScalarTy_U32_eq, fits, ite_true]

private theorem append_small {T : Type} (xs : List T) (v : T)
    (room : xs.length < 7) (b : xs.length ≤ Usize.max) :
    append (alloc.vec.Vec.from xs b) v =
      .ok (UScalar.cast .U32 (alloc.vec.Vec.from xs b).len,
        alloc.vec.Vec.from (xs ++ [v]) (by simp; scalar_tac)) := by
  simp only [append, short_length xs room b, core.result.Result.expect,
    push_small xs v room b, Std.bind_ok]

private theorem replace_selection (s : SelectionSite) (b : [s].length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SelectionSite)
      (alloc.vec.Vec.from [s] b) 0#usize =
      .ok (s, fun x => alloc.vec.Vec.from [x] b) := by
  have first : Slice.index_usize (alloc.vec.Vec.from [s] b).slice 0#usize = .ok s := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq]
    rfl
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize, first, bind_tc_ok, pure_tc_eq,
    Slice.set, show (0#usize).val = 0 by scalar_tac, Slice.setAtNat]
  rfl

abbrev SelectorScopePop : Prop :=
  ∀ first : U32, let entry : Scope := ⟨first, .Local⟩
    StackExtract.alloc.vec.Vec.pop alloc.alloc.Global
      (alloc.vec.Vec.from [entry] (by simp; scalar_tac)) = .ok (some entry, alloc.vec.Vec.new Scope)

private theorem finish_lowering (p : LinearProgram) :
    (do
      let iter ← alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32))
      let (row, _) ← alloc.vec.into_iter.IteratorIntoIter.next iter
      match row with
      | none => .ok p
      | some _ => .fail .panic) = .ok p := by
  let iter : alloc.vec.into_iter.IntoIter (Expr × U32 × U32) := alloc.vec.Vec.new _
  have start : alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32)) =
      .ok iter := rfl
  have done : alloc.vec.into_iter.IteratorIntoIter.next iter = .ok (none, iter) := rfl
  rw [start]
  simp only [bind_tc_ok, done]

private theorem cast_length {T : Type} (xs : List T) (b : xs.length ≤ Usize.max)
    (n : U32) (size : xs.length = n.val) :
    UScalar.cast .U32 (alloc.vec.Vec.from xs b).len = n := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · simpa using size
  · simp [size]
    scalar_tac

private theorem cast_zero : UScalar.cast .Usize 0#u32 = 0#usize := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq]
  scalar_tac

def copyShape : OperandShape → Result OperandShape
  | .number n => do
    let copy ← LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n
    .ok (.number copy)
  | other => .ok other

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem lowering_effect (shared : SharedCopy) (pop : SelectorScopePop)
    (root : ParsedTree) (l r : Expr) (left right : OperandShape)
    (form : IndexShape root l r)
    (lhs : l.kind = left.kind) (rhs : form.query.kind = right.kind) :
    LinearProgram.lower root = (do
      let left' ← copyShape left
      let right' ← copyShape right
      .ok (program root.root l r left' right')) := by
  have cloneKey (key : OrderingEvaluation.Key) :
      StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
        StackExtract.Global.Insts.CoreAllocAllocatorClone key = .ok key := shared key
  have receiverOperand (state : Lower) : state.operand l = state.lower_expr l left.kind none := by
    rw [Lower.operand, lhs]
  have queryScope (state : Lower) (first : U32) (brackets : state.brackets = root.brackets.deref) :
      state.lower_in_scope r first = (do
        let scopes ← alloc.vec.Vec.push state.scopes ({ first, window := .Local } : Scope)
        let (value, lowered) ← Lower.lower_expr { state with scopes } r right.kind none
        let (_, scopes') ← StackExtract.alloc.vec.Vec.pop alloc.alloc.Global lowered.scopes
        Result.ok (value, { lowered with scopes := scopes' })) := by
    rw [Lower.lower_in_scope]
    apply congrArg (Std.bind _)
    funext scopes
    rw [selector_operand form right rhs { state with scopes } brackets]
  have emitQuery (state : Lower) (instr : Instr) :
      state.emit r instr = state.emit_at ⟨r.span, .Static (toStr "evaluate")⟩ instr := by
    rw [Lower.emit, selector_operation form right rhs, Std.bind_ok]
    rfl
  have emitRoot (state : Lower) (instr : Instr) :
      state.emit (.mk root.root.span (.Filter l r form.bracket) root.root.height) instr =
        state.emit_at ⟨root.root.span, .Static (toStr "[")⟩ instr := by
    simp only [Lower.emit, Lower.operation, OutcomeCall.syntax.ast.Expr.kind._simpLemma_,
      OutcomeCall.syntax.ast.Expr.span._simpLemma_, Std.bind_ok]
    rfl
  have lowerNumber (state : Lower) (e : Expr) (n : BoundarySpec.Number) (dest : Option U32) :=
    Lower.lower_expr.eq_1 state e (.Number n) dest
  have lowerNull (state : Lower) (e : Expr) (dest : Option U32) :=
    Lower.lower_expr.eq_1 state e .Null dest
  have lowerBoolean (state : Lower) (e : Expr) (b : Bool) (dest : Option U32) :=
    Lower.lower_expr.eq_1 state e (.Boolean b) dest
  have lowerHost (state : Lower) (e : Expr) (slot : Usize) (key : OrderingEvaluation.Key) (dest : Option U32) :=
    Lower.lower_expr.eq_1 state e (.Host slot key) dest
  unfold SelectorScopePop at pop
  simp only [LinearProgram.lower, Lower.operation, form.kind, Lower.allocate, Lower.lower_into,
    OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
    Std.bind_ok, Std.uncurry_apply_pair, lift,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 by rfl]
  rw [Lower.lower_expr]
  simp only [core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair, form.lookup,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl]
  rw [Lower.lower_selection]
  simp only [form.mode]
  cases left <;>
    simp only [OperandShape.kind] at lhs <;>
    simp (disch := first | rfl | decide | scalar_tac) only [
      receiverOperand, OperandShape.kind, lowerNumber, lowerNull, lowerBoolean, lowerHost,
      Lower.place_constant, Lower.constant, Lower.place_leaf, Lower.finish_expr, Lower.emit, Lower.emit_at,
      Lower.operation, Lower.pc, core.option.Option.unwrap_or, lhs, form.kind, cloneKey, lift,
      OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
      Std.bind_ok, Std.bind_assoc, bind_tc_eq, Prod.casesOn, Std.uncurry_apply_pair,
      core.result.Result.expect, append_small, push_small, alloc.vec.Vec.new,
      List.nil_append, List.cons_append, List.append_nil,
      cast_length (n := 0#u32), cast_length (n := 1#u32),
      show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
      show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
      show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
      show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
      show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 by rfl,
      show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl]
  all_goals cases right
  all_goals
    simp only [OperandShape.kind] at rhs
    simp (disch := first | rfl | decide | scalar_tac) only [
      queryScope,
      lowerNumber, lowerNull, lowerBoolean, lowerHost,
      Lower.place_constant, Lower.constant, Lower.place_leaf, Lower.finish_expr, emitQuery, emitRoot, Lower.emit_at,
      Lower.pc, core.option.Option.unwrap_or,
      OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
      form.kind, lhs,
      OperandShape.kind, copyShape, cloneKey, pop,
      Std.bind_ok, Std.bind_assoc, bind_tc_eq,
      Prod.casesOn, Std.uncurry_apply_pair,
      LinearIndexExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default, LinearIndexExtract.core.mem.take,
      core.result.Result.expect, lift, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte,
      show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
      show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
      show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
      show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 by rfl,
      show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
      show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 by rfl,
      show core.cmp.impls.OrdU32.max 2#u32 1#u32 = 2#u32 by rfl,
      show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl,
      show core.cmp.impls.OrdU32.max 2#u32 3#u32 = 3#u32 by rfl,
      show core.cmp.impls.OrdU32.max 3#u32 2#u32 = 3#u32 by rfl,
      append_small, push_small, short_length, alloc.vec.Vec.new,
      List.nil_append, List.cons_append, List.append_nil, List.isEmpty_nil, List.isEmpty_cons,
      List.dropLast_cons_cons, List.dropLast_singleton,
      cast_length (n := 0#u32), cast_length (n := 1#u32), cast_length (n := 2#u32),
      cast_length (n := 3#u32), cast_length (n := 4#u32),
      cast_zero, replace_selection, program, code, OperandShape.rightRegister,
      OperandShape.names, OperandShape.constants, operand]
    first
      | exact finish_lowering _
      | exact congrArg (Std.bind _) (funext fun _ => finish_lowering _)
      | exact congrArg (Std.bind _) (funext fun _ =>
          congrArg (Std.bind _) (funext fun _ => finish_lowering _))

private theorem bindCopy {T U : Type} {C D : Prop} {item : T}
    {m : Result T} {next : T → Result U} {post : U → Prop}
    (copy : RestatementView.Run C m (· = item))
    (tail : RestatementView.Run D (next item) post) :
    RestatementView.Run (C ∧ D) (Std.bind m next) post := by
  constructor
  · intro r hr
    obtain ⟨item', returned, result⟩ := NumberStorageProof.bind_returned hr
    cases copy.1 item' returned
    exact tail.1 r result
  · rintro ⟨c, d⟩
    obtain ⟨item', returned⟩ := copy.2 c
    cases copy.1 item' returned
    obtain ⟨r, result⟩ := tail.2 d
    exact ⟨r, by rw [returned, Std.bind_ok, result]⟩

private theorem runOk {T : Type} (x : T) :
    RestatementView.Run True (.ok x) (· = x) :=
  ⟨fun _ h => (Result.ok_injective h).symm, fun _ => ⟨_, rfl⟩⟩

theorem shapeRun (shape : OperandShape)
    (content : ∀ p, shape.kind = .Number (.Wide p) → RestatementView.WideCopyValue) :
    RestatementView.Run
      (match shape.kind with | .Number (.Wide p) => RestatementView.CloneReturns p | _ => True)
      (copyShape shape) (· = shape) := by
  cases shape with
  | number n =>
    cases n with
    | Narrow n =>
      have copied := OrderingEvaluation.literal_copy (.Narrow n) trivial trivial
      change LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Narrow n) =
        .ok (.Narrow n) at copied
      simpa only [copyShape, bind_tc_eq, copied, Std.bind_ok, OperandShape.kind] using
        (runOk (OperandShape.number (.Narrow n)))
    | Wide p =>
      have copied := OrderingEvaluation.numeric_copy (.Wide p)
      change RestatementView.Run (RestatementView.CloneReturns p)
        (OrderingEvaluation.cloneValue (.Number (.Wide p)))
        (fun out => RestatementView.WideCopyValue → out = .Number (.Wide p)) at copied
      rw [OrderingEvaluation.numeric_copy_call] at copied
      constructor
      · intro shape' returned
        change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p))
          (fun v => .ok (OperandShape.number v)) = .ok shape' at returned
        obtain ⟨n, hn, result⟩ := NumberStorageProof.bind_returned returned
        have observed := copied.1 (.Number n) (by
          change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p))
            (fun v => .ok (OperandCall.value.Value.Number v)) = .ok (.Number n)
          rw [hn, Std.bind_ok])
        exact (Result.ok_injective result).symm.trans
          (congrArg OperandShape.number (OperandCall.value.Value.Number.inj (observed (content p rfl))))
      · intro returns
        have same := OrderingEvaluation.literal_copy (.Wide p) returns (content p rfl)
        change LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p) =
          .ok (.Wide p) at same
        refine ⟨OperandShape.number (.Wide p), ?_⟩
        change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p))
          (fun v => .ok (OperandShape.number v)) = .ok _
        rw [same, Std.bind_ok]
  | _ => exact runOk _

theorem shapeReturns (shape : OperandShape) :
    (match shape.kind with | .Number (.Wide p) => RestatementView.CloneReturns p | _ => True) →
    ∃ copied, copyShape shape = .ok copied := by
  cases shape with
  | number n =>
    cases n with
    | Narrow n => exact fun _ => (shapeRun (.number (.Narrow n)) (by intro p h; cases h)).2 trivial
    | Wide p =>
      rintro ⟨q, hq⟩
      refine ⟨.number (.Wide q), ?_⟩
      simp only [copyShape, LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone,
        LinearIndexExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
      change Std.bind (RestatementView.cloneWide p) _ = _
      rw [hq, Std.bind_ok]
  | _ => exact fun _ => ⟨_, rfl⟩

set_option linter.unusedVariables false in
theorem lowering :
  ∀ (shared : SharedCopy) (pop : SelectorScopePop)
    (root : ParsedTree) (l r : Expr) (left right : OperandShape)
    (form : IndexShape root l r)
    (lhs : l.kind = left.kind) (rhs : form.query.kind = right.kind),
    let returns := fun shape : OperandShape => match shape.kind with
      | .Number (.Wide p) => RestatementView.CloneReturns p
      | _ => True
    (∀ shape ∈ [left, right], ∀ p, shape.kind = .Number (.Wide p) → RestatementView.WideCopyValue) →
    RestatementView.Run (returns left ∧ returns right) (LinearProgram.lower root)
      (· = program root.root l r left right) := by
  intro shared pop root l r left right form lhs rhs
  dsimp only
  intro content
  rw [lowering_effect shared pop root l r left right form lhs rhs]
  simpa only [and_true, bind_tc_eq] using
    (bindCopy (next := fun first =>
      Std.bind (copyShape right) (fun second => .ok (program root.root l r first second)))
      (shapeRun left (content left (by simp)))
      (bindCopy (next := fun second => .ok (program root.root l r left second))
        (shapeRun right (content right (by simp))) (runOk (program root.root l r left right))))


abbrev ChildIterator := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Expr)

abbrev nextChild (iter : ChildIterator) :=
  core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Expr) iter

theorem list_children_done (l : Lower) (root : Expr) (first : U32) (iter rest : ChildIterator)
    (finished : nextChild iter = .ok (none, rest)) :
    l.lower_list_children root first iter = .ok l := by
  rw [Lower.lower_list_children]
  simp only [finished, Std.bind_ok, Std.uncurry_apply_pair]

theorem list_child (l written checked : Lower) (root child : Expr) (first reg pc : U32)
    (iter rest : ChildIterator) (index : Usize)
    (next : nextChild iter = .ok (some (index, child), rest))
    (offset : (first + UScalar.cast .U32 index : Result U32) = .ok reg)
    (lowered : l.lower_into child reg = .ok written)
    (check : written.emit root (.CheckItem reg) = .ok (pc, checked)) :
    l.lower_list_children root first iter = checked.lower_list_children root first rest := by
  rw [Lower.lower_list_children]
  simp only [next, lift, offset, lowered, check, Std.bind_ok, Std.uncurry_apply_pair]

def singletonProgram (root receiver child query : Expr) (b : Bool) (n : BoundarySpec.Number) : LinearProgram :=
  let origin : Site := ⟨root.span, .Static (toStr "[")⟩
  let listSite : Site := ⟨receiver.span, .Static (toStr "[")⟩
  let childSite : Site := ⟨child.span, .Static (toStr "evaluate")⟩
  {
    code := alloc.vec.Vec.from [.BeginCollection, .Copy 2#u32 (.Constant 0#u32), .CheckItem 2#u32,
      .List 1#u32 2#u32 1#u32, .Outlined (.BeginIndex 0#u32 (.Temp 1#u32) 0#u32),
      .Outlined (.Index 0#u32 (.Constant 1#u32) 0#u32), .Finish 0#u32] (by simp; scalar_tac)
    sites := alloc.vec.Vec.from [listSite, childSite, listSite, listSite, origin, origin, origin] (by simp; scalar_tac)
    constants := alloc.vec.Vec.from [.Boolean b, .Number n] (by simp; scalar_tac)
    names := alloc.vec.Vec.new _
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.from [⟨receiver.span, query.span, 6#u32⟩] (by simp; scalar_tac)
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    registers := 3#u32
    origin
  }

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem singletonEffect (pop : SelectorScopePop)
    (root : ParsedTree) (receiver child query : Expr) (b : Bool) (n : BoundarySpec.Number)
    (form : IndexShape root receiver query)
    (list : receiver.kind = .List (alloc.vec.Vec.from [child] (by simp; scalar_tac)))
    (boolean : child.kind = .Boolean b) (number : query.kind = .Number n) :
    LinearProgram.lower root = (do
      let copy ← LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n
      .ok (singletonProgram root.root receiver child query b copy)) := by
  unfold SelectorScopePop at pop
  let children : alloc.vec.Vec Expr := alloc.vec.Vec.from [child] (by simp; scalar_tac)
  let iter : ChildIterator := ⟨⟨children.slice, 0⟩, 0#usize⟩
  let after : ChildIterator := ⟨⟨children.slice, 1⟩, 1#usize⟩
  have selection : core.slice.Slice.iter children.slice = .ok iter.iter := rfl
  have start : core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Expr) iter.iter = .ok iter := rfl
  have first : nextChild iter = .ok (some (0#usize, child), after) := by
    simp [nextChild, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
      iter, after, children, alloc.vec.Vec.slice, alloc.vec.Vec.from,
      show (0#usize + 1#usize : Result Usize) = .ok 1#usize by
        obtain ⟨i, run, val⟩ := NumberInputs.checked
          (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
        rw [run, show i = 1#usize by apply UScalar.eq_of_val_eq; scalar_tac]]
  have last : nextChild after = .ok (none, after) := by
    simp [nextChild, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next, after, children, alloc.vec.Vec.slice, alloc.vec.Vec.from]
  have zero : UScalar.cast .U32 0#usize = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> scalar_tac
  have count : UScalar.cast .U32 children.len = 1#u32 := cast_length _ _ 1#u32 rfl
  have single (l : Lower) : l.lower_list_children receiver 2#u32 iter = (do
      let written ← l.lower_into child 2#u32
      let (_, checked) ← written.emit receiver (.CheckItem 2#u32)
      .ok checked) := by
    rw [Lower.lower_list_children]
    simp only [first, Std.bind_ok, Std.uncurry_apply_pair, lift,
      zero, show (2#u32 + 0#u32 : Result U32) = .ok 2#u32 by rfl,
      list_children_done _ _ _ _ _ last]
  change receiver.kind = .List children at list
  simp only [LinearProgram.lower, Lower.operation, form.kind, Lower.allocate, Lower.lower_into,
    OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
    Std.bind_ok, Std.uncurry_apply_pair, lift,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 by rfl]
  rw [Lower.lower_expr]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, lift]
  simp only [core.option.Option.unwrap_or, Std.bind_ok,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl]
  unfold Lower.lower_selection
  simp only [form.lookup, form.mode, Std.bind_ok]
  unfold Lower.operand
  rw [Lower.lower_expr, list]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, lift, core.option.Option.unwrap_or, count,
    Lower.allocate,
    show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
    show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 3#u32 = 3#u32 by rfl]
  have iterCall : core.slice.Slice.iter children.deref = .ok iter.iter := selection
  simp (disch := first | rfl | scalar_tac) only
    [Lower.emit, Lower.operation, Lower.emit_at, iterCall, start, list, boolean, form.kind,
    OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
    append_small, push_small, alloc.vec.Vec.new, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [single, Std.bind_ok, Std.uncurry_apply_pair, Lower.lower_into, core.option.Option.unwrap_or,
    core.cmp.impls.OrdU32.max, ite_self, lift,
    show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
    show ¬ (3#u32 < 2#u32) by decide, show 2#u32 < 3#u32 by decide, ↓reduceIte]
  rw [Lower.lower_expr, boolean]
  simp (disch := first | rfl | scalar_tac) only
    [core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    Lower.place_constant, Lower.constant, Lower.place_leaf, Lower.finish_expr, Lower.emit, Lower.emit_at,
    Lower.operation, form.kind, list, boolean, append_small, push_small, alloc.vec.Vec.new,
    OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
    List.nil_append, List.cons_append, List.append_nil,
    show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 3#u32 = 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 2#u32 = 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 3#u32 = 3#u32 by rfl,
    show ¬ (2#u32 = 3#u32) by decide, show ¬ (1#u32 = 3#u32) by decide,
    show ¬ (0#u32 = 1#u32) by decide, ↓reduceIte]
  simp (disch := first | rfl | scalar_tac) only
    [show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 by rfl,
    append_small, push_small, Std.bind_ok, Std.uncurry_apply_pair, List.nil_append, List.append_nil]
  unfold Lower.lower_in_scope
  simp only [push_small, Std.bind_ok, Std.uncurry_apply_pair, List.nil_append]
  unfold Lower.operand
  simp only [number, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
  simp (disch := first | rfl | scalar_tac) only
    [core.option.Option.unwrap_or, show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 3#u32 = 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 3#u32 = 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 2#u32 = 3#u32 by rfl,
    cast_length (n := 0#u32), cast_length (n := 1#u32), append_small, push_small,
    lift, Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn, bind_tc_eq]
  rw [Lower.lower_expr]
  simp only [core.option.Option.unwrap_or, lift, Std.bind_ok, Std.bind_assoc, bind_tc_eq, Std.uncurry_apply_pair,
    show (2#u32 + 1#u32 : Result U32) = .ok 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 2#u32 3#u32 = 3#u32 by rfl,
    show core.cmp.impls.OrdU32.max 3#u32 3#u32 = 3#u32 by rfl]
  congr 1
  funext copy
  simp (disch := first | rfl | scalar_tac) only [Lower.place_constant, Lower.constant, Lower.place_leaf,
    Lower.finish_expr, Lower.pc, Lower.emit, Lower.emit_at, Lower.operation, lift, list, boolean, number, form.kind,
    OutcomeCall.syntax.ast.Expr.kind._simpLemma_, OutcomeCall.syntax.ast.Expr.span._simpLemma_,
    bind_tc_eq, Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn,
    core.option.Option.unwrap_or, List.nil_append, List.cons_append, List.append_nil, alloc.vec.Vec.new,
    append_small, push_small, short_length, core.result.Result.expect, pop,
    cast_length (n := 0#u32), cast_length (n := 1#u32), cast_length (n := 6#u32), cast_zero, replace_selection,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl,
    LinearIndexExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default, LinearIndexExtract.core.mem.take,
    singletonProgram]
  exact finish_lowering _


theorem singleton :
  ∀ (pop : SelectorScopePop)
    (root : ParsedTree) (receiver child query : Expr) (b : Bool) (n : BoundarySpec.Number),
    IndexShape root receiver query →
    receiver.kind = .List (alloc.vec.Vec.from [child] (by simp; scalar_tac)) →
    child.kind = .Boolean b → query.kind = .Number n →
    let run := LinearProgram.lower root
    let expected := singletonProgram root.root receiver child query b n
    match n with
    | .Narrow _ => run = .ok expected
    | .Wide p => RestatementView.WideCopyValue →
        RestatementView.Run (RestatementView.CloneReturns p) run (· = expected) := by
  intro pop root receiver child query b n form list boolean number
  rw [singletonEffect pop root receiver child query b n form list boolean number]
  cases n with
  | Narrow n =>
    have copied := OrderingEvaluation.literal_copy (.Narrow n) trivial trivial
    change LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Narrow n) =
      .ok (.Narrow n) at copied
    simp only [copied, Std.bind_ok]
  | Wide ptr =>
    dsimp only
    intro content
    have run := shapeRun (.number (.Wide ptr)) (fun _ _ => content)
    constructor
    · intro p returned
      change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide ptr))
        (fun n => .ok (singletonProgram root.root receiver child query b n)) = .ok p at returned
      obtain ⟨n, copy, result⟩ := NumberStorageProof.bind_returned returned
      have shape := run.1 (.number n) (by
        change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide ptr))
          (fun v => .ok (OperandShape.number v)) = .ok (.number n)
        rw [copy, Std.bind_ok])
      exact (Result.ok_injective result).symm.trans
        (congrArg (singletonProgram root.root receiver child query b) (OperandShape.number.inj shape))
    · intro returns
      have copied := OrderingEvaluation.literal_copy (.Wide ptr) returns content
      change LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide ptr) =
        .ok (.Wide ptr) at copied
      refine ⟨singletonProgram root.root receiver child query b (.Wide ptr), ?_⟩
      change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone (.Wide ptr))
        (fun v => .ok (singletonProgram root.root receiver child query b v)) = .ok _
      rw [copied, Std.bind_ok]

end
end Feelite.IndexLowering
