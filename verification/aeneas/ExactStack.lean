import NumberStorageProof
import ExactEntry

namespace Feelite.ExactStack

open Aeneas Aeneas.Std
open BoundarySpec
open OperandCall.«syntax».ast (Op)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (operate_binary)

noncomputable section

open RestatementView (Run WideCopyValue CloneReturns IsNarrow cloneWide)
open feelite.number (Repr)

theorem copy :
    ∀ n : Number,
      let run := LinearExactExtract.number.Number.Insts.CoreCloneClone.clone n
      match n with
      | .Narrow _ => run = .ok n
      | .Wide p => WideCopyValue → Run (CloneReturns p) run (· = n) := by
  intro n
  cases n with
  | Narrow n =>
    simp only [LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.NarrowNumber.Insts.CoreCloneClone.clone, Std.bind_ok]
  | Wide p =>
    change WideCopyValue → Run (CloneReturns p)
      (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p)) (· = .Wide p)
    intro content
    have call : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p) =
        Std.bind (cloneWide p) (fun q => .ok (Repr.Wide q : Number)) := by
      simp only [LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
        LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
      rfl
    rw [call]
    constructor
    · intro r returned
      cases cloned : cloneWide p with
      | ret q =>
        rw [cloned, Std.bind_ok] at returned
        exact (Result.ok_injective returned).symm.trans
          (congrArg Repr.Wide (content p q cloned))
      | vis eff k =>
        rw [cloned, Std.bind_vis] at returned
        exact (vis_not_ok returned).elim
      | div =>
        rw [cloned, Std.bind_div] at returned
        exact (div_not_ok returned).elim
    · rintro ⟨q, cloned⟩
      rw [cloned, Std.bind_ok]
      exact ⟨_, rfl⟩


open LinearExactExtract.eval.linear (Instr LinearProgram Site Lower)
open LinearExactExtract.eval.source_eval (Machine Progress evaluate run_next step step_refusal)
open LinearExactExtract.eval.state (StepBudget)
open PowerBudgetExtract (Poll Polls)

def binarySite (span : Span) (opName : Str) : Site :=
  ⟨span, .Static opName⟩

def binaryProgram (span : Span) (op : Op) (opName : Str) (a b : Number) : LinearProgram :=
  let site := binarySite span opName
  {
    code := alloc.vec.Vec.from [.Binary op 0#u32 (.Constant 0#u32) (.Constant 1#u32),
      .Finish 0#u32] (by simp; scalar_tac)
    sites := alloc.vec.Vec.from [site, site] (by simp; scalar_tac)
    constants := alloc.vec.Vec.from [.Number a, .Number b] (by simp; scalar_tac)
    names := alloc.vec.Vec.new _
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.new _
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    registers := 2#u32
    origin := site
  }

private theorem zero_add_one : (0#u32 + 1#u32 : Result U32) = .ok 1#u32 := rfl
private theorem one_add_one : (1#u32 + 1#u32 : Result U32) = .ok 2#u32 := rfl

private theorem push_small {T : Type} (items : List T) (item : T)
    (room : items.length < 3) (bound : items.length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from items bound) item =
      .ok (alloc.vec.Vec.from (items ++ [item]) (by simp; scalar_tac)) := by
  unfold alloc.vec.Vec.push
  rw [dite_eq_left (by simp; scalar_tac)]
  simp [List.concat_eq_append]

private theorem append_small {T : Type} (items : List T) (item : T) (index : U32)
    (room : items.length < 3) (bound : items.length ≤ Usize.max) (size : items.length = index.val) :
    LinearExactExtract.eval.linear.append (alloc.vec.Vec.from items bound) item =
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
  unfold LinearExactExtract.eval.linear.append
  dsimp only
  rw [converted]
  simp [core.result.Result.expect, push_small items item room bound]

private theorem append_empty {T : Type} (value : T) :
    LinearExactExtract.eval.linear.append (alloc.vec.Vec.new T) value =
      .ok (0#u32, alloc.vec.Vec.from [value] (by simp; scalar_tac)) :=
  append_small [] value 0#u32 (by simp) _ (by scalar_tac)

private theorem append_single {T : Type} (first second : T) (bound : [first].length ≤ Usize.max) :
    LinearExactExtract.eval.linear.append (alloc.vec.Vec.from [first] bound) second =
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

theorem lowering (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (spelling : op.text = .ok opName) :
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = (do
      let a' ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a
      let b' ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b
      .ok (binaryProgram e.span op opName a' b')) := by
  simp only [LinearProgram.lower, Lower.operation, Expr.kind._simpLemma_, Expr.span._simpLemma_,
    root, spelling, Std.bind_ok,
    Lower.allocate, Lower.lower_into, Lower.lower_expr, Lower.operand, lhs, rhs,
    Lower.place_constant, Lower.constant, Lower.place_leaf, Lower.finish_expr,
    Lower.emit, Lower.emit_at,
    LinearExactExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default, LinearExactExtract.core.mem.take]
  simp [lift, core.cmp.impls.OrdU32.max, zero_add_one, one_add_one,
    append_empty, append_single, push_small, binaryProgram, binarySite]
  congr 1
  funext a'
  congr 1
  funext b'
  exact lower_empty_bodies (binaryProgram e.span op opName a' b') 2#u32


def initialBudget (steps : Usize) : StepBudget := ⟨steps⟩

private theorem start_budget (steps : Usize) : StepBudget.new steps = .ok (initialBudget steps) := rfl

theorem initial_admitted (poll : Poll) (ctx : PowerBudgetExtract.evaluation_context.EvaluationContext)
    (site : Site) (program : LinearProgram) (steps left : Usize) (running : poll ctx = .ok false)
    (charged : Usize.checked_sub steps 1#usize = some left) :
    enterAt poll (initialBudget steps) ctx site program = .ok (.Ok (), ⟨left⟩) := by
  simp only [enterAt, guard, StepBudget.spend_step.observed, running, Std.bind_ok,
    Bool.false_eq_true, ↓reduceIte, lift, initialBudget, charged, Std.uncurry_apply_pair]

theorem initial_cancelled (poll : Poll) (ctx : PowerBudgetExtract.evaluation_context.EvaluationContext)
    (site : Site) (program : LinearProgram) (steps : Usize) (stopped : poll ctx = .ok true) :
    enterAt poll (initialBudget steps) ctx site program = .ok (.Err (.Runtime .Cancelled), initialBudget steps) := by
  simp only [enterAt, guard, StepBudget.spend_step.observed, stopped, refusal_cancelled,
    Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]

theorem initial_limited (text : PowerDiagnostics.Text) (poll : Poll)
    (ctx : PowerBudgetExtract.evaluation_context.EvaluationContext) (site : Site)
    (program : LinearProgram) (steps : Usize) (op : Str) (atOp : site.operation.text program = .ok op)
    (running : poll ctx = .ok false) (closed : Usize.checked_sub steps 1#usize = none) :
    enterAt poll (initialBudget steps) ctx site program =
      .ok (.Err (.Failure (limit site.span op)), initialBudget steps) := by
  have result := classify text poll (initialBudget steps) ctx site program op false atOp running
  unfold Classified Node at result
  simpa only [initialBudget, Bool.false_eq_true, ↓reduceIte, closed, and_true] using result

private def machineAt (pc : U32) (v : Value) : Machine :=
  {
    registers := alloc.vec.Vec.from [v, .Null] (by simp; scalar_tac)
    base := 0#usize
    pc
    returns := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    index_receivers := alloc.vec.Vec.new _
    collections := alloc.vec.Vec.new _
  }

private theorem cast_zero : UScalar.cast .Usize 0#u32 = 0#usize := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq]
  scalar_tac

private theorem cast_one : UScalar.cast .Usize 1#u32 = 1#usize := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq]
  scalar_tac

private theorem cast_two : UScalar.cast .Usize 2#u32 = 2#usize := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq]
  scalar_tac

private theorem zero_usize_add : (0#usize + 0#usize : Result Usize) = .ok 0#usize := by
  have sound := Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac)
  generalize h : (0#usize + 0#usize : Result Usize) = result at sound
  cases result with
  | div => simp only [WP.spec_div] at sound
  | vis _ _ => simp only [WP.spec_vis] at sound
  | ret n =>
    simp only [WP.spec_ok] at sound
    congr 1
    apply UScalar.eq_of_val_eq
    scalar_tac

private theorem vec_index {T : Type} (items : List T) (bound : items.length ≤ Usize.max)
    (i : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.from items bound) i =
      (match items[i.val]? with | none => .fail .arrayOutOfBounds | some x => .ok x) := by
  change Slice.index_usize (alloc.vec.Vec.from items bound).slice i = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from items bound).val[i.val]? with
    | none => Result.fail .arrayOutOfBounds | some x => Result.ok x) = _
  rw [alloc.vec.Vec.from_val]

private theorem vec_replace_first {T : Type} (x y : T) (bound : [x, y].length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.from [x, y] bound) 0#usize =
      .ok (x, fun z => alloc.vec.Vec.from [z, y] bound) := by
  have found : Slice.index_usize (alloc.vec.Vec.from [x, y] bound).slice 0#usize = .ok x := by
    change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.from [x, y] bound) 0#usize = _
    rw [vec_index, show (0#usize).val = 0 by scalar_tac]
    rfl
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize,
    found, bind_tc_ok, pure_tc_eq,
    Slice.set, show (0#usize).val = 0 by scalar_tac, Slice.setAtNat]
  rfl

private theorem start_machine (span : Span) (op : Op) (opName : Str) (a b : Number) :
    Machine.new (binaryProgram span op opName a b) (.new _) = .ok (machineAt 0#u32 .Null) := by
  have cloned : LinearExactExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  have data := alloc.vec.Vec.resize_spec LinearExactExtract.value.Value.Insts.CoreCloneClone
    (.new _) 2#usize .Null cloned
  generalize h : alloc.vec.Vec.resize LinearExactExtract.value.Value.Insts.CoreCloneClone
    (.new _) 2#usize .Null = resized at data
  cases resized with
  | div => simp only [WP.spec_div] at data
  | vis _ _ => simp only [WP.spec_vis] at data
  | ret v =>
    simp only [WP.spec_ok] at data
    have vals : v.val = List.replicate (2#usize).val Value.Null := by
      simpa [List.resize] using data
    have contents : v = (machineAt 0#u32 .Null).registers := by
      apply alloc.vec.Vec.ext
      change v.val = (alloc.vec.Vec.from [Value.Null, .Null] _).val
      rw [vals, alloc.vec.Vec.from_val, show (2#usize).val = 2 by scalar_tac]
      rfl
    simp only [Machine.new, binaryProgram, lift, cast_two, Std.bind_ok, h, contents]
    rfl

theorem step_binary (poll : Poll) (s : Evaluation)
    (span : Span) (op : Op) (opName : Str) (a b : Number) (budget : StepBudget)
    (left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
    (right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b) :
    step.observed poll s (binaryProgram span op opName a b) (machineAt 0#u32 .Null) budget = (do
      let (checked, nextBudget) ← enterAt poll budget s.context (binarySite span opName)
        (binaryProgram span op opName a b)
      match checked with
      | .Err f => .ok (.Err f, s, machineAt 0#u32 .Null, nextBudget)
      | .Ok () => do
        let (result, u) ← operate_binary s span op (.Number a) (.Number b)
        match result with
        | .Ok value => .ok (.Ok .Continue, u, machineAt 1#u32 value, nextBudget)
        | .Err f => .ok (.Err f, u, machineAt 1#u32 .Null, nextBudget)) := by
  simp only [step.observed, binaryProgram, binarySite, machineAt, lift, cast_zero, cast_one,
    zero_add_one, zero_usize_add, vec_index, vec_replace_first, Machine.read, Machine.write,
    LinearExactExtract.value.Value.Insts.CoreCloneClone.clone, left, right,
    Std.bind_ok, Std.uncurry_apply_pair,
    show (0#usize).val = 0 by scalar_tac, show (1#usize).val = 1 by scalar_tac,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  unfold enterAt
  rw [Std.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨r, nextBudget⟩
  cases r with
  | Ok u =>
    cases u
    simp only [Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    congr 1
    funext p
    rcases p with ⟨r, u⟩
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Err f =>
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]

theorem step_finish (poll : Poll) (s : Evaluation) (span : Span) (op : Op) (opName : Str)
    (a b : Number) (value : Value) (budget : StepBudget) :
    step.observed poll s (binaryProgram span op opName a b) (machineAt 1#u32 value) budget =
      .ok (.Ok (.Finish 0#u32), s, machineAt 2#u32 value, budget) := by
  simp only [step.observed, binaryProgram, machineAt, lift, one_add_one, cast_one,
    vec_index, Std.bind_ok, List.getElem?_cons_zero, List.getElem?_cons_succ,
    show (1#usize).val = 1 by scalar_tac]

private theorem take_finished (value : Value) :
    Machine.take_temp (machineAt 2#u32 value) 0#u32 = .ok (value, machineAt 2#u32 .Null) := by
  simp only [machineAt, Machine.take_temp, lift, cast_zero, zero_usize_add,
    vec_replace_first, core.mem.replace, Std.bind_ok, Std.uncurry_apply_pair]

theorem run_lowered {T : Type} (e l r : Expr) (op : Op) (opName : Str)
    (a b : Number) (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a)
    (rhs : r.kind = .Number b) (spelling : op.text = .ok opName)
    (run : LinearProgram → Result T)
    (left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
    (right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b) :
    (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; run program) =
      run (binaryProgram e.span op opName a b) := by
  rw [lowering e l r op opName a b root lhs rhs spelling, left, right]
  change Std.bind (Std.bind (.ok a) (fun a' =>
    Std.bind (.ok b) (fun b' => .ok (binaryProgram e.span op opName a' b')))) run = _
  simp only [Std.bind_ok]

theorem binary_refused (poll : Poll) (s : Evaluation) (steps : Usize)
    (span : Span) (op : Op) (opName : Str) (a b : Number) (failure : Failure)
    (refused : enterAt poll (initialBudget steps) s.context (binarySite span opName)
      (binaryProgram span op opName a b) = .ok (.Err failure, initialBudget steps))
    (left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
    (right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b) :
    evaluate.answer.observed poll s (binaryProgram span op opName a b) steps = .ok (.Err failure, s) := by
  simp only [evaluate.answer.observed_start, start_machine, start_budget, Std.bind_ok]
  rw [run_next.answer.observed_next]
  simp [step_binary _ _ _ _ _ _ _ _ left right, refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok]

theorem binary_failure (poll : Poll) (s : Evaluation) (steps : Usize)
    (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (spelling : op.text = .ok opName)
    (stopped : poll s.context = .ok true)
    (left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
    (right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b) :
    (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer.observed poll s program steps) =
      .ok (.Err (.Runtime .Cancelled), s) := by
  refine (run_lowered e l r op opName a b root lhs rhs spelling
    (fun program => evaluate.answer.observed poll s program steps) left right).trans ?_
  exact binary_refused poll s steps e.span op opName a b _
    (initial_cancelled _ _ _ _ steps stopped) left right

theorem compute_copied (poll : Poll) (s : Evaluation) (steps leftSteps : Usize) (span : Span) (op : Op) (opName : Str)
    (a b : Number) (admitted : poll s.context = .ok false)
    (charged : Usize.checked_sub steps 1#usize = some leftSteps)
    (left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
    (right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b) :
    evaluate.answer.observed poll s (binaryProgram span op opName a b) steps =
      operate_binary s span op (.Number a) (.Number b) := by
  simp only [evaluate.answer.observed_start, start_machine, start_budget, Std.bind_ok]
  rw [run_next.answer.observed_next]
  simp only [step_binary _ _ _ _ _ _ _ _ left right, initial_admitted _ _ _ _ steps leftSteps admitted charged,
    Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc]
  conv => rhs; rw [← Std.bind_pure (operate_binary s span op (.Number a) (.Number b))]
  congr 1
  funext pair
  obtain ⟨result, next⟩ := pair
  cases result with
  | Ok v =>
    simp only [Std.uncurry_apply_pair, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [run_next.answer.observed_next]
    simp [step_finish, take_finished, core.result.Result.Insts.CoreOpsTry.branch]
  | Err f =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok]


def constantReturns (constants : List Value) (slot : Nat) : Prop :=
  ∀ ptr, constants[slot]? = some (.Number (.Wide ptr)) → CloneReturns ptr

private theorem clone_run (n : Number) (content : IsNarrow n ∨ WideCopyValue) :
    Run (RestatementView.NumberCloneReturns n)
      (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone n) (· = n) := by
  cases n with
  | Narrow n =>
    rw [show LinearExactExtract.number.Number.Insts.CoreCloneClone.clone (.Narrow n) =
      .ok (.Narrow n) from copy (.Narrow n)]
    exact ⟨fun _ h => (Result.ok_injective h).symm, fun _ => ⟨_, rfl⟩⟩
  | Wide p =>
    exact copy (.Wide p) (content.resolve_left (fun h => h))

theorem run_with_literals {T : Type} (e l r : Expr) (op : Op) (opName : Str)
    (a b : Number) (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a)
    (rhs : r.kind = .Number b) (spelling : op.text = .ok opName)
    (content : ∀ n ∈ [a, b], IsNarrow n ∨ WideCopyValue)
    (run : LinearProgram → Result T) {returns : Prop} {post : T → Prop}
    (afterCopy :
      LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a →
      LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b →
      Run returns (run (binaryProgram e.span op opName a b)) post) :
    Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧ returns)
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; run program) post := by
  have copyA := clone_run a (content a (by simp))
  have copyB := clone_run b (content b (by simp))
  constructor
  · intro out returned
    change Std.bind (LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩) run = .ok out at returned
    obtain ⟨program, lowered, _⟩ := NumberStorageProof.bind_returned returned
    rw [lowering e l r op opName a b root lhs rhs spelling] at lowered
    change Std.bind (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a) (fun a' =>
      Std.bind (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b) (fun b' =>
        .ok (binaryProgram e.span op opName a' b'))) = .ok program at lowered
    obtain ⟨a', ha, hbProgram⟩ := NumberStorageProof.bind_returned lowered
    obtain ⟨b', hb, _⟩ := NumberStorageProof.bind_returned hbProgram
    have left := (copyA.1 _ ha ▸ ha)
    have right := (copyB.1 _ hb ▸ hb)
    rw [run_lowered e l r op opName a b root lhs rhs spelling run left right] at returned
    exact (afterCopy left right).1 out returned
  · rintro ⟨ra, rb, ready⟩
    obtain ⟨a', ha⟩ := copyA.2 ra
    obtain ⟨b', hb⟩ := copyB.2 rb
    have left := (copyA.1 _ ha ▸ ha)
    have right := (copyB.1 _ hb ▸ hb)
    rw [run_lowered e l r op opName a b root lhs rhs spelling run left right]
    exact (afterCopy left right).2 ready

theorem finish
    (poll : Poll) (s : Evaluation) (steps leftSteps : Usize)
    (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (_root : e.kind = .Binary op l r) (_lhs : l.kind = .Number a) (_rhs : r.kind = .Number b)
    (_spelling : op.text = .ok opName)
    (_admitted : poll s.context = .ok false)
    (_charged : Usize.checked_sub steps 1#usize = some leftSteps)
    {result : core.result.Result Value feelite.eval.failure.EvaluationFailure} {last : Evaluation}
    (_run : operate_binary s e.span op (.Number a) (.Number b) = .ok (result, last)) :
    (∀ n ∈ [a, b], IsNarrow n ∨ WideCopyValue) →
    Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧
      (∀ program, LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program →
        constantReturns program.constants.val 0 ∧ constantReturns program.constants.val 1))
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer.observed poll s program steps)
      (· = (result, last)) := by
  intro content
  apply run_with_literals e l r op opName a b _root _lhs _rhs _spelling content
  intro left right
  have done := (compute_copied poll s steps leftSteps e.span op opName a b _admitted _charged left right).trans _run
  exact ⟨fun _ returned => Result.ok_injective (returned.symm.trans done),
    fun _ => ⟨_, done⟩⟩


theorem fixed_enter :
    guard Polls.fixed = StepBudget.spend_step := rfl

theorem fixed_result :
    OutcomeCall.eval.evaluate_host_aware_from_state.observed Polls.fixed = OutcomeCall.eval.evaluate_host_aware_from_state := by
  funext s program steps
  simp only [OutcomeCall.eval.evaluate_host_aware_from_state.observed, OutcomeCall.eval.evaluate_host_aware_from_state,
    evaluate.answer.observed_fixed, OutcomeCall.eval.source_eval.evaluate.answer]


end
end Feelite.ExactStack
