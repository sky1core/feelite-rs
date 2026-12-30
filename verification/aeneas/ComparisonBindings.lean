import DeclaredProgram
import OrderingInputs
import ExactStack
import RestatementView

namespace Feelite.ComparisonCompile

open OrderingInput
open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation
open OperandCall.value (Value)
open ProgramExtract.program (Program)
open ProgramProof (Inputs)
open BoundarySpec (Number)
open OutcomeCall.«syntax».ast (Expr)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label Mismatch Ranked)
open RestatementView
open PowerBudgetExtract (Poll Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open ProgramExtract.evaluation_context (EvaluationContext)
open LinearOrderingExtract.eval.linear (LinearProgram Site Operand)
open LinearOrderingExtract.eval.source_eval (Machine evaluate run_next)
open LinearOrderingExtract.eval.state (StepBudget)
open BinaryExtract.eval (operate_binary)
open BoundarySpec (Span Outcome)
open OrderingEvaluation (Defaults LibraryCalls readName Key Answers exactly faults bothNull SharedCopy)
open feelite.Feelite.NumberCompareTarget (toStored)
open feelite.Feelite.ExactComparisonSpec (compareExact)
open feelite.Feelite.NumberCompareTarget (numeratorAt)
open ComparisonParser (Operand Ref Fits Tokens Pops named pair branch)
open AtomExtract.«syntax».names (valid_declaration_name)
open AtomExtract.«syntax».token (CompileTokens)
open CompileExtract.program (compile read_source)
open feelite.diagnostic (Diagnostic)
open DeclaredName (host NamesShared)

noncomputable section

private def CopyKind (v w : Value) : Prop :=
  match v with
  | .Number _ => ∃ n, w = .Number n
  | _ => w = v

private theorem cloneKind (share : SharedCopy) (v : Value) :
    Run (ValueCopyReturns v) (cloneValue v) (CopyKind v) := by
  cases v with
  | Number n =>
    constructor
    · intro result copied
      rw [numeric_copy_call] at copied
      obtain ⟨num, _, eq⟩ := NumberStorageProof.bind_returned copied
      exact ⟨num, (Result.ok_injective eq).symm⟩
    · intro returns
      cases n with
      | Narrow n => exact ⟨_, numeric_copy (.Narrow n)⟩
      | Wide ptr => exact (numeric_copy (.Wide ptr)).2 returns
  | _ => exact run_of_eq (clone share _ trivial trivial)

private theorem inputByKind {s : Evaluation} {p : LinearProgram} {m : Machine} {budget left : StepBudget}
    {poll : U32 → Poll} {site : Site} {dest slot key pc : U32} {arc : Key} {text : Str}
    {value : Value} {returns : Prop} {post : Outcome Value × Evaluation → Prop}
    (instruction : Loaded p m (.Input dest slot key) site)
    (guard : checked (poll m.pc) budget s.context site p = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (keyAt : readIndex p.names key = .ok arc) (named : readName arc = .ok text)
    (found : Reads s.input (UScalar.cast .Usize slot) (some value))
    (shared : SharedCopy) (next : Value → Machine)
    (write : ∀ v, Machine.write { m with pc } dest v = .ok (next v))
    (tail : ∀ v, CopyKind value v → Run returns (run_next.answer.observed poll s p (next v) left) post) :
    Run (ValueCopyReturns value ∧ returns) (run_next.answer.observed poll s p m budget) post := by
  rw [run_next.answer.observed_next, step_input instruction]
  simp only [guard, advance, keyAt, named, host_copy s _ _ _ found, Std.bind_ok,
    Std.bind_assoc, Std.uncurry_apply_pair]
  have copy := cloneKind shared value
  constructor
  · intro result ran
    obtain ⟨v, copied, finished⟩ := NumberStorageProof.bind_returned ran
    simp only [write v, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at finished
    exact (tail v (copy.1 v copied)).1 result finished
  · rintro ⟨returnsCopy, returnsTail⟩
    obtain ⟨v, copied⟩ := copy.2 returnsCopy
    obtain ⟨out, ran⟩ := (tail v (copy.1 v copied)).2 returnsTail
    refine ⟨out, ?_⟩
    simp only [copied, write v, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ran]

private theorem compareAfterFirst (s : Evaluation) (span a b : Span) (o : OrderedComparison)
    (j k : Usize) (x y : Key) (sx : Str) (first : Value)
    (poll : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName x = .ok sx)
    (found : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 j)) (some first))
    (shared : SharedCopy) {returns : Prop} {post : Outcome Value × Evaluation → Prop}
    (tail : ∀ v, CopyKind first v →
      Run returns
        (run_next.answer.observed (fun _ => Polls.fixed) s
          (orderedProgram span a b (token o) (label o) (.input j x) (.input k y))
          (registersAt 1#u32 [.Null, v, .Null] (by simp; scalar_tac)) ⟨999999#usize⟩) post) :
    Run (ValueCopyReturns first ∧ returns)
      (evaluate.answer.observed (fun _ => Polls.fixed) s
        (orderedProgram span a b (token o) (label o) (.input j x) (.input k y))) post := by
  let p := orderedProgram span a b (token o) (label o) (.input j x) (.input k y)
  let m := registersAt 0#u32 [.Null, .Null, .Null] (by simp; scalar_tac)
  let site : Site := ⟨a, .Static (toStr "evaluate")⟩
  rw [start_run_result (show Machine.new p (.new _) = .ok m from new_registers p rfl) initial_budget]
  exact inputByKind (site := site) (key := 0#u32) (dest := 1#u32)
    (by constructor <;> apply vector_index <;> rfl)
    (guard_active site p poll (budget_debit 1000000#usize 999999#usize (by scalar_tac))) rfl
    (vector_index rfl) named found shared _ (fun v => put_register v rfl rfl) tail

private theorem missingComparisonRight (s : Evaluation) (span a b : Span) (o : OrderedComparison)
    (j k : Usize) (x y : Key) (sx sy : Str) (first : Value)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (left : Reads s.input j (some first)) (right : Reads s.input k none)
    (leftName : readName x = .ok sx) (rightName : readName y = .ok sy)
    (fitL : SlotFits j) (fitR : SlotFits k) (share : SharedCopy) (text : PowerDiagnostics.Text) :
    Run (ValueCopyReturns first)
      (evaluate.answer.observed (fun _ => Polls.fixed) s
        (orderedProgram span a b (token o) (label o) (.input j x) (.input k y)))
      (· = (.Err (.SemanticStop (missing b sy)), s)) := by
  have firstFound := (slot_roundtrip j fitL).symm ▸ left
  have secondAbsent := (slot_roundtrip k fitR).symm ▸ right
  refine run_returns (compareAfterFirst s span a b o j k x y sx first active leftName firstFound share
    (returns := True) ?_) (fun h => ⟨h, trivial⟩)
  intro copied _
  let p := orderedProgram span a b (token o) (label o) (.input j x) (.input k y)
  let site : Site := ⟨b, .Static (toStr "evaluate")⟩
  exact run_of_eq (input_failed (site := site) (dest := 2#u32) (key := 1#u32)
    (by constructor <;> apply vector_index <;> rfl)
    (guard_active site p active (budget_debit 999999#usize 999998#usize (by scalar_tac)))
    rfl (vector_index rfl) rightName secondAbsent text)

private theorem comparedByKind (s : Evaluation) (span a b : Span) (o : OrderedComparison)
    (j k : Usize) (x y : Key) (sx sy : Str) (first second : Value)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (left : Reads s.input j (some first)) (right : Reads s.input k (some second))
    (leftName : readName x = .ok sx) (rightName : readName y = .ok sy)
    (fitL : SlotFits j) (fitR : SlotFits k) (share : SharedCopy)
    (out : Outcome Value)
    (dispatch : ∀ v w, CopyKind first v → CopyKind second w →
      operate_binary s span (token o) v w = .ok (out, s)) :
    Run (ValueCopyReturns first ∧ ValueCopyReturns second)
      (evaluate.answer.observed (fun _ => Polls.fixed) s
        (orderedProgram span a b (token o) (label o) (.input j x) (.input k y)))
      (· = (out, s)) := by
  let p := orderedProgram span a b (token o) (label o) (.input j x) (.input k y)
  have firstFound := (slot_roundtrip j fitL).symm ▸ left
  have secondFound := (slot_roundtrip k fitR).symm ▸ right
  apply compareAfterFirst s span a b o j k x y sx first active leftName firstFound share
  intro v relatedL
  let site : Site := ⟨b, .Static (toStr "evaluate")⟩
  refine run_returns (inputByKind (site := site) (dest := 2#u32) (key := 1#u32)
    (by constructor <;> apply vector_index <;> rfl)
    (guard_active site p active (budget_debit 999999#usize 999998#usize (by scalar_tac))) rfl
    (vector_index rfl) rightName secondFound share (fun w => registersAt 2#u32 [.Null, v, w] (by simp; scalar_tac))
    (fun w => put_register w rfl rfl) (returns := True) ?_) (fun h => ⟨h, trivial⟩)
  intro w relatedR
  let location : Site := ⟨span, .Static (label o)⟩
  let start := registersAt 2#u32 [.Null, v, w] (by simp; scalar_tac)
  let middle := registersAt 3#u32 [.Null, .Null, w] (by simp; scalar_tac)
  let cleared := registersAt 3#u32 [.Null, .Null, .Null] (by simp; scalar_tac)
  have atInstruction : Loaded p start (.Binary (token o) 0#u32 (.Temp 1#u32) (.Temp 2#u32)) location := by
    constructor <;> apply vector_index <;> rfl
  have admitted := guard_active location p active (budget_debit 999998#usize 999997#usize (by scalar_tac))
  have readL : Machine.read {start with pc := 3#u32} p (.Temp 1#u32) = .ok (v, middle) :=
    read_register _ rfl rfl
  have readR : Machine.read middle p (.Temp 2#u32) = .ok (w, cleared) :=
    read_register _ rfl rfl
  have result := dispatch v w relatedL relatedR
  apply run_of_eq
  cases out with
  | Err failure =>
    exact binary_failed atInstruction admitted rfl readL readR result
  | Ok value =>
    let saved := registersAt 3#u32 [value, .Null, .Null] (by simp; scalar_tac)
    have put : Machine.write cleared 0#u32 value = .ok saved := put_register _ rfl rfl
    rw [binary_applied atInstruction admitted rfl readL readR result put]
    exact finish_instruction (site := location) (pc := 4#u32)
      (by constructor <;> apply vector_index <;> rfl) rfl
      (take_register (ys := [.Null, .Null, .Null]) (next := by simp; scalar_tac) rfl rfl)

def valueReturns : Value → Prop
  | .Number n => RestatementView.NumberCloneReturns n
  | _ => True

def returnedAnswers (returns : Prop) (p : Program) (arg : ProgramExtract.environment.PreparedInput)
    (claim : ProgramProof.Returned → ProgramProof.Projected → Prop) : Prop :=
  let out := Program.evaluate_prepared p arg
  let short := Program.evaluate_prepared_value p arg
  (∀ a b, out = .ok a → short = .ok b → claim (.ok a) (.ok b)) ∧
  (returns → ∃ a, out = .ok a) ∧ (returns → ∃ b, short = .ok b)

def Returns {T I : Type} (it : InputIt T I) (env : Environment) (input : T)
    (rows : Arguments) (p : Program) (sx sy : Str) (o : OrderedComparison)
    (a b : Span) : Prop :=
    (RestatementView.WideReads ∨ ∀ key n, (key, Value.Number n) ∈ supplied rows →
      RestatementView.IsNarrow n) →
    ∃ arg, Environment.prepare_input it env input = .ok (.Ok arg) ∧
      (∀ a b : Number, (rawBytes sx, .Number a) ∈ supplied rows →
        (rawBytes sy, .Number b) ∈ supplied rows →
        (RestatementView.WideReads ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
        (RestatementView.WideCopyValue ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
        ∃ x y, toStored (RestatementView.stored a).1 x ∧ toStored (RestatementView.stored b).1 y ∧
          let truth := compareExact (NumericDispatch.op o) x y
          returnedAnswers (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b) p arg
            (exactly (.truth truth))) ∧
      (¬ Provided rows sx →
        Answers p (some arg) (faults (toStr "UNKNOWN_NAME") sx none a)) ∧
      ((rawBytes sx, .Null) ∈ supplied rows → ¬ Provided rows sy →
        Answers p (some arg) (faults (toStr "UNKNOWN_NAME") sy none b)) ∧
      (∀ a : Number, (rawBytes sx, .Number a) ∈ supplied rows → ¬ Provided rows sy →
        returnedAnswers (RestatementView.NumberCloneReturns a) p arg (faults (toStr "UNKNOWN_NAME") sy none b)) ∧
      (∀ a b : Value, (rawBytes sx, a) ∈ supplied rows → (rawBytes sy, b) ∈ supplied rows →
        ((a = .Null ∧ Ranked b ∨ Ranked a ∧ b = .Null) →
          returnedAnswers (valueReturns a ∧ valueReturns b) p arg (exactly .null)) ∧
        (a = .Null → b = .Null → Answers p (some arg) (exactly (bothNull o))) ∧
        (Mismatch a b →
          returnedAnswers (valueReturns a ∧ valueReturns b) p arg (faults (toStr "TYPE_MISMATCH") (label o) none p.program.origin.span)))

set_option linter.unusedVariables false in
def Checks.fromTokens : Prop :=
  ProgramProof.SlotsTake →
  ∀ (txt : PowerDiagnostics.Text) (share : SharedCopy)
    (calls : LibraryCalls) (defaults : Defaults) (maps : MapLibrary) (memory : SharedInput)
    (utf : Bytes) (lexer : NumericLexer.Library) (storage : Storage)
    (lookup : TokenCursor.Lookup) (pop : Pops)
    {T I : Type} (it : InputIt T I) {env : Environment} (ctx : Lookup env)
    (shapes : ShapeTable ctx) (shared : NamesShared ctx.view)
    (capacity : ctx.names.val.length ≤ U32.max)
    {s sx sy : Str} (o : OrderedComparison) (valid : NumericLexer.Valid s.val) (size : Within s)
    (left : valid_declaration_name sx = .ok true) (right : valid_declaration_name sy = .ok true)
    (listedX : Listed ctx.view ctx.names sx) (listedY : Listed ctx.view ctx.names sy)
    {table : CompileTokens} (scan : LexerExtract.scan s = .ok (.Ok table))
    {a sep b eof : Span} (_first : Fits a) (_middle : Fits sep) (_second : Fits b)
    (tokens : Tokens table ⟨.Word sx, a⟩ o sep ⟨.Word sy, b⟩ eof)
    {input : T} {cur last : I} {rows : Arguments}
    (feed : Feed it input cur rows) (stop : it.iteratorInst.next cur = .ok (none, last))
    (distinct : (names rows).Nodup) (accepted : ∀ row ∈ rows, Valid ctx shapes row),
    ∃ p, compile env s = .ok (.Ok p) ∧ read_source p = .ok s ∧
      p.program.origin.span = { a with «end» := b.end } ∧ Returns it env input rows p sx sy o a b

private theorem valueReturns_eq (v : Value) : valueReturns v = ValueCopyReturns v := by
  cases v <;> first | rfl | (rename_i n; cases n <;> rfl)

private theorem answersReturning {returns : Prop} {p : Program} {arg : ProgramExtract.environment.PreparedInput}
    {reply : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure}
    {value : core.result.Result Value ProgramExtract.outcome.ValueEvaluationError}
    {claim : ProgramProof.Returned → ProgramProof.Projected → Prop}
    (full : Run returns (Program.evaluate_prepared p arg) (· = reply))
    (short : Run returns (Program.evaluate_prepared_value p arg) (· = value))
    (holds : claim (.ok reply) (.ok value)) :
    returnedAnswers returns p arg claim := by
  exact ⟨fun a b ha hb => full.1 a ha ▸ short.1 b hb ▸ holds, full.2, short.2⟩

private theorem exactlyAnswers {returns : Prop} {p : Program} {arg : ProgramExtract.environment.PreparedInput}
    (v : Verdict) (h : Answers p (some arg) (exactlyReturning returns v)) :
    returnedAnswers returns p arg (exactly v) := by
  cases v <;> exact answersReturning
    ⟨fun a ha => Result.ok_injective (h.1.1 a ha), h.1.2⟩
    ⟨fun b hb => Result.ok_injective (h.2.1 b hb), h.2.2⟩ ⟨rfl, rfl⟩

private theorem faultAnswers {returns : Prop} {p : Program} {arg : ProgramExtract.environment.PreparedInput}
    {code op : Str} {id : ProgramProof.Label} {span : Span}
    (h : Answers p (some arg) (faultsReturning returns code op id span)) :
    returnedAnswers returns p arg (faults code op id span) := by
  obtain ⟨d, fields, full, short⟩ := h
  exact answersReturning full short ⟨d, fields, rfl, rfl⟩

private theorem ranked_copy {a b : Value} (copied : CopyKind a b) (rank : Ranked a) : Ranked b := by
  cases a with
  | Number n => obtain ⟨_, rfl⟩ := copied; trivial
  | _ => exact copied.symm ▸ rank

private theorem mismatch_copy {a b x y : Value} (first : CopyKind a x) (second : CopyKind b y)
    (bad : Mismatch a b) : Mismatch x y := by
  cases a <;> cases b <;>
    first
    | exact bad.elim
    | obtain ⟨_, rfl⟩ := first
      change y = _ at second
      subst y
      exact bad
    | obtain ⟨_, rfl⟩ := second
      change x = _ at first
      subst x
      exact bad

private theorem storedWitness (n : Number) :
    ∃ x, toStored (stored n).1 x := by
  let d := (stored n).1
  refine ⟨⟨feelite.Feelite.NumberCompareTarget.coefficientValue d.coefficient.val,
    d.exponent.val, d.negative, ?_, by scalar_tac⟩, rfl, rfl, rfl⟩
  exact BoundaryCommon.coefficient_lt d

private theorem matchesComparison (o : feelite.Feelite.ExactComparisonSpec.Operator) (a b : Number)
    {x y : feelite.Feelite.ExactComparisonSpec.Stored}
    (left : toStored (stored a).1 x) (right : toStored (stored b).1 y) :
    NumericDispatch.comparesStored o a b = compareExact o x y := by
  obtain ⟨cx, ex, nx⟩ := left
  obtain ⟨cy, ey, ny⟩ := right
  cases o <;>
    simp only [NumericDispatch.comparesStored, compareExact, feelite.Feelite.ExactComparisonSpec.numeratorAt,
      feelite.Feelite.ExactComparisonSpec.signedCoefficient, numeratorAt, cx, ex, nx, cy, ey, ny] <;> rfl

theorem fromTokens : Checks.fromTokens := by
  intro take txt share calls defaults maps memory utf lexer storage lookup pop T I it env ctx shapes shared
     capacity s sx sy o valid size left right listedX listedY table scan a sep b eof first middle second
     tokens input cur last rows feed stop distinct accepted
  obtain ⟨p, j, k, x, y, slotX, slotY, readX, readY, run, bound, source, code, compiled, i, id, _⟩ :=
    declared_program share memory.clone utf lexer storage lookup pop ctx shapes shared
      o valid size left right listedX listedY scan tokens
  have span : p.program.origin.span = { a with «end» := b.end } := by rw [code]; rfl
  refine ⟨p, run, source, span, ?_⟩
  intro allReads
  obtain ⟨arg, slots, prepared, loaded, agrees⟩ := build maps memory feed stop distinct accepted
  have same : matchesEnv env ⟨env, slots⟩ = .ok true := memory.same env.identity
  have ready : Admitted p (some arg) (some slots) := .present bound loaded same
  obtain ⟨getX, emptyX⟩ := agrees slotX
  obtain ⟨getY, emptyY⟩ := agrees slotY
  have fitL := DeclaredName.selected_slot_fits ctx slotX capacity
  have fitR := DeclaredName.selected_slot_fits ctx slotY capacity
  let e := branch (host a j x) o (host b k y)
  have origin : e.span = p.program.origin.span := span.symm
  obtain ⟨evalCtx, made, _, active⟩ := ProgramProof.fresh defaults.1 defaults.2.1 defaults.2.2
  have opName : p.program.origin.operation.text p.program = .ok (label o) := by rw [code]; rfl
  have finish {v : Verdict} {returns : Prop}
      (evaluate : ∀ n, let state := {ProgramProof.start i evalCtx n with input := some slots}
        Run returns (LinearOrderingExtract.eval.source_eval.evaluate.answer.observed (fun _ => Polls.fixed)
          state p.program) (· = (v.inside, state))) :
      Answers p (some arg) (exactlyReturning returns (v.stamp i.source.source_id)) := by
    apply answers_run take i ready made (fun _ _ => ⟨label o, opName⟩)
    intro n
    exact ⟨fun r h => ⟨_, (evaluate n).1 r h⟩, (evaluate n).2⟩
  refine ⟨arg, prepared, ?_, ?_, ?_, ?_, ?_⟩
  · intro xnum ynum hx hy reads copy
    obtain ⟨sxv, xval⟩ := storedWitness xnum
    obtain ⟨syv, yval⟩ := storedWitness ynum
    have cx : ValueCopyContent (.Number xnum) := by
      cases xnum with
      | Narrow _ => trivial
      | Wide _ => exact copy.resolve_right (fun h => h.1)
    have cy : ValueCopyContent (.Number ynum) := by
      cases ynum with
      | Narrow _ => trivial
      | Wide _ => exact copy.resolve_right (fun h => h.2)
    have answer := host_pair take share txt calls defaults p i e (host a j x) (host b k y) o xnum ynum
      arg env ⟨env, slots⟩ j k x y sx sy bound loaded same compiled rfl rfl rfl readX readY fitL fitR
      ((getX _).mpr hx) ((getY _).mpr hy) reads.symm cx cy
    rw [matchesComparison _ _ _ xval yval] at answer
    exact ⟨_, _, xval, yval, exactlyAnswers _ (by simpa only [← valueReturns_eq, valueReturns] using answer)⟩
  · intro absent
    have answer := absent_left take txt defaults i ready ⟨a, .Static (toStr "evaluate")⟩
      (dest := 1#u32) (keyIndex := 0#u32) fitL (by rw [code]; exact vector_index rfl)
      (by rw [code]; exact vector_index rfl) (by rw [code]; exact vector_index rfl) readX (emptyX.mpr absent)
    simpa only [id] using answer
  · intro hx absent
    have answer := null_absent take share txt defaults p i e (host a j x) (host b k y) o arg slots
      j k x y sx sy compiled rfl ready rfl rfl readX readY fitL fitR ((getX _).mpr hx) (emptyY.mpr absent)
    have hostSpan : (host b k y).span = b := rfl
    simpa only [id, hostSpan] using answer
  · intro n hx absent
    let diag := missing b sy
    have answer := finish (v := .problem diag) (returns := ValueCopyReturns (.Number n)) (by
      intro units
      rw [code]
      exact missingComparisonRight _ _ _ _ o j k x y sx sy (.Number n) active
        ((getX _).mpr hx) (emptyY.mpr absent) readX readY fitL fitR share txt)
    have fault : Answers p (some arg) (faultsReturning (ValueCopyReturns (.Number n))
        (toStr "UNKNOWN_NAME") sy i.source.source_id b) :=
      ⟨ProgramProof.mark i.source.source_id diag, ProgramProof.Reports.of_borrowed rfl,
        ⟨fun z hz => Result.ok_injective (answer.1.1 z hz), answer.1.2⟩,
        ⟨fun z hz => Result.ok_injective (answer.2.1 z hz), answer.2.2⟩⟩
    simpa only [id, ← valueReturns_eq, valueReturns] using faultAnswers fault
  · intro lhs rhs hx hy
    have perform {v : Verdict}
        (inv : ∀ a' b', CopyKind lhs a' → CopyKind rhs b' → Pair e.span o a' b' v)
        (domain : ∀ a' b', CopyKind lhs a' → CopyKind rhs b' → ComparisonReads a' b') :
        Answers p (some arg) (exactlyReturning (valueReturns lhs ∧ valueReturns rhs)
          (v.stamp i.source.source_id)) := by
      rw [valueReturns_eq, valueReturns_eq]
      apply finish
      intro units
      rw [code]
      exact comparedByKind {ProgramProof.start i evalCtx units with input := some slots}
        e.span a b o j k x y sx sy lhs rhs active
        ((getX _).mpr hx) ((getY _).mpr hy) readX readY fitL fitR share v.inside
        (fun a' b' ca cb => OrderingEvaluation.dispatch calls txt _ (inv a' b' ca cb) (domain a' b' ca cb))
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨rfl, rank⟩ | ⟨rank, rfl⟩)
      · exact exactlyAnswers .null (perform (v := .null)
          (fun a' b' ha hb => by
            change a' = .Null at ha
            subst a'
            exact Pair.left b' (ranked_copy hb rank))
          (fun a' b' ha hb => by change a' = .Null at ha; subst a'; trivial))
      · exact exactlyAnswers .null (perform (v := .null)
          (fun a' b' ha hb => by
            change b' = .Null at hb
            subst b'
            exact Pair.right a' (ranked_copy ha rank))
          (fun a' b' ha hb => by change b' = .Null at hb; subst b'; cases a' <;> trivial))
    · rintro rfl rfl
      have answer := perform (fun a' b' ha hb => by
        change a' = .Null at ha
        change b' = .Null at hb
        subst a'
        subst b'
        exact Pair.nulls) (fun a' b' ha hb => by
          change a' = .Null at ha
          subst a'
          trivial)
      cases o <;> exact ⟨by obtain ⟨v,h⟩ := answer.1.2 ⟨trivial,trivial⟩; exact h.trans (answer.1.1 v h),
        by obtain ⟨v,h⟩ := answer.2.2 ⟨trivial,trivial⟩; exact h.trans (answer.2.1 v h)⟩
    · intro bad
      let diag : Diagnostic := ⟨e.span, .Borrowed (toStr "TYPE_MISMATCH"), label o,
        toStr "ordering is defined only for matching ordered types", none, toStr ""⟩
      have answer := perform (v := .problem diag)
        (fun a' b' ha hb => Pair.mismatch a' b' (mismatch_copy ha hb bad))
        (fun a' b' ha hb => by
          have bad' := mismatch_copy ha hb bad
          cases a' <;> cases b' <;> first | exact True.intro | exact bad'.elim)
      have failed : Answers p (some arg) (faultsReturning (valueReturns lhs ∧ valueReturns rhs)
          (toStr "TYPE_MISMATCH") (label o) i.source.source_id e.span) :=
        ⟨ProgramProof.mark i.source.source_id diag, ProgramProof.Reports.of_borrowed rfl,
          ⟨fun z hz => Result.ok_injective (answer.1.1 z hz), answer.1.2⟩,
          ⟨fun z hz => Result.ok_injective (answer.2.1 z hz), answer.2.2⟩⟩
      simpa only [origin, id] using faultAnswers failed

end
end Feelite.ComparisonCompile

#print axioms Feelite.ComparisonCompile.fromTokens
