import ArithmeticObservations

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open OutcomeCall.syntax.ast (Expr)
open OperandCall.syntax.ast (Op)
open OperandCall.value (Value)
open feelite.number (Number)
open LinearArithmeticExtract.eval.linear (Lower Operand Instr Site)

noncomputable section

def reserveAt (s : Lower) (destination : Option U32) : Result (U32 × U32 × U32) := do
  let dest := destination.getD s.next
  let endReg ← dest + 1#u32
  let next := core.cmp.impls.OrdU32.max s.next endReg
  .ok (dest, next, core.cmp.impls.OrdU32.max s.registers next)

def emitAt (s : Lower) (site : Site) (instruction : Instr) : Result Lower := do
  let (_, next) ← Lower.emit_at s site instruction
  .ok next

def placeAt (s : Lower) (e : Expr) (destination : Option U32) (operand : Operand) : Result Lower :=
  match destination with
  | none => .ok s
  | some dest => emitAt s ⟨e.span, .Static (toStr "evaluate")⟩ (.Copy dest operand)

theorem withReserve {T : Type} (s : Lower) (destination : Option U32)
    (rest : U32 → U32 → U32 → Result T) :
    (do let (dest, next, registers) ← reserveAt s destination; rest dest next registers) =
    (do
      let dest ← lift (core.option.Option.unwrap_or destination s.next)
      let endReg ← dest + 1#u32
      let next ← lift (core.cmp.impls.OrdU32.max s.next endReg)
      let registers ← lift (core.cmp.impls.OrdU32.max s.registers next)
      rest dest next registers) := by
  cases destination <;> simp [reserveAt, core.option.Option.unwrap_or, lift] <;>
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]

theorem place_eq (s : Lower) (e : Expr) (destination : Option U32)
    (operand : Operand) (n : Number) (kind : e.kind = .Number n) :
    Lower.place_leaf s e destination operand =
      (do let t ← placeAt s e destination operand; .ok (operand, t)) := by
  cases destination with
  | none => simp [placeAt, Lower.place_leaf]
  | some dest =>
    simp [placeAt, emitAt, Lower.place_leaf, Lower.emit, Lower.operation, kind,
      Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc]
    congr 1
    funext step
    rcases step with ⟨_, _⟩
    simp [Std.uncurry_apply_pair, Std.bind_ok]

theorem operand_eq (s : Lower) (e : Expr) :
    Lower.operand s e = Lower.lower_expr s e e.kind none := by rw [Lower.operand]

inductive Lowered : Expr → Option U32 → Lower → Operand → Lower → Prop where
  | number {e : Expr} {n copied : Number} {s t : Lower} {dest next registers index : U32}
      {destination : Option U32} {constants : alloc.vec.Vec Value}
      (kind : e.kind = .Number n)
      (alloc : reserveAt s destination = .ok (dest, next, registers))
      (clone : LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone n = .ok copied)
      (constant : LinearArithmeticExtract.eval.linear.append s.program.constants (.Number copied) =
        .ok (index, constants))
      (leaf : placeAt { s with registers, program := { s.program with constants } }
          e destination (.Constant index) = .ok t) :
      Lowered e destination s (.Constant index) t
  | negate {e a : Expr} {s t u v : Lower} {dest next registers pc : U32}
      {destination : Option U32} {operand : Operand}
      (kind : e.kind = .Negate a)
      (alloc : reserveAt s destination = .ok (dest, next, registers))
      (child : Lowered a none { s with next, registers } operand t)
      (emit : Lower.emit_at t ⟨e.span, .Static (toStr "-")⟩ (.Negate dest operand) = .ok (pc, u))
      (endReg : Lower.finish_expr u s.next dest = .ok (.Temp dest, v)) :
      Lowered e destination s (.Temp dest) v
  | binary {e a b : Expr} {op : Op} {opName : Str} {s t u v w : Lower}
      {dest next registers pc : U32} {destination : Option U32} {left right : Operand}
      (kind : e.kind = .Binary op a b)
      (alloc : reserveAt s destination = .ok (dest, next, registers))
      (lhs : Lowered a none { s with next, registers } left t)
      (rhs : Lowered b none t right u)
      (spelling : op.text = .ok opName)
      (emit : Lower.emit_at u ⟨e.span, .Static opName⟩ (.Binary op dest left right) = .ok (pc, v))
      (endReg : Lower.finish_expr v s.next dest = .ok (.Temp dest, w)) :
      Lowered e destination s (.Temp dest) w

theorem lowering {e : Expr} {destination : Option U32} {s t : Lower} {out : Operand}
    (plan : Lowered e destination s out t) : Lower.lower_expr s e e.kind destination = .ok (out, t) := by
  induction plan with
  | @number e n copied s t dest next registers index destination constants kind alloc clone constant leaf =>
    rw [Lower.lower_expr, ← withReserve, alloc]
    simp only [bind_tc_ok, kind, clone, Std.bind_ok, Lower.place_constant, Lower.constant,
      constant, Std.uncurry_apply_pair, place_eq _ _ _ _ _ kind, leaf]
  | @negate e a s t u v dest next registers pc destination operand kind alloc child emit endReg ih =>
    rw [Lower.lower_expr, ← withReserve, alloc]
    simp only [bind_tc_ok, kind, operand_eq, ih, Std.bind_ok, Std.uncurry_apply_pair]
    have output : (do
      let (_, next) ← Lower.emit t e (.Negate dest operand)
      Lower.finish_expr next s.next dest) = .ok (.Temp dest, v) := by
      have emitted : Lower.emit t e (.Negate dest operand) =
          Lower.emit_at t ⟨e.span, .Static (toStr "-")⟩ (.Negate dest operand) := by
        simp [Lower.emit, Lower.operation, kind, Std.bind_ok, Std.uncurry_apply_pair]
      rw [emitted, emit]
      simpa only [bind_tc_ok] using endReg
    exact output
  | @binary e a b op opName s t u v w dest next registers pc destination left right
      kind alloc lhs rhs spelling emit endReg ihLeft ihRight =>
    rw [Lower.lower_expr, ← withReserve, alloc]
    simp only [bind_tc_ok, kind, operand_eq, ihLeft, ihRight, Std.bind_ok, Std.uncurry_apply_pair]
    have output : (do
      let (_, next) ← Lower.emit u e (.Binary op dest left right)
      Lower.finish_expr next s.next dest) = .ok (.Temp dest, w) := by
      have emitted : Lower.emit u e (.Binary op dest left right) =
          Lower.emit_at u ⟨e.span, .Static opName⟩ (.Binary op dest left right) := by
        simp [Lower.emit, Lower.operation, kind, spelling, Std.bind_ok, Std.uncurry_apply_pair]
      rw [emitted, emit]
      simpa only [bind_tc_ok] using endReg
    exact output

theorem emit_delta {s t : Lower} {site : Site} {instruction : Instr} {pc : U32}
    (emit : Lower.emit_at s site instruction = .ok (pc, t)) :
    t.program.code.val = s.program.code.val ++ [instruction] ∧
    t.program.sites.val = s.program.sites.val ++ [site] ∧
    t.program.constants = s.program.constants := by
  unfold Lower.emit_at LinearArithmeticExtract.eval.linear.append at emit
  unfold alloc.vec.Vec.push at emit
  dsimp only at emit
  split at emit
  next siteRoom =>
    simp only [Std.bind_ok] at emit
    unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at emit
    split at emit
    next indexRoom =>
      simp only [core.result.Result.expect, Std.bind_ok] at emit
      split at emit
      next codeRoom =>
        simp only [Std.bind_ok, Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at emit
        rw [← emit.2]
        simp only [alloc.vec.Vec.from_val, List.concat_eq_append, and_self]
      next bad => simp at emit
    next bad => simp [core.result.Result.expect] at emit
  next bad => simp at emit

theorem finish_delta {s t : Lower} {mark dest : U32} {out : Operand}
    (finished : Lower.finish_expr s mark dest = .ok (out, t)) :
    t.program = s.program := by
  unfold Lower.finish_expr at finished
  cases h : (dest + 1#u32 : Result U32) using Result.cases with
  | ret next =>
    rw [h] at finished
    simp only [Std.bind_ok, lift, Result.ok.injEq, Prod.mk.injEq] at finished
    rw [← finished.2]
  | vis e k =>
    rw [h] at finished
    simp at finished
  | div =>
    rw [h] at finished
    simp at finished

inductive Order : Expr → Option U32 → Operand → List (Instr × Site) → Prop where
  | number {e : Expr} {n : Number} {idx : U32} (kind : e.kind = .Number n) :
      Order e none (.Constant idx) []
  | copy {e : Expr} {n : Number} {idx dest : U32} (kind : e.kind = .Number n) :
      Order e (some dest) (.Constant idx) [(.Copy dest (.Constant idx), ⟨e.span, .Static (toStr "evaluate")⟩)]
  | negate {e a : Expr} {dest : U32} {destination : Option U32} {operand : Operand}
      {code : List (Instr × Site)} (kind : e.kind = .Negate a)
      (child : Order a none operand code) :
      Order e destination (.Temp dest) (code ++ [(.Negate dest operand, ⟨e.span, .Static (toStr "-")⟩)])
  | binary {e a b : Expr} {op : Op} {opName : Str} {dest : U32} {destination : Option U32}
      {left right : Operand} {lhs rhs : List (Instr × Site)} (kind : e.kind = .Binary op a b)
      (aOrder : Order a none left lhs) (bOrder : Order b none right rhs) (spelling : op.text = .ok opName) :
      Order e destination (.Temp dest) (lhs ++ rhs ++ [(.Binary op dest left right, ⟨e.span, .Static opName⟩)])

theorem instruction_order {e : Expr} {destination : Option U32} {s t : Lower} {out : Operand}
    (plan : Lowered e destination s out t) :
    ∃ code, Order e destination out code ∧ t.program.code.val = s.program.code.val ++ code.map Prod.fst ∧
      t.program.sites.val = s.program.sites.val ++ code.map Prod.snd := by
  induction plan with
  | @number e n copied s t dest next registers idx destination constants kind alloc clone constant leaf =>
    cases destination with
    | none =>
      have eq := Result.ok_injective leaf
      subst t
      exact ⟨[], .number kind, by simp, by simp⟩
    | some dest =>
      unfold placeAt emitAt at leaf
      let base := { s with registers, program := { s.program with constants } }
      let site : Site := ⟨e.span, .Static (toStr "evaluate")⟩
      let instruction : Instr := .Copy dest (.Constant idx)
      change (do let (_, next) ← Lower.emit_at base site instruction; .ok next) = .ok t at leaf
      cases h : Lower.emit_at base site instruction using Result.cases with
      | ret pair =>
        rw [h] at leaf
        rcases pair with ⟨pc, next⟩
        simp only [bind_tc_ok, Result.ok.injEq] at leaf
        subst t
        obtain ⟨code, sites, _⟩ := emit_delta h
        exact ⟨_, .copy kind, code, sites⟩
      | vis eff k =>
        rw [h] at leaf
        simp at leaf
      | div =>
        rw [h] at leaf
        simp at leaf
  | negate kind alloc child emit finished ih =>
    obtain ⟨code, order, codeEq, siteEq⟩ := ih
    obtain ⟨codeAfter, sitesAfter, _⟩ := emit_delta emit
    rw [finish_delta finished, codeAfter, sitesAfter, codeEq, siteEq]
    exact ⟨_, .negate kind order, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  | binary kind alloc left right spelling emit finished ihLeft ihRight =>
    obtain ⟨lhs, leftOrder, codeLeft, sitesLeft⟩ := ihLeft
    obtain ⟨rhs, rightOrder, codeRight, sitesRight⟩ := ihRight
    obtain ⟨codeAfter, sitesAfter, _⟩ := emit_delta emit
    rw [finish_delta finished, codeAfter, sitesAfter, codeRight, sitesRight, codeLeft, sitesLeft]
    exact ⟨_, .binary kind leftOrder rightOrder spelling, by simp [List.append_assoc], by simp [List.append_assoc]⟩

def initial (e : Expr) (op : LinearArithmeticExtract.eval.linear.Operation) : Lower :=
  {
    program := {
      code := alloc.vec.Vec.new _
      sites := alloc.vec.Vec.new _
      constants := alloc.vec.Vec.new _
      names := alloc.vec.Vec.new _
      keys := alloc.vec.Vec.new _
      contexts := alloc.vec.Vec.new _
      calls := alloc.vec.Vec.new _
      functions := alloc.vec.Vec.new _
      indexes := alloc.vec.Vec.new _
      row_names := alloc.vec.Vec.new _
      filters := alloc.vec.Vec.new _
      iterations := alloc.vec.Vec.new _
      registers := 0#u32
      origin := ⟨e.span, op⟩
    }
    brackets := (alloc.vec.Vec.new _).deref
    scopes := alloc.vec.Vec.new _
    bodies := alloc.vec.Vec.new _
    next := 0#u32
    registers := 0#u32
  }

def start (e : Expr) (op : LinearArithmeticExtract.eval.linear.Operation) : Lower :=
  { initial e op with next := 1#u32, registers := 1#u32 }

private theorem empty_bodies (program : LinearArithmeticExtract.eval.linear.LinearProgram) (registers : U32) :
    (do
      let iter ← alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32))
      let (body, _) ← alloc.vec.into_iter.IteratorIntoIter.next iter
      match body with
      | none => .ok { program with registers }
      | some _ => .fail .panic) = .ok { program with registers } := by
  let iter : alloc.vec.into_iter.IntoIter (Expr × U32 × U32) := alloc.vec.Vec.new _
  have iterates : alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new (Expr × U32 × U32)) = .ok iter := rfl
  have finished : alloc.vec.into_iter.IteratorIntoIter.next iter = .ok (none, iter) := rfl
  rw [iterates]
  simp only [bind_tc_ok, finished]

theorem lower_root {e : Expr} {op : LinearArithmeticExtract.eval.linear.Operation} {out : Operand}
    {s t : Lower} {pc : U32}
    (origin : Lower.operation (initial e (.Static (toStr ""))) e =
      .ok (op, initial e (.Static (toStr ""))))
    (plan : Lowered e (some 0#u32) (start e op) out s)
    (finish : Lower.emit s e (.Finish 0#u32) = .ok (pc, t))
    (complete : t.bodies = alloc.vec.Vec.new _) :
    LinearArithmeticExtract.eval.linear.LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ =
      .ok { t.program with registers := t.registers } := by
  have reserved : Lower.allocate (initial e op) 1#u32 = .ok (0#u32, start e op) := by
    simp [Lower.allocate, initial, start, lift, Std.bind_ok,
      show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 from rfl, core.cmp.impls.OrdU32.max]
  have lower := lowering plan
  have original : Expr.mk e.span e.kind e.height = e := by cases e; rfl
  simp only [LinearArithmeticExtract.eval.linear.LinearProgram.lower, original]
  change (do
    let (o, lower) ← Lower.operation (initial e (.Static (toStr ""))) e
    let (result, first) ← Lower.allocate { lower with program := { lower.program with origin :=
      { lower.program.origin with operation := o } } } 1#u32
    let last ← Lower.lower_into first e result
    let (_, finished) ← Lower.emit last e (.Finish result)
    let (v, _) ← LinearArithmeticExtract.core.mem.take
      (LinearArithmeticExtract.alloc.vec.Vec.Insts.CoreDefaultDefault (Expr × U32 × U32)) finished.bodies
    let iter ← alloc.vec.IntoIteratorVec.into_iter v
    let (body, _) ← alloc.vec.into_iter.IteratorIntoIter.next iter
    match body with
    | none => .ok { finished.program with registers := finished.registers }
    | some _ => .fail .panic) = _
  have setOrigin : { initial e (.Static (toStr "")) with program :=
      { (initial e (.Static (toStr ""))).program with origin :=
        { (initial e (.Static (toStr ""))).program.origin with operation := op } } } = initial e op := rfl
  simp only [origin, bind_tc_ok, Std.bind_ok, Std.uncurry_apply_pair, setOrigin, reserved, Lower.lower_into, lower,
    finish, complete, LinearArithmeticExtract.core.mem.take,
    LinearArithmeticExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact empty_bodies t.program t.registers

end
end Feelite.NestedArithmetic
