import ArithmeticWitness

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open OutcomeCall.syntax.ast (Expr)
open ExactOperators.Checks (symbol operatorName)
open LinearArithmeticExtract.eval.linear (Lower Instr Site Operand LinearProgram)

noncomputable section

theorem reserve_result {s : Lower} {destination : Option U32} {dest next size : U32}
    (reserved : reserveAt s destination = .ok (dest, next, size)) :
    dest = destination.getD s.next ∧
      next.val = max s.next.val (dest.val + 1) ∧ size.val = max s.registers.val next.val := by
  unfold reserveAt at reserved
  dsimp only at reserved
  cases h : (destination.getD s.next + 1#u32 : Result U32) using Result.cases with
  | ret limit =>
    have spec := UScalar.add_equiv (destination.getD s.next) 1#u32
    rw [h] at spec
    have bound : limit.val = (destination.getD s.next).val + 1 := spec.2.1
    rw [h] at reserved
    simp only [Std.bind_ok] at reserved
    have tags := Result.ok_injective reserved
    obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.injEq ..).mp tags
    simp [core.cmp.impls.OrdU32.max_val, bound]
  | vis f k => rw [h] at reserved; simp at reserved
  | div => rw [h] at reserved; simp at reserved

theorem emitted_state {s t : Lower} {site : Site} {instruction : Instr} {pc : U32}
    (emitted : Lower.emit_at s site instruction = .ok (pc, t)) :
    t.next = s.next ∧ t.registers = s.registers ∧ t.program.constants = s.program.constants := by
  unfold Lower.emit_at at emitted
  cases h : alloc.vec.Vec.push s.program.sites site using Result.cases with
  | ret sites =>
    rw [h, Std.bind_ok] at emitted
    cases hcode : LinearArithmeticExtract.eval.linear.append s.program.code instruction using Result.cases with
    | ret entry =>
      rcases entry with ⟨ix, code⟩
      rw [hcode, Std.bind_ok, Std.uncurry_apply_pair] at emitted
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective emitted)
      exact ⟨rfl, rfl, rfl⟩
    | vis f k => rw [hcode] at emitted; simp at emitted
    | div => rw [hcode] at emitted; simp at emitted
  | vis f k => rw [h] at emitted; simp at emitted
  | div => rw [h] at emitted; simp at emitted

theorem place_state {s t : Lower} {e : OutcomeCall.syntax.ast.Expr} {destination : Option U32}
    {out : Operand} (placed : placeAt s e destination out = .ok t) :
    t.next = s.next ∧ t.registers = s.registers ∧ t.program.constants = s.program.constants := by
  cases destination with
  | none => obtain rfl := Result.ok_injective placed; exact ⟨rfl, rfl, rfl⟩
  | some dest =>
    unfold placeAt emitAt at placed
    dsimp only at placed
    cases emit : Lower.emit_at s ⟨e.span, .Static (toStr "evaluate")⟩ (.Copy dest out) using Result.cases with
    | ret pair =>
      obtain ⟨pc, done⟩ := pair
      rw [emit] at placed
      simp only [Std.bind_ok, Std.uncurry_apply_pair, Result.ok.injEq] at placed
      subst t
      exact emitted_state emit
    | vis f k => rw [emit] at placed; simp at placed
    | div => rw [emit] at placed; simp at placed

private theorem finish_state {s t : Lower} {mark dest next : U32}
    (allocated : (dest + 1#u32 : Result U32) = .ok next)
    (finished : Lower.finish_expr s mark dest = .ok (.Temp dest, t)) :
    t.next = core.cmp.impls.OrdU32.max mark next ∧ t.registers = s.registers ∧
      t.program.constants = s.program.constants := by
  simp only [Lower.finish_expr, allocated, Std.bind_ok, lift, Result.ok.injEq, Prod.mk.injEq] at finished
  rw [← finished.2]
  exact ⟨rfl, rfl, rfl⟩

def OperandIn (out : Operand) (first next : U32) (destination : Option U32) : Prop :=
  match out with
  | .Constant _ => next = first
  | .Temp r => r = destination.getD first ∧ r.val < next.val
  | .Local _ | .Root _ => False

theorem register_allocation {e dest s out t} (plan : Lowered e dest s out t) :
    OperandIn out s.next t.next dest ∧ s.next.val ≤ t.next.val ∧
      s.registers.val ≤ t.registers.val ∧ t.next.val ≤ t.registers.val ∧
      (dest.getD s.next).val < t.registers.val := by
  induction plan with
  | @number e n copied s t dest next registers index destination constants kind alloc clone constant leaf =>
    obtain ⟨rfl, len, high⟩ := reserve_result alloc
    obtain ⟨nextSame, regSame, _⟩ := place_state leaf
    dsimp only at nextSame regSame
    refine ⟨nextSame, by rw [nextSame], ?_, ?_, ?_⟩
    · rw [regSame, high]
      exact Nat.le_max_left _ _
    · rw [nextSame, regSame, high, len]
      exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
    · rw [regSame, high, len]
      exact (Nat.lt_succ_self _).trans_le ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  | @negate e a s t u v dest next registers pc destination operand kind alloc child emit endReg ih =>
    obtain ⟨rfl, len, high⟩ := reserve_result alloc
    obtain ⟨_, regSame, _⟩ := emitted_state emit
    have fits : (destination.getD s.next).val < U32.max := by
      have bound : next.val ≤ U32.max := by scalar_tac
      omega
    obtain ⟨endReg', plus, endVal⟩ := increment (destination.getD s.next) fits
    obtain ⟨newNext, newRegs, _⟩ := finish_state plus endReg
    have childRegs := ih.2.2.1
    dsimp only at childRegs
    simp only [OperandIn, true_and, newNext, newRegs, regSame, core.cmp.impls.OrdU32.max_val]
    omega
  | @binary e a b op opName s t u v w dest next registers pc destination left right
      kind alloc lhs rhs spelling emit endReg ihl ihr =>
    obtain ⟨rfl, len, high⟩ := reserve_result alloc
    obtain ⟨_, regSame, _⟩ := emitted_state emit
    have fits : (destination.getD s.next).val < U32.max := by
      have bound : next.val ≤ U32.max := by scalar_tac
      omega
    obtain ⟨endReg', plus, endVal⟩ := increment (destination.getD s.next) fits
    obtain ⟨newNext, newRegs, _⟩ := finish_state plus endReg
    have leftRegs := ihl.2.2.1
    have rightRegs := ihr.2.2.1
    dsimp only at leftRegs
    simp only [OperandIn, true_and, newNext, newRegs, regSame, core.cmp.impls.OrdU32.max_val]
    omega

theorem sibling_temporaries {a b s t u left right}
    (lhs : Lowered a none s (.Temp left) t)
    (rhs : Lowered b none t (.Temp right) u) :
    left.val < right.val := by
  have leftLive := (register_allocation lhs).1.2
  have rightStart : right = t.next := (register_allocation rhs).1.1
  rw [rightStart]
  exact leftLive

theorem append_constants {table out : alloc.vec.Vec OperandCall.value.Value} {value index}
    (appended : LinearArithmeticExtract.eval.linear.append table value = .ok (index, out)) :
    index.val = table.val.length ∧ out.val = table.val ++ [value] := by
  unfold LinearArithmeticExtract.eval.linear.append at appended
  dsimp only at appended
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at appended
  split at appended
  next bound =>
    simp only [Std.bind_ok, core.result.Result.expect, alloc.vec.Vec.push] at appended
    split at appended
    next space =>
      simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at appended
      rw [← appended.1, ← appended.2]
      refine ⟨?_, by simp [alloc.vec.Vec.from_val, List.concat_eq_append]⟩
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
      simp
    next noSpace => simp at appended
  next noIndex => simp [core.result.Result.expect] at appended

theorem constants_prefix {e dest s out t} (plan : Lowered e dest s out t) :
    s.program.constants.val <+: t.program.constants.val := by
  induction plan with
  | number _ _ _ appended placed =>
    have delta := (append_constants appended).2
    have kept := (place_state placed).2.2
    rw [kept, delta]
    exact List.prefix_append _ _
  | @negate e a s t u v dest next registers pc destination operand _ _ _ emit finish ih =>
    have kept := (emitted_state emit).2.2
    unfold Lower.finish_expr at finish
    cases add : (dest + 1#u32 : Result U32) using Result.cases with
    | ret limit =>
      have retained := (finish_state add (by simpa only [Lower.finish_expr] using finish)).2.2
      rw [retained, kept]
      exact ih
    | vis _ _ => rw [add] at finish; simp at finish
    | div => rw [add] at finish; simp at finish
  | @binary e a b op opName s t u v w dest next registers pc destination left right _ _ _ _ _ emit finish ihl ihr =>
    have kept := (emitted_state emit).2.2
    unfold Lower.finish_expr at finish
    cases add : (dest + 1#u32 : Result U32) using Result.cases with
    | ret limit =>
      have retained := (finish_state add (by simpa only [Lower.finish_expr] using finish)).2.2
      rw [retained, kept]
      exact ihl.trans ihr
    | vis _ _ => rw [add] at finish; simp at finish
    | div => rw [add] at finish; simp at finish

def ReadsFrom (mark : U32) : Operand → Prop
  | .Constant _ => True
  | .Temp reg => mark.val ≤ reg.val
  | .Root _ | .Local _ => False

def AccessesFrom (mark : U32) (destination : Option U32) : Instr → Prop
  | .Copy dest value | .Negate dest value =>
    (mark.val ≤ dest.val ∨ destination = some dest) ∧ ReadsFrom mark value
  | .Binary _ dest lhs rhs =>
    (mark.val ≤ dest.val ∨ destination = some dest) ∧ ReadsFrom mark lhs ∧ ReadsFrom mark rhs
  | _ => False

theorem ReadsFrom.relax {a b : U32} (earlier : a.val ≤ b.val) {value : Operand}
    (uses : ReadsFrom b value) : ReadsFrom a value := by
  cases value with
  | Temp => exact earlier.trans uses
  | Constant => trivial
  | Root | Local => exact uses

private theorem AccessesFrom.relax {a b : U32} (earlier : a.val ≤ b.val) {destination : Option U32}
    {instruction : Instr} (uses : AccessesFrom b none instruction) :
    AccessesFrom a destination instruction := by
  cases instruction with
  | Copy | Negate =>
    simp only [AccessesFrom, reduceCtorEq, or_false] at uses ⊢
    exact ⟨.inl (earlier.trans uses.1), uses.2.relax earlier⟩
  | Binary =>
    simp only [AccessesFrom, reduceCtorEq, or_false] at uses ⊢
    exact ⟨.inl (earlier.trans uses.1), uses.2.1.relax earlier, uses.2.2.relax earlier⟩
  | _ => exact uses

theorem operand_from {e s out t} (plan : Lowered e none s out t) :
    ReadsFrom s.next out := by
  have live := (register_allocation plan).1
  cases out with
  | Constant => trivial
  | Temp => exact (congrArg UScalar.val live.1.symm).le
  | Local | Root => exact live.elim

theorem destination_access (s : Lower) (destination : Option U32) :
    s.next.val ≤ (destination.getD s.next).val ∨ destination = some (destination.getD s.next) := by
  cases destination
  · exact .inl (Nat.le_refl _)
  · exact .inr rfl

theorem postorder_access {e destination s out t} (plan : Lowered e destination s out t) :
    ∃ code, t.program.code.val = s.program.code.val ++ code ∧
      ∀ instruction ∈ code, AccessesFrom s.next destination instruction := by
  induction plan with
  | number kind alloc clone constant place =>
    obtain ⟨pairs, order, code, _⟩ := instruction_order (.number kind alloc clone constant place)
    refine ⟨pairs.map Prod.fst, code, ?_⟩
    intro instruction member
    cases order with
    | number => simp at member
    | copy =>
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at member
      subst instruction
      exact ⟨.inr rfl, trivial⟩
  | @negate e a s t u v dest next registers pc destination operand kind alloc child emit finish ih =>
    obtain ⟨rfl, allocated, _⟩ := reserve_result alloc
    obtain ⟨code, equation, uses⟩ := ih
    obtain ⟨appended, _, _⟩ := emit_delta emit
    refine ⟨code ++ [.Negate (destination.getD s.next) operand], ?_, ?_⟩
    · rw [finish_delta finish, appended, equation, List.append_assoc]
    · have mark : s.next.val ≤ next.val := by rw [allocated]; exact Nat.le_max_left _ _
      intro instruction member
      rcases List.mem_append.mp member with earlierInstruction | parent
      · exact (uses instruction earlierInstruction).relax mark
      · obtain rfl := List.mem_singleton.mp parent
        exact ⟨destination_access s destination, (operand_from child).relax mark⟩
  | @binary e a b op opName s t u v w dest next registers pc destination left right
      kind alloc lhs rhs spelling emit finish ihl ihr =>
    obtain ⟨rfl, allocated, _⟩ := reserve_result alloc
    obtain ⟨lcode, lEq, lUse⟩ := ihl
    obtain ⟨rcode, rEq, rUse⟩ := ihr
    obtain ⟨appended, _, _⟩ := emit_delta emit
    refine ⟨lcode ++ rcode ++ [.Binary op (destination.getD s.next) left right], ?_, ?_⟩
    · rw [finish_delta finish, appended, rEq, lEq]
      simp only [List.append_assoc]
    · have mark : s.next.val ≤ next.val := by rw [allocated]; exact Nat.le_max_left _ _
      have afterLeft : s.next.val ≤ t.next.val := mark.trans (register_allocation lhs).2.1
      intro instruction member
      rcases List.mem_append.mp member with children | parent
      · rcases List.mem_append.mp children with leftMember | rightMember
        · exact (lUse instruction leftMember).relax mark
        · exact (rUse instruction rightMember).relax afterLeft
      · obtain rfl := List.mem_singleton.mp parent
        exact ⟨destination_access s destination, (operand_from lhs).relax mark, (operand_from rhs).relax afterLeft⟩

theorem finished_registers {s t : Lower} {mark dest : U32} {out : Operand}
    (done : Lower.finish_expr s mark dest = .ok (out, t)) : t.registers = s.registers := by
  unfold Lower.finish_expr at done
  obtain ⟨_, _, done⟩ := bind_result done
  simp only [lift, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at done
  rw [← done.2]

private theorem emitted_origin {s t : Lower} {site : Site} {instruction : Instr} {pc : U32}
    (emit : Lower.emit_at s site instruction = .ok (pc, t)) :
    t.program.origin = s.program.origin := by
  unfold Lower.emit_at at emit
  obtain ⟨_, _, rest⟩ := bind_result (by simpa only [bind_tc_eq] using emit)
  obtain ⟨⟨_, _⟩, _, packed⟩ := bind_result (by simpa only [bind_tc_eq] using rest)
  simp only [Std.uncurry_apply_pair] at packed
  exact congrArg (fun pair : U32 × Lower => pair.2.program.origin)
    (Result.ok_injective packed).symm

private theorem finished_origin {s t : Lower} {mark dest : U32} {out : Operand}
    (finish : Lower.finish_expr s mark dest = .ok (out, t)) :
    t.program.origin = s.program.origin := by
  unfold Lower.finish_expr at finish
  obtain ⟨_, _, returned⟩ := bind_result (by simpa only [bind_tc_eq] using finish)
  simp only [lift, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at returned
  have origin := congrArg (fun l : Lower => l.program.origin) returned.2.symm
  exact origin

private theorem lowered_origin {e dest s out t} (plan : Lowered e dest s out t) :
    t.program.origin = s.program.origin := by
  induction plan with
  | @number e n copied s t dest next registers index destination constants kind alloc clone constant placed =>
    cases destination with
    | none =>
      cases Result.ok_injective placed
      rfl
    | some _ =>
      unfold placeAt emitAt at placed
      obtain ⟨⟨_, l⟩, emitted, returned⟩ :=
        bind_result (by simpa only [bind_tc_eq] using placed)
      cases Result.ok_injective returned
      have origin := emitted_origin emitted
      exact origin
  | negate _ _ _ emitted finished child =>
    exact (finished_origin finished).trans ((emitted_origin emitted).trans child)
  | binary _ _ _ _ _ emitted finished left right =>
    exact (finished_origin finished).trans ((emitted_origin emitted).trans (right.trans left))

theorem lowered_root_plan {e : Expr} {k : Nat} {op : Str} {x : Expected} {program : LinearProgram}
    (tree : Calculation e k op x) (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program) :
    ∃ out last site,
      Lowered e (some 0#u32) (start e (.Static op)) out last ∧
      program.code.val = last.program.code.val ++ [.Finish 0#u32] ∧
      program.sites.val = last.program.sites.val ++ [site] ∧
      program.constants = last.program.constants ∧ program.registers = last.registers ∧
      program.origin = ⟨e.span, .Static op⟩ := by
  have reserve : Lower.allocate (initial e (.Static op)) 1#u32 = .ok (0#u32, start e (.Static op)) := by
    simp [Lower.allocate, initial, start, lift, Std.bind_ok,
      show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 from rfl, core.cmp.impls.OrdU32.max]
  have original : Expr.mk e.span e.kind e.height = e := by cases e; rfl
  simp only [LinearProgram.lower, original] at compiled
  change Std.bind (Lower.operation (initial e (.Static (toStr ""))) e) _ = _ at compiled
  rw [calculation_operation tree _, Std.bind_ok, Std.uncurry_apply_pair] at compiled
  change Std.bind (Lower.allocate (initial e (.Static op)) 1#u32) _ = _ at compiled
  simp only [reserve, Std.bind_ok, Std.uncurry_apply_pair, Lower.lower_into, Std.bind_assoc] at compiled
  obtain ⟨⟨out, last⟩, lowered, compiled⟩ := bind_result compiled
  simp only [Std.uncurry_apply_pair, Std.bind_ok] at compiled
  simp only [Lower.emit, calculation_operation tree last, Std.bind_ok, Std.uncurry_apply_pair] at compiled
  obtain ⟨⟨pc, done⟩, emit, compiled⟩ := bind_result compiled
  simp only [Std.uncurry_apply_pair] at compiled
  obtain ⟨_, _, compiled⟩ := bind_result compiled
  obtain ⟨_, _, compiled⟩ := bind_result compiled
  obtain ⟨⟨body, _⟩, _, compiled⟩ := bind_result compiled
  simp only [Std.uncurry_apply_pair] at compiled
  cases body with
  | some => simp at compiled
  | none =>
    obtain rfl := Result.ok_injective compiled
    obtain ⟨code, sites, constants⟩ := emit_delta emit
    refine ⟨out, last, _, lowering_plan tree lowered, code, sites, constants, (emitted_state emit).2.1, ?_⟩
    exact (emitted_origin emit).trans (lowered_origin (lowering_plan tree lowered))

end
end Feelite.NestedArithmetic
