import LinearExact
import NumberStorageProof
import PowerPreparationFrame

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std RestatementView
open NumberStorageProof (bind_returned)
open feelite.number
open feelite.diagnostic (Span)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OperandCall.syntax.ast (Op)

def BinaryPreservesSlots : Prop :=
  ∀ (s : Evaluation) (span : Span) (op : Op) (left right : Value) reply next,
    ValidSlots s.wide_slots →
    LinearExactExtract.eval.operate_binary s span op left right = .ok (reply, next) →
    ValidSlots next.wide_slots

private theorem returned_then {α β : Type} {m : Result α} {f : α → Result β}
    {r : β} {P : Prop} (run : Std.bind m f = .ok r)
    (next : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  obtain ⟨a, first, rest⟩ := bind_returned run
  exact next a first rest

private theorem returned_ok {α : Type} {x r : α} {P : α → Prop}
    (run : Result.ok x = .ok r) (good : P x) : P r :=
  Result.ok_injective run ▸ good

open Lean.Order in
unseal Result in
private theorem loop_preserves {α β : Type} (body : α → Result (ControlFlow α β))
    (input : α → Prop) (output : β → Prop)
    (step : ∀ s, input s → ∀ r, body s = .ok r →
      match r with | .cont s' => input s' | .done out => output out)
    (s : α) (valid : input s) {r : β} (run : loop body s = .ok r) : output r := by
  let invariant (next : α → Result β) : Prop :=
    ∀ s, input s → ∀ r, next s = .ok r → output r
  have adm : admissible invariant := by
    unfold invariant
    apply admissible_pi
    intro s
    apply admissible_apply (fun _ (next : Result β) =>
      input s → ∀ r, next = .ok r → output r) s
    intro chain chainOrder each ready out returned
    exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chainOrder returned) ready out rfl
  refine loop.fixpoint_induct body invariant adm ?_ s valid r run
  intro next ih state ready out returned
  obtain ⟨flow, first, rest⟩ := bind_returned returned
  have preserved := step state ready flow first
  cases flow with
  | cont state' => exact ih state' preserved out rest
  | done answer => exact returned_ok rest preserved

private theorem remainder_lt {a b : Usize} (r : Usize)
    (run : (a % b : Result Usize) = .ok r) (nonzero : b.val ≠ 0) : r.val < b.val := by
  have spec := Usize.rem_spec a (y := b) nonzero
  rw [run] at spec
  rw [(WP.spec_ok r).mp spec]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)

private theorem store_slots (slots : WideSlots) (value : WideNumber) (valid : ValidSlots slots)
    {out : _} (run : WideSlots.store slots value = .ok out) : ValidSlots out.2 := by
  have count : Slice.len slots.slots.to_slice = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, slots.slots.property]
  simp only [WideSlots.store, Std.lift, Std.bind_ok, count] at run
  obtain ⟨⟨ptr, cells, idx⟩, stored, finished⟩ := bind_returned run
  apply returned_ok finished
  change idx.val < 8
  unfold WideSlots.store_loop at stored
  refine loop_preserves _ (fun s => s.1.val < 8) (fun r => r.2.2.val < 8)
    ?_ (slots.next, slots.slots) valid stored
  intro ⟨index, cells⟩ hi flow step
  simp only [WideSlots.store_loop.body] at step
  apply returned_then step
  clear step
  intro ⟨cell, write⟩ _ step
  simp only [Std.uncurry_apply_pair] at step
  cases cell with
  | none =>
    apply returned_then step
    clear step
    intro inc _ step
    apply returned_then step
    clear step
    intro next reduced step
    have bounded := remainder_lt next reduced (by decide : (8#usize).val ≠ 0)
    have guard : index < 8#usize := hi
    simp only [← Std.bind_assoc, massert, guard, ite_true, Std.bind_ok] at step
    repeat
      first
      | cases Result.ok_injective step; exact bounded
      | apply returned_then step; clear step; intro _ _ step
  | some ptr =>
    apply returned_then step
    clear step
    intro ⟨borrowed, update⟩ _ step
    simp only [Std.uncurry_apply_pair] at step
    cases borrowed with
    | some _ =>
      apply returned_then step
      clear step
      intro inc _ step
      apply returned_then step
      clear step
      intro next reduced step
      have bounded := remainder_lt next reduced (by decide : (8#usize).val ≠ 0)
      apply returned_then step
      intro _ _ finished
      cases Result.ok_injective finished
      exact bounded
    | none =>
      apply returned_then step
      clear step
      intro inc _ step
      apply returned_then step
      clear step
      intro next reduced step
      split at step
      · apply returned_then step
        clear step
        intro inc _ step
        apply returned_then step
        clear step
        intro following reduced step
        have bounded := remainder_lt following reduced (by decide : (8#usize).val ≠ 0)
        have guard : slots.next < 8#usize := valid
        simp only [← Std.bind_assoc, massert, guard, ite_true, Std.bind_ok] at step
        repeat
          first
          | cases Result.ok_injective step; exact bounded
          | apply returned_then step; clear step; intro _ _ step
      · cases Result.ok_injective step
        exact remainder_lt next reduced (by decide : (8#usize).val ≠ 0)

private theorem place_slots (slots : WideSlots) (storage : NumberStorage) (valid : ValidSlots slots)
    {out : _} (run : NumberStorage.place storage slots = .ok out) : ValidSlots out.2 := by
  cases storage with
  | Narrow n => exact returned_ok (P := fun r => ValidSlots r.2) run valid
  | Wide w =>
    unfold NumberStorage.place at run
    apply returned_then run
    intro ⟨p, next⟩ placed finished
    exact returned_ok (P := fun r => ValidSlots r.2) finished (store_slots slots w valid placed)


private abbrev ValidReturn {α : Type} (slots : WideSlots) (run : Result (α × WideSlots)) : Prop :=
  ValidSlots slots → ∀ out, run = .ok out → ValidSlots out.2

private theorem store_exact_slots (slots : WideSlots) (span : Span) (operation : Str)
    (value : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) :
    ValidReturn slots (feelite.eval.numeric.store_exact slots span operation value) := by
  intro valid out run
  unfold feelite.eval.numeric.store_exact at run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨reply, _, run⟩ := bind_returned run
  cases reply with
  | Ok storage =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨⟨_, next⟩, placed, finished⟩ := bind_returned run
    exact returned_ok (P := fun r => ValidSlots r.2) finished (place_slots slots storage valid placed)
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, _, finished⟩ := bind_returned run
    exact returned_ok (P := fun r => ValidSlots r.2) finished valid

private theorem prepare_power_slots {slots next : WideSlots} {span : Span}
    {base exponent : Option Number} {scale : BoundaryPowerSpec.DecimalScale}
    {result : BoundaryPowerSpec.Outcome BoundaryPowerSpec.PowerRequest}
    (valid : ValidSlots slots)
    (run : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (result, next)) :
    ValidSlots next := by
  rcases PowerOperation.prepare_power_frame run with ⟨rfl, _⟩ | ⟨_, _, _, stored, _⟩
  · exact valid
  · exact store_exact_slots _ _ _ _ valid _ stored

private theorem arithmetic_slots (slots : WideSlots) (span : Span)
    (op : feelite.eval.numeric.Arithmetic) (a b : Number) :
    ValidReturn slots (feelite.eval.numeric.arithmetic slots span op a b) := by
  intro valid out run
  unfold feelite.eval.numeric.arithmetic at run
  cases op <;>
    obtain ⟨operation, _, run⟩ := bind_returned run
  all_goals
    simp only [feelite.eval.numeric.fixed_stored_operation, feelite.eval.builtin_scalar.fixed_division] at run
    repeat
      first
      | exact store_exact_slots slots span operation _ valid out run
      | exact returned_ok (P := fun r => ValidSlots r.2) run valid
      | split at run
      | obtain ⟨_, _, run⟩ := bind_returned run

private theorem from_fixed_slots (slots : WideSlots) (coefficient : feelite.feelite_decnum.Uint256)
    (exponent : I64) (negative : Bool) :
    ValidReturn slots (Number.from_fixed slots coefficient exponent negative) := by
  intro valid out run
  unfold Number.from_fixed at run
  obtain ⟨_, _, run⟩ := bind_returned run
  unfold Number.from_exact at run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨storage, _, placed⟩ := bind_returned run
  exact place_slots slots storage valid placed

private theorem finish_power_slots (slots : WideSlots) (span : Span)
    (operands : feelite.eval.numeric.PowerOperands) (precision : feelite.feelite_decnum.rounded_power.PowerPrecision) :
    ValidReturn slots (feelite.eval.numeric.finish_integer_power slots span operands precision) := by
  intro valid out run
  unfold feelite.eval.numeric.finish_integer_power at run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨⟨stage, _⟩, _, run⟩ := bind_returned run
  simp only [Std.uncurry_apply_pair] at run
  cases stage with
  | Value coefficient exponent =>
    obtain ⟨⟨_, _⟩, stored, finished⟩ := bind_returned run
    exact returned_ok (P := fun r => ValidSlots r.2) finished (from_fixed_slots slots _ _ _ valid _ stored)
  | Overflow =>
    obtain ⟨_, _, finished⟩ := bind_returned run
    exact returned_ok (P := fun r => ValidSlots r.2) finished valid
  | NeedsMorePrecision => exact returned_ok (P := fun r => ValidSlots r.2) run valid

private theorem spend_preserves (s : Evaluation) (span : PowerBudgetExtract.diagnostic.Span) (text : Str)
    (units : Usize) {out : _}
    (run : PowerBudgetExtract.eval.state.Evaluation.spend_data s span text units = .ok out) :
    out.2.wide_slots = s.wide_slots := by
  unfold PowerBudgetExtract.eval.state.Evaluation.spend_data at run
  repeat
    first
    | exact returned_ok (P := fun r => r.2.wide_slots = s.wide_slots) run rfl
    | split at run
    | obtain ⟨_, _, run⟩ := bind_returned run

private theorem account_preserves (s : Evaluation) (span : PowerBudgetExtract.diagnostic.Span) (text : Str)
    (units : Usize) {out : _}
    (run : PowerBudgetExtract.eval.account_data s span text units = .ok out) :
    out.2.wide_slots = s.wide_slots := by
  unfold PowerBudgetExtract.eval.account_data at run
  split at run
  · obtain ⟨⟨reply, next⟩, spent, run⟩ := bind_returned run
    have same := spend_preserves s span text units spent
    simp only [Std.uncurry_apply_pair] at run
    cases reply <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    · exact returned_ok (P := fun r => r.2.wide_slots = s.wide_slots) run same
    · obtain ⟨_, _, finished⟩ := bind_returned run
      exact returned_ok (P := fun r => r.2.wide_slots = s.wide_slots) finished same
  · exact returned_ok (P := fun r => r.2.wide_slots = s.wide_slots) run rfl

private theorem memory_preserves (s : Evaluation) (span : Span) (op : Str) (bytes : Usize)
    {out : _} (run : BinaryExtract.eval.state.Evaluation.spend_memory s span op bytes = .ok out) :
    out.2.wide_slots = s.wide_slots := by
  unfold BinaryExtract.eval.state.Evaluation.spend_memory at run
  simp only [lift, Std.bind_ok] at run
  obtain ⟨charge, _, run⟩ := bind_returned run
  cases charge <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
  · exact returned_ok (P := fun x => x.2.wide_slots = s.wide_slots) run rfl
  · obtain ⟨_, _, run⟩ := bind_returned run
    exact returned_ok (P := fun x => x.2.wide_slots = s.wide_slots) run rfl

private theorem string_preserves (s : Evaluation) (span : Span) (op text : Str)
    {out : _} (run : BinaryExtract.eval.state.Evaluation.string s span op text = .ok out) :
    out.2.wide_slots = s.wide_slots := by
  unfold BinaryExtract.eval.state.Evaluation.string at run
  obtain ⟨bytes, _, run⟩ := bind_returned run
  obtain ⟨⟨charge, _⟩, debit, run⟩ := bind_returned run
  simp only [Std.uncurry_apply_pair] at run
  have same := memory_preserves s span op bytes debit
  cases charge <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run <;>
    obtain ⟨_, _, run⟩ := bind_returned run <;>
    exact returned_ok (P := fun x => x.2.wide_slots = s.wide_slots) run same


private theorem power_loop_slots (s : Evaluation) (slots : WideSlots) (span : Span) (text : Str)
    (operands : feelite.eval.numeric.PowerOperands) (precision : feelite.feelite_decnum.rounded_power.PowerPrecision)
    (valid : ValidSlots slots) {out : _}
    (run : BinaryExtract.eval.operate_binary_loop s.input slots s.context s.callbacks
      s.automatic_scale s.division_mode s.operations s.memory_remaining s.warnings
      span text operands precision = .ok out) :
    ValidSlots out.2.wide_slots := by
  unfold BinaryExtract.eval.operate_binary_loop at run
  refine loop_preserves _ (fun state => ValidSlots state.2.1)
    (fun r => ValidSlots r.2.wide_slots) ?_ _ valid run
  intro ⟨input, slots, context, callbacks, scale, mode, operations, memory, warnings, precision⟩
    ready flow step
  simp only [BinaryExtract.eval.operate_binary_loop.body] at step
  obtain ⟨_, _, step⟩ := bind_returned step
  obtain ⟨_, _, step⟩ := bind_returned step
  obtain ⟨units, _, step⟩ := bind_returned step
  obtain ⟨⟨spent, state⟩, accounted, step⟩ := bind_returned step
  have stateSlots : ValidSlots state.wide_slots :=
    (account_preserves _ span text units accounted).symm ▸ ready
  simp only [Std.uncurry_apply_pair] at step
  cases spent with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at step
    obtain ⟨_, _, finished⟩ := bind_returned step
    cases Result.ok_injective finished
    exact stateSlots
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at step
    obtain ⟨⟨stage, next⟩, finished, step⟩ := bind_returned step
    have nextSlots := finish_power_slots state.wide_slots span operands precision stateSlots _ finished
    simp only [Std.uncurry_apply_pair] at step
    cases stage with
    | Err _ =>
      simp only [Std.bind_ok] at step
      obtain ⟨_, _, step⟩ := bind_returned step
      cases Result.ok_injective step
      exact nextSlots
    | Ok stage =>
      simp only [Std.bind_ok] at step
      cases stage with
      | Refine =>
        obtain ⟨_, _, step⟩ := bind_returned step
        cases Result.ok_injective step
        exact nextSlots
      | Complete _ =>
        cases Result.ok_injective step
        exact nextSlots

private abbrev BinaryResult :=
  core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation

open Lean Elab Tactic Meta in
elab "slot_step " run:ident " with " valid:ident : tactic => do
  let lhs ← withMainContext do
    let expr ← elabTerm run none
    let type ← inferType expr
    withReducible <| whnf type.getAppArgs[1]!
  let function := lhs.getAppFn.constName?
  if function == some ``Std.uncurry then
    evalTactic (← `(tactic| dsimp only [Std.uncurry] at $run:ident))
  else if function == some ``Result.ok then
    evalTactic (← `(tactic|
      exact returned_ok (P := fun r : BinaryResult => ValidSlots r.2.wide_slots) $run (by assumption)))
  else if function == some ``BinaryExtract.eval.operate_binary_loop then
    evalTactic (← `(tactic| exact power_loop_slots _ _ _ _ _ _ (by assumption) $run))
  else if function == some ``BinaryExtract.eval.state.Evaluation.string then
    evalTactic (← `(tactic| exact (string_preserves _ _ _ _ $run).symm ▸ (by assumption)))
  else if function == some ``BinaryExtract.eval.eval_ordering then
    evalTactic (← `(tactic| unfold BinaryExtract.eval.eval_ordering at $run:ident))
  else if function == some ``Std.bind || function == some ``Bind.bind then
    let inner := lhs.getAppArgs[lhs.getAppNumArgs - 2]!.getAppFn.constName?
    if inner == some ``feelite.eval.numeric.arithmetic then
      evalTactic (← `(tactic|
        (apply returned_then $run; clear $run; intro ⟨_, slots⟩ evaluated $run;
         have slotsValid : ValidSlots slots := arithmetic_slots _ _ _ _ _ $valid _ evaluated)))
    else if inner == some ``feelite.eval.numeric.prepare_power then
      evalTactic (← `(tactic|
        (apply returned_then $run; clear $run; intro ⟨_, slots⟩ prepared $run;
         have slotsValid : ValidSlots slots :=
           prepare_power_slots $valid prepared)))
    else if inner == some ``PowerBudgetExtract.eval.account_data then
      evalTactic (← `(tactic|
        (apply returned_then $run; clear $run; intro ⟨_, debited⟩ charged $run;
         have slotsValid : ValidSlots debited.wide_slots :=
          (account_preserves _ _ _ _ charged).symm ▸ $valid)))
    else
      evalTactic (← `(tactic|
        (apply returned_then $run; clear $run; intro _ _ $run)))
  else
    evalTactic (← `(tactic| split at $run:ident))

set_option maxHeartbeats 600000 in
theorem binary_preserves_slots : BinaryPreservesSlots := by
  intro state span op left right reply next valid run
  change BinaryExtract.eval.operate_binary state span op left right = .ok (reply, next) at run
  unfold BinaryExtract.eval.operate_binary at run
  obtain ⟨text, _, afterText⟩ := bind_returned run
  clear run
  cases op <;> repeat slot_step afterText with valid

end Feelite.ProgramProof
