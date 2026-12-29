import OperationBudgetProbe

namespace Feelite.PowerBudgetInputs

open Aeneas Aeneas.Std PowerBudgetExtract
open eval.state (Evaluation MAX_OPERATION_UNITS)

private theorem bind_result {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Std.bind x k = .ok y) : ∃ v, x = .ok v ∧ k v = .ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at h
  | div => simp only [Std.bind_div, div_not_ok] at h

theorem operation_bound {n : Usize}
    (shift : MAX_OPERATION_UNITS = .ok n) : n.val ≤ 2 ^ 20 := by
  unfold MAX_OPERATION_UNITS at shift
  have bits : (20 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have valid : 0 ≤ (20#i32).val := by decide
  have spec := UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32 (UScalar.size .Usize)
    valid bits rfl
  rw [shift] at spec
  have value := ((WP.spec_ok n).1 spec).1
  change n.val = ((2 : ℕ)^20) % UScalar.size .Usize at value
  exact value.trans_le (Nat.mod_le _ _)

theorem initialized {state : Evaluation} {input scale ctx}
    (run : Evaluation.with_context input scale ctx state.wide_slots = .ok state) :
    state.operations.val ≤ 2 ^ 20 ∧ state.automatic_scale = scale := by
  unfold Evaluation.with_context at run
  obtain ⟨_, _, rest⟩ := bind_result run
  obtain ⟨_, _, rest⟩ := bind_result rest
  obtain ⟨_, units, ret⟩ := bind_result rest
  have same := Result.ok_injective ret
  exact ⟨(congrArg Evaluation.operations same).symm ▸ operation_bound units,
    (congrArg Evaluation.automatic_scale same).symm⟩

private noncomputable abbrev failure :=
  Evaluation.spend_data.closure.Insts.CoreOpsFunctionFnOnceTupleDiagnostic

def CheckedOption : Prop :=
  ∀ value args n, PowerBudgetExtract.core.option.Option.ok_or_else failure value args = .ok (.Ok n) →
    value = some (n : Usize)

theorem consumed (option : CheckedOption) {context span op amount}
    {initial left : Usize} {status}
    (call : Evaluation.spend_data_debit context initial span op amount = .ok (status, left)) :
    match status with
    | .Ok _ => Usize.checked_sub initial amount = some left
    | .Err _ => left = initial := by
  unfold Evaluation.spend_data_debit at call
  obtain ⟨cancelled, _, rest⟩ := bind_result call
  cases cancelled with
  | true =>
    simp only [ite_true] at rest
    cases Result.ok_injective rest
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, lift, Std.bind_ok] at rest
    obtain ⟨r, run, rest⟩ := bind_result rest
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      obtain ⟨_, convert, ret⟩ := bind_result rest
      obtain ⟨_, _, err⟩ := bind_result convert
      cases Result.ok_injective err
      cases Result.ok_injective ret
      rfl
    | Ok n =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
      cases Result.ok_injective rest
      exact option _ _ _ run

private theorem debit_writeback (s : Evaluation) (span : diagnostic.Span) (op : Str) (units : Usize) :
    Evaluation.spend_data s span op units =
      Std.bind (Evaluation.spend_data_debit s.context s.operations span op units)
        (Std.uncurry fun status left => .ok (status, { s with operations := left })) := by
  simp only [Evaluation.spend_data, Evaluation.spend_data_debit, Std.bind_assoc]
  congr 1
  funext cancelled
  cases cancelled
  · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    congr 1
    funext option
    congr 1
    funext r
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, Std.bind_ok,
      Std.uncurry_apply_pair]
  · simp [Std.bind_ok, Std.uncurry_apply_pair]

theorem spent (option : CheckedOption) {s t : Evaluation} {units : Usize} {span op status}
    (call : Evaluation.spend_data s span op units = .ok (status, t)) :
    t.automatic_scale = s.automatic_scale ∧
    (match status with
    | .Ok _ => Usize.checked_sub s.operations units = some t.operations
    | .Err _ => t.operations = s.operations) := by
  rw [debit_writeback] at call
  obtain ⟨⟨r, left⟩, step, ret⟩ := bind_result call
  cases Result.ok_injective ret
  refine ⟨rfl, ?_⟩
  have h := consumed option step
  cases status <;> exact h

inductive Charges : Usize → List Usize → Usize → Prop where
  | nil (units : Usize) : Charges units [] units
  | cons {s t : Evaluation} {cost : Usize} {span op costs left}
      (run : Evaluation.spend_data s span op cost = .ok (.Ok (), t))
      (next : Charges t.operations costs left) :
      Charges s.operations (cost :: costs) left

theorem checked_charges (option : CheckedOption) {initial left : Usize} {costs : List Usize}
    (trace : Charges initial costs left) :
    costs.foldlM Usize.checked_sub initial = some left := by
  induction trace with
  | nil => rfl
  | @cons s t cost span op costs final run _ ih =>
    have sub : Usize.checked_sub s.operations cost = some t.operations := (spent option run).2
    rw [List.foldlM_cons]
    change Option.bind (Usize.checked_sub s.operations cost) _ = _
    rw [sub]
    exact ih

theorem after_checked_debits {initial left : Usize} {charges : List Usize}
    (steps : charges.foldlM Usize.checked_sub initial = some left) :
    left.val ≤ initial.val := by
  induction charges generalizing initial with
  | nil =>
    have h : some initial = some left := steps
    cases Option.some.inj h
    exact le_rfl
  | cons u us ih =>
    rw [List.foldlM_cons] at steps
    change Option.bind (Usize.checked_sub initial u)
      (fun v => List.foldlM Usize.checked_sub v us) = some left at steps
    have sound := Usize.checked_sub_bv_spec initial u
    cases h : Usize.checked_sub initial u with
    | none => simp [h] at steps
    | some k =>
      rw [h] at sound
      exact (ih (by simpa only [h, Option.bind_some] using steps)).trans (by omega)

theorem power_remaining_bound
    {state : Evaluation} {input scale ctx} {remaining : Usize} {charges : List Usize}
    (run : Evaluation.with_context input scale ctx state.wide_slots = .ok state)
    (debits : charges.foldlM Usize.checked_sub state.operations = some remaining) :
    remaining.val ≤ 2 ^ 20 :=
  (after_checked_debits debits).trans (initialized run).1

end Feelite.PowerBudgetInputs

#print axioms Feelite.PowerBudgetInputs.operation_bound
#print axioms Feelite.PowerBudgetInputs.initialized
#print axioms Feelite.PowerBudgetInputs.consumed
#print axioms Feelite.PowerBudgetInputs.spent
#print axioms Feelite.PowerBudgetInputs.checked_charges
#print axioms Feelite.PowerBudgetInputs.after_checked_debits
#print axioms Feelite.PowerBudgetInputs.power_remaining_bound
