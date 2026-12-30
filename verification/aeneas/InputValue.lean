import PreparedInputCalls

namespace Feelite.PrepareInput
open Aeneas Aeneas.Std Result
open PrepareInputExtract PrepareInputExtract.environment

noncomputable section

open value (Value ValueLayout)
open host_shapes (Shape)

private theorem unbind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : Std.bind x f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | ret z => exact ⟨z, rfl, by simpa only [Std.bind_ok] using run⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at run
  | div => simp only [Std.bind_div, div_not_ok] at run

def ReadsContents : Prop :=
  ∀ {α : Type} (a : alloc.rcs.arc.Arc α),
    alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val

def hasFunction : Value → Bool
  | .Function _ => true
  | .List xs => xs.rows.val.layout.contains_function
  | .Context xs => xs.rows.val.layout.contains_function
  | .Null | .Boolean _ | .Number _ | .String _ => false

theorem function_flag (reads : ReadsContents) {item : Value} {layout : ValueLayout}
    (run : item.layout = .ok layout) : layout.contains_function = hasFunction item := by
  unfold ReadsContents at reads
  cases item with
  | String text =>
    simp only [Value.layout, reads, Std.bind_ok] at run
    obtain ⟨_, _, rest⟩ := unbind run
    simp only [value.LayoutUse.scalar, ValueLayout.scalar, Std.bind_ok] at rest
    cases Result.ok_injective rest
    rfl
  | Number n =>
    unfold Value.layout at run
    obtain ⟨_, _, tail⟩ := unbind run
    obtain ⟨_, _, rest⟩ := unbind tail
    simp only [value.LayoutUse.scalar, ValueLayout.scalar, Std.bind_ok] at rest
    cases Result.ok_injective rest
    rfl
  | List xs =>
    simp only [Value.layout, value.Collection.layout, reads, Std.bind_ok] at run
    cases Result.ok_injective run
    rfl
  | Context xs =>
    simp only [Value.layout, value.Collection.layout, reads, Std.bind_ok] at run
    cases Result.ok_injective run
    rfl
  | _ =>
    simp only [Value.layout, ValueLayout.scalar, value.LayoutUse.scalar, Std.bind_ok] at run
    cases Result.ok_injective run
    rfl

def SizeAllowed (item : Value) : Prop :=
  ∃ layout, item.layout = .ok layout ∧ layout.check_size = .ok (.Ok ())

def Matches (shape : Shape) (item : Value) (result : Bool) : Prop :=
  ∃ plan, shape.plan_match item = .ok plan ∧ plan.conforms = .ok result

theorem accepted_iff (reads : ReadsContents) (shape : Shape) (item : Value) :
    shape.check_prepared_value item = .ok (.Ok ()) ↔
      hasFunction item = false ∧ SizeAllowed item ∧ Matches shape item true := by
  constructor
  · intro run
    unfold Shape.check_prepared_value at run
    obtain ⟨layout, read, rest⟩ := unbind run
    cases flag : layout.contains_function with
    | true => simp [flag] at rest
    | false =>
      simp only [flag, Bool.false_eq_true, ite_false] at rest
      obtain ⟨size, test, check⟩ := unbind rest
      cases size with
      | Err e =>
        simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          Shape.check_prepared_value.closure.Insts.CoreOpsFunctionFnOnceTupleSizeLimitBindingError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at check
      | Ok u =>
        cases u
        refine ⟨(function_flag reads read).symm.trans flag, ⟨layout, read, test⟩, ?_⟩
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at check
        obtain ⟨plan, build, tail⟩ := unbind check
        obtain ⟨allowed, decision, outcome⟩ := unbind tail
        cases allowed
        · simp at outcome
        · exact ⟨plan, build, decision⟩
  · rintro ⟨noFn, ⟨layout, read, fits⟩, ⟨plan, build, yes⟩⟩
    simp only [Shape.check_prepared_value, read, Std.bind_ok, function_flag reads read,
      noFn, Bool.false_eq_true, ite_false, fits]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      Std.bind_ok, build, yes, ite_true]

def OverSize (item : Value) : Prop :=
  ∃ layout strings total, item.layout = .ok layout ∧
    limits.MAX_VALUE_STRING_BYTES = .ok strings ∧ limits.MAX_VALUE_BYTES = .ok total ∧
    (layout.height > limits.MAX_VALUE_DEPTH ∨ layout.usage.items > limits.MAX_VALUE_ITEMS ∨
      layout.usage.largest_string > strings ∨ layout.usage.bytes > total)

theorem exceeds {item : Value} (large : OverSize item) :
    ∃ layout reason, item.layout = .ok layout ∧ layout.check_size = .ok (.Err reason) := by
  obtain ⟨layout, strings, total, read, stringMax, byteMax, over⟩ := large
  refine ⟨layout, ?_⟩
  simp only [value.ValueLayout.check_size, stringMax, byteMax, Std.bind_ok]
  split_ifs with depth count length bytes
  · exact ⟨_, read, rfl⟩
  · exact ⟨_, read, rfl⟩
  · exact ⟨_, read, rfl⟩
  · exact ⟨_, read, rfl⟩
  · exact False.elim (by tauto)

inductive Refusal (shape : Shape) (item : Value) : BindingError → Prop
  | size (large : OverSize item) (clean : hasFunction item = false)
      (matchesShape : Matches shape item true) : Refusal shape item .ResourceLimit
  | invalid (fits : SizeAllowed item) (bad : hasFunction item = true ∨ Matches shape item false) :
      Refusal shape item .InvalidValue

theorem rejected (reads : ReadsContents) {shape : Shape} {item : Value} {reason : BindingError}
    (bad : Refusal shape item reason) : shape.check_prepared_value item = .ok (.Err reason) := by
  cases bad with
  | size large clean =>
    obtain ⟨_, _, read, exceeded⟩ := exceeds large
    simp [Shape.check_prepared_value, read, function_flag reads read, clean, exceeded,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Shape.check_prepared_value.closure.Insts.CoreOpsFunctionFnOnceTupleSizeLimitBindingError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | invalid fits bad =>
    obtain ⟨layout, read, test⟩ := fits
    simp only [Shape.check_prepared_value, read, function_flag reads read, Std.bind_ok]
    rcases bad with funValue | ⟨plan, build, mismatch⟩
    · simp only [funValue, ite_true]
    · cases hasFunction item <;> simp [test, build, mismatch, core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]

private theorem defined_shift (x : Usize) (y : I32) (lo : 0 ≤ y.val)
    (hi : y.val < (System.Platform.numBits : Int)) :
    ∃ n, (x <<< y : Result Usize) = .ok n := by
  have step := Usize.ShiftLeft_IScalar_spec x y lo hi
  cases run : (x <<< y : Result Usize) with
  | ret z => exact ⟨z, rfl⟩
  | vis _ _ => simp only [run, WP.spec_vis] at step
  | div => simp only [run, WP.spec_div] at step

def StringLength : Prop :=
  ∀ s : Str, ∃ n, core.str.Str.len s = .ok n ∧ n.val = s.val.length

theorem oversized_string (reads : ReadsContents) (len : StringLength)
    (text : alloc.rcs.arc.Arc Str) (shape : Shape) (valid : Matches shape (.String text) true) :
    ∃ limit, limits.MAX_VALUE_STRING_BYTES = .ok limit ∧
      (limit.val < text.val.val.length → Refusal shape (.String text) .ResourceLimit) := by
  have bits := System.Platform.numBits_eq
  obtain ⟨strings, cap⟩ : ∃ n, limits.MAX_VALUE_STRING_BYTES = .ok n := by
    unfold limits.MAX_VALUE_STRING_BYTES
    apply defined_shift
    · decide
    · change (10 : Int) < (System.Platform.numBits : Int)
      omega
  obtain ⟨total, byteMax⟩ : ∃ n, limits.MAX_VALUE_BYTES = .ok n := by
    unfold limits.MAX_VALUE_BYTES
    apply defined_shift
    · decide
    · change (20 : Int) < (System.Platform.numBits : Int)
      omega
  refine ⟨strings, cap, fun large => .size ?_ rfl valid⟩
  obtain ⟨n, measure, size⟩ := len text.val
  unfold ReadsContents at reads
  have exceeds : n > strings := by
    change strings.val < n.val
    rwa [size]
  simp only [OverSize, Value.layout, reads, Std.bind_ok, measure, ValueLayout.scalar,
    value.LayoutUse.scalar]
  exact ⟨_, _, _, rfl, cap, byteMax, .inr (.inr (.inl exceeds))⟩

variable {env : Environment} {ctx : Lookup env} {table : ShapeTable ctx}
  {T I : Type} {it : InputIt T I} {input : T} {cur next : I}
  {seen : Bindings} {key : Str} {item : Value} {i : Usize} {shape : Shape}

theorem accept_row (reads : ReadsContents) (before : Prefix it input ctx table cur seen)
    (step : it.iteratorInst.next cur = .ok (some (key, item), next))
    (found : ctx.Slot key i) (fresh : ¬ Present seen i)
    (idx : table.values.val[i.val]? = some shape)
    (clean : hasFunction item = false) (fits : SizeAllowed item) (valid : Matches shape item true) :
    Prefix it input ctx table next ((i, item) :: seen) :=
  before.accept step found fresh idx ((accepted_iff reads shape item).2 ⟨clean, fits, valid⟩)

theorem refuse_row (reads : ReadsContents) (memory : MapCalls)
    (before : Prefix it input ctx table cur seen)
    (step : it.iteratorInst.next cur = .ok (some (key, item), next))
    (found : ctx.Slot key i) (fresh : ¬ Present seen i)
    (idx : table.values.val[i.val]? = some shape)
    {reason : BindingError} (bad : Refusal shape item reason) :
    Environment.prepare_input it env input = .ok (.Err reason) := by
  have reached := (prefix_result memory before).1
  obtain ⟨s, pos, fail, _⟩ := ((serve reached ctx table step).2 i found).2 fresh
  rw [idx] at pos
  cases pos
  exact fail _ (rejected reads bad)

theorem stored_values (reads : ReadsContents) (before : Prefix it input ctx table cur seen) :
    ∀ binding ∈ seen, ∃ s, table.values.val[binding.1.val]? = some s ∧
      hasFunction binding.2 = false ∧ SizeAllowed binding.2 ∧ Matches s binding.2 true := by
  induction before with
  | start => simp
  | accept before step found fresh idx valid ih =>
    intro binding present
    rcases List.mem_cons.mp present with rfl | prior
    · exact ⟨_, idx, (accepted_iff reads _ _).1 valid⟩
    · exact ih binding prior

end
end Feelite.PrepareInput

#print axioms Feelite.PrepareInput.function_flag
#print axioms Feelite.PrepareInput.accepted_iff
#print axioms Feelite.PrepareInput.exceeds
#print axioms Feelite.PrepareInput.rejected
#print axioms Feelite.PrepareInput.accept_row
#print axioms Feelite.PrepareInput.refuse_row
#print axioms Feelite.PrepareInput.stored_values
#print axioms Feelite.PrepareInput.oversized_string
