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

open host_shapes (ShapeMatch)

def Traverses : ShapeMatch → Prop
  | .List _ _ | .Context _ _ _ => True
  | .Invalid | .Valid => False

def Admitted (plan : ShapeMatch) (usage : value.LayoutUse) (cap : Usize) : Prop :=
  ¬ Traverses plan ∨ ∃ units, eval.data_units usage.items usage.bytes = .ok units ∧ units ≤ cap

def Exceeds (plan : ShapeMatch) (usage : value.LayoutUse) (cap : Usize) : Prop :=
  Traverses plan ∧ ∃ units, eval.data_units usage.items usage.bytes = .ok units ∧ cap < units

theorem conforms (plan : ShapeMatch) (usage : value.LayoutUse) (cap : Usize)
    (admitted : Admitted plan usage cap) (fits : Bool) (matched : plan.matches = .ok fits) :
    plan.conforms usage cap = .ok (if fits then .Ok () else .Err .InvalidValue) := by
  rcases admitted with flat | ⟨units, measured, within⟩
  · cases plan <;> cases fits <;> simp_all [Traverses, ShapeMatch.conforms, Std.bind_ok]
  · have allowed : ¬ cap.val < units.val := not_lt_of_ge within
    cases plan <;> cases fits <;> simp [ShapeMatch.conforms, Std.bind_ok, measured, allowed, matched]

theorem exceeds (plan : ShapeMatch) (usage : value.LayoutUse) (cap : Usize)
    (large : Exceeds plan usage cap) :
    plan.conforms usage cap = .ok (.Err .ResourceLimit) := by
  obtain ⟨recursive, units, measured, over⟩ := large
  cases plan <;> simp_all [Traverses, ShapeMatch.conforms, Std.bind_ok]

theorem conforms_ok (plan : ShapeMatch) (usage : value.LayoutUse) (cap : Usize)
    (run : plan.conforms usage cap = .ok (.Ok ())) :
    Admitted plan usage cap ∧ plan.matches = .ok true := by
  cases plan <;> simp only [ShapeMatch.conforms, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
  case Invalid | Valid =>
    obtain ⟨matched, read, rest⟩ := unbind run
    cases matched
    · simp at rest
    · exact ⟨.inl (by simp [Traverses]), read⟩
  all_goals
    obtain ⟨units, measured, rest⟩ := unbind run
    by_cases over : cap < units
    · simp [over] at rest
    · rw [ite_eq_right over] at rest
      obtain ⟨matched, read, result⟩ := unbind rest
      cases matched
      · simp at result
      · exact ⟨.inr ⟨units, measured, le_of_not_gt over⟩, read⟩

def Matches (shape : Shape) (item : Value) (cap : Usize) (result : Bool) : Prop :=
  ∃ layout plan, item.layout = .ok layout ∧ shape.plan_match item = .ok plan ∧
    Admitted plan layout.usage cap ∧ plan.matches = .ok result

theorem accepted_iff (reads : ReadsContents) (shape : Shape) (item : Value) (cap : Usize) :
    shape.check_prepared_value item cap = .ok (.Ok ()) ↔
      hasFunction item = false ∧ Matches shape item cap true := by
  constructor
  · intro run
    unfold Shape.check_prepared_value at run
    obtain ⟨layout, read, rest⟩ := unbind run
    cases flag : layout.contains_function with
    | true => simp [flag] at rest
    | false =>
      simp only [flag, Bool.false_eq_true, ite_false] at rest
      obtain ⟨plan, build, tail⟩ := unbind rest
      obtain ⟨admit, matched⟩ := conforms_ok plan layout.usage cap tail
      exact ⟨(function_flag reads read).symm.trans flag, layout, plan, read, build, admit, matched⟩
  · rintro ⟨noFn, layout, plan, read, build, admit, matched⟩
    simp only [Shape.check_prepared_value, read, Std.bind_ok, function_flag reads read,
      noFn, Bool.false_eq_true, build, conforms plan layout.usage cap admit true matched,
      ↓reduceIte]

inductive Refusal (shape : Shape) (item : Value) (cap : Usize) : BindingError → Prop
  | data (clean : hasFunction item = false) (layout : ValueLayout) (plan : ShapeMatch)
      (read : item.layout = .ok layout) (build : shape.plan_match item = .ok plan)
      (large : Exceeds plan layout.usage cap) : Refusal shape item cap .ResourceLimit
  | function (has : hasFunction item = true) (layout : ValueLayout)
      (read : item.layout = .ok layout) : Refusal shape item cap .InvalidValue
  | mismatch (clean : hasFunction item = false) (bad : Matches shape item cap false) :
      Refusal shape item cap .InvalidValue

theorem rejected (reads : ReadsContents) {shape : Shape} {item : Value} {cap : Usize} {reason : BindingError}
    (bad : Refusal shape item cap reason) : shape.check_prepared_value item cap = .ok (.Err reason) := by
  cases bad with
  | data clean layout plan read build large =>
    simp only [Shape.check_prepared_value, read, Std.bind_ok, function_flag reads read, clean,
      Bool.false_eq_true, ite_false, build, exceeds plan layout.usage cap large]
  | function has layout read =>
    simp only [Shape.check_prepared_value, read, Std.bind_ok, function_flag reads read, has,
      ↓reduceIte]
  | mismatch clean bad =>
    obtain ⟨layout, plan, read, build, admit, matched⟩ := bad
    simp only [Shape.check_prepared_value, read, Std.bind_ok, function_flag reads read, clean,
      Bool.false_eq_true, ite_false, build, conforms plan layout.usage cap admit false matched]

theorem accepted_without_traversal (reads : ReadsContents) (shape : Shape) (item : Value)
    (layout : ValueLayout) (cap : Usize) (plan : ShapeMatch)
    (clean : hasFunction item = false) (read : item.layout = .ok layout)
    (build : shape.plan_match item = .ok plan) (flat : ¬ Traverses plan)
    (matched : plan.matches = .ok true) :
    shape.check_prepared_value item cap = .ok (.Ok ()) :=
  (accepted_iff reads shape item cap).2 ⟨clean, layout, plan, read, build, .inl flat, matched⟩

variable {env : Environment} {ctx : Lookup env} {table : ShapeTable ctx}
  {T I : Type} {it : InputIt T I} {input : T} {cur next : I}
  {seen : Bindings} {key : Str} {item : Value} {i : Usize} {shape : Shape}

theorem accept_row (reads : ReadsContents) (before : Prefix it input ctx table cur seen)
    (step : it.iteratorInst.next cur = .ok (some (key, item), next))
    (found : ctx.Slot key i) (fresh : ¬ Present seen i)
    (idx : table.values.val[i.val]? = some shape)
    (clean : hasFunction item = false) (valid : Matches shape item env.evaluation_limits.data_units true) :
    Prefix it input ctx table next ((i, item) :: seen) :=
  before.accept step found fresh idx ((accepted_iff reads shape item env.evaluation_limits.data_units).2 ⟨clean, valid⟩)

theorem refuse_row (reads : ReadsContents) (memory : MapCalls)
    (before : Prefix it input ctx table cur seen)
    (step : it.iteratorInst.next cur = .ok (some (key, item), next))
    (found : ctx.Slot key i) (fresh : ¬ Present seen i)
    (idx : table.values.val[i.val]? = some shape)
    {reason : BindingError} (bad : Refusal shape item env.evaluation_limits.data_units reason) :
    Environment.prepare_input it env input = .ok (.Err reason) := by
  have reached := (prefix_result memory before).1
  obtain ⟨s, pos, fail, _⟩ := ((serve reached ctx table step).2 i found).2 fresh
  rw [idx] at pos
  cases pos
  exact fail _ (rejected reads bad)

theorem stored_values (reads : ReadsContents) (before : Prefix it input ctx table cur seen) :
    ∀ binding ∈ seen, ∃ s, table.values.val[binding.1.val]? = some s ∧
      hasFunction binding.2 = false ∧ Matches s binding.2 env.evaluation_limits.data_units true := by
  induction before with
  | start => simp
  | accept before step found fresh idx valid ih =>
    intro binding present
    rcases List.mem_cons.mp present with rfl | prior
    · exact ⟨_, idx, (accepted_iff reads _ _ _).1 valid⟩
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
#print axioms Feelite.PrepareInput.accepted_without_traversal
