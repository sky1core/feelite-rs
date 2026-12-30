import IntervalRowValue
import IntervalMeasurement

open Aeneas Aeneas.Std

namespace Feelite.IntervalRows

open OperandCall.value (Value Collection)
open feelite.number (Number)
open feelite.diagnostic (Span)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open LinearIntervalExtract.eval.source_eval (Iteration)
open LinearIntervalExtract.iteration.iteration_output (Size)
open StackExtract.value (SizeLimit)
open IntervalInstructions (Outcome)
open IntervalBuilder (Owned Shared limited)
open IntervalMeasurement (Valid Measured Fits saved extend append grow finish)

noncomputable section

def Checks.initial : Prop :=
  IntervalBuilder.empty.values.val = [] ∧
    0 < IntervalBuilder.empty.logical_size.layout.usage.items.val ∧
    IntervalBuilder.empty.logical_size.layout.usage.items.val < Usize.max ∧
    ListBuilder.new = .ok IntervalBuilder.empty

theorem initial : Checks.initial :=
  ⟨rfl, by decide, by change (1#usize).val < Usize.max; scalar_tac, IntervalBuilder.initial⟩

def Checks.advance : Prop :=
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ (row : Iteration) (output : ListBuilder) (v : Value) (size : Size) (span : Span)
    (_list : row.result = .List output) (valid : Valid output.values output.logical_size)
    (_measured : Measured v) (_check : output.logical_size.check_value v = .ok (.Ok (), size))
    (cursor hi : I64) (_running : row.cursor = .Inclusive cursor hi)
    (_lower : -(10 ^ 18 : Int) < cursor.val) (_upper : hi.val < 10 ^ 18) (_more : cursor.val ≤ hi.val),
    let next := saved output v size (valid.1.trans valid.2)
    ∃ item queued increment, Valid next.values next.logical_size ∧
      IntervalCursor.Encodes item cursor.val ∧ IntervalCursor.Exact item cursor ∧
      row.record span v = .ok (.Ok false, {row with result := .List next}) ∧
      ({row with result := .List next} : Iteration).next = .ok (some (.Number item), queued) ∧
      queued.result = .List next ∧ queued.cursor = .Inclusive increment hi ∧ increment.val = cursor.val + 1

theorem advance : Checks.advance := by
  intro abs row output v size span list valid measured check cursor hi running lower upper more next
  have room := valid.1.trans valid.2
  obtain ⟨item, queued, increment, encoded, built, bumped, position, same, moved⟩ :=
    IntervalCursor.advance abs {row with result := .List next} cursor hi running lower upper more
  exact ⟨item, queued, increment, (grow output v size room valid measured check).1, encoded,
    IntervalCursor.exact_value abs cursor item built,
    IntervalList.record row output span v size next.values list check (append output.values v room),
    moved, same, position, bumped⟩

def Checks.limit : Prop :=
  ∀ (_text : PowerDiagnostics.Text) (row : Iteration) (output : ListBuilder)
    (span : Span) (v : Value) (size : Size) (reason : SizeLimit)
    (_list : row.result = .List output)
    (_check : output.logical_size.check_value v = .ok (.Err reason, size)),
    row.record span v = .ok (.Err (limited span reason), {row with result := .List ⟨output.values, size⟩})

theorem limit : Checks.limit := by
  intro text row output span v size reason list check
  exact IntervalList.record_limit row output span v size reason _ list check (IntervalBuilder.diagnose text span reason)

def Checks.complete : Prop :=
  ∀ (_share : Shared) (row : Iteration) (out : ListBuilder) (v : Value) (size : Size)
    (span : Span) (_list : row.result = .List out) (valid : Valid out.values out.logical_size)
    (_measured : Measured v) (_check : out.logical_size.check_value v = .ok (.Ok (), size))
    (cursor hi : I64) (_running : row.cursor = .Inclusive cursor hi) (_past : hi.val < cursor.val),
    let next := saved out v size (valid.1.trans valid.2)
    ∃ c : Collection Value, Owned next.values next.logical_size c ∧
      row.record span v = .ok (.Ok false, {row with result := .List next}) ∧
      ({row with result := .List next} : Iteration).next = .ok (none, {row with result := .List next}) ∧
      ({row with result := .List next} : Iteration).finish = .ok (.List c)

theorem complete : Checks.complete := by
  intro share row out v size span list valid measured check cursor hi running past next
  have room := valid.1.trans valid.2
  obtain ⟨growFits, height⟩ := grow out v size room valid measured check
  have fits : Fits next.values next.logical_size :=
    ⟨by change (extend out.values v room).len.val < size.layout.usage.items.val
        simpa using growFits.1, height⟩
  obtain ⟨c, owned, built⟩ := finish share out v size room fits
  exact ⟨c, owned, IntervalList.record row out span v size next.values list check (append out.values v room),
    IntervalCursor.stop _ cursor hi running past, IntervalList.finish _ next c rfl built⟩

end
end Feelite.IntervalRows

#print axioms Feelite.IntervalRows.initial
#print axioms Feelite.IntervalRows.advance
#print axioms Feelite.IntervalRows.limit
#print axioms Feelite.IntervalRows.complete
