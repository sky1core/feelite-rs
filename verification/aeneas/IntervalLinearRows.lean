import IntervalRowValue
import IntervalMeasurement

open Aeneas Aeneas.Std

namespace Feelite.IntervalRows

open OperandCall.value (Value Collection)
open PowerBudgetExtract.eval.state (Evaluation)
open feelite.number (Number)
open feelite.diagnostic (Span)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open LinearIntervalExtract.eval.source_eval (Iteration)
open LinearIntervalExtract.iteration.iteration_output (Size)
open StackExtract.value (DepthLimit)
open IntervalInstructions (Outcome)
open IntervalBuilder (Owned Shared depthFailure memoryFailure MemorySizes)
open private debit_value from IntervalBuilder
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
  ∀ (_text : PowerDiagnostics.Text) (_option : ModeLayout.MemoryOption)
    (s : Evaluation) (width : Usize) (_width : LinearIntervalExtract.core.mem.size_of Value = .ok width)
    (_positive : 0 < width.val)
    (row : Iteration) (output : ListBuilder) (v : Value) (size : Size) (span : Span)
    (_list : row.result = .List output) (_valid : Valid output.values output.logical_size)
    (_allocated : output.values.val.length + s.memory_remaining.val ≤ Usize.max)
    (_measured : Measured v) (_check : output.logical_size.check_value v = .ok (.Ok (), size))
    (cursor hi : I64) (_running : row.cursor = .Inclusive cursor hi)
    (_lower : -(10 ^ 18 : Int) < cursor.val) (_upper : hi.val < 10 ^ 18) (_more : cursor.val ≤ hi.val),
    match s.memory_remaining.checked_sub width with
    | none =>
      row.record s span v = .ok (.Err (memoryFailure span), {row with result := .List ⟨output.values, size⟩}, s)
    | some left =>
      ∃ room : IntervalMeasurement.room output.values,
        let next := saved output v size room
        ∃ item queued increment, Valid next.values next.logical_size ∧
          IntervalCursor.Encodes item cursor.val ∧ IntervalCursor.Exact item cursor ∧
          row.record s span v =
            .ok (.Ok false, {row with result := .List next}, {s with memory_remaining := left}) ∧
          ({row with result := .List next} : Iteration).next = .ok (some (.Number item), queued) ∧
          queued.result = .List next ∧ queued.cursor = .Inclusive increment hi ∧ increment.val = cursor.val + 1

theorem advance : Checks.advance := by
  intro abs text option s width hWidth positive row output v size span list valid allocated measured check
    cursor hi running lower upper more
  cases paid : s.memory_remaining.checked_sub width
  · exact IntervalList.record_memory_refused s s row output span v size width _
      list check hWidth (ModeLayout.memory_refused text option s span (toStr "for") width paid)
  rename_i left
  have debit := debit_value paid
  have room : IntervalMeasurement.room output.values := by unfold IntervalMeasurement.room; omega
  let next := saved output v size room
  obtain ⟨item, queued, increment, encoded, built, bumped, position, same, moved⟩ :=
    IntervalCursor.advance abs {row with result := .List next} cursor hi running lower upper more
  exact ⟨room, item, queued, increment, (grow output v size room valid measured check).1, encoded,
    IntervalCursor.exact_value abs cursor item built,
    IntervalList.record s _ row output span v size next.values width list check hWidth
      (ModeLayout.memory_admitted option s span (toStr "for") width left paid) (append output.values v room),
    moved, same, position, bumped⟩

def Checks.limit : Prop :=
  ∀ (_text : PowerDiagnostics.Text) (s : Evaluation) (row : Iteration) (output : ListBuilder)
    (span : Span) (v : Value) (size : Size) (reason : DepthLimit)
    (_list : row.result = .List output)
    (_check : output.logical_size.check_value v = .ok (.Err reason, size)),
    row.record s span v = .ok (.Err (depthFailure span), {row with result := .List ⟨output.values, size⟩}, s)

theorem limit : Checks.limit := by
  intro text s row output span v size reason list check
  exact IntervalList.record_depth_refused s row output span v size reason _ list check (IntervalBuilder.diagnose text span)

def Checks.complete : Prop :=
  ∀ (_share : Shared) (_text : PowerDiagnostics.Text) (_option : ModeLayout.MemoryOption)
    (header width : Usize) (_sizes : MemorySizes header width) (s : Evaluation)
    (row : Iteration) (out : ListBuilder) (v : Value) (size : Size)
    (span : Span) (_list : row.result = .List out) (_valid : Valid out.values out.logical_size)
    (_allocated : out.values.val.length + s.memory_remaining.val ≤ Usize.max)
    (_measured : Measured v) (_check : out.logical_size.check_value v = .ok (.Ok (), size))
    (cursor hi : I64) (_running : row.cursor = .Inclusive cursor hi) (_past : hi.val < cursor.val),
    match s.memory_remaining.checked_sub width with
    | none => row.record s span v = .ok (.Err (memoryFailure span), {row with result := .List ⟨out.values, size⟩}, s)
    | some left =>
      ∃ room : IntervalMeasurement.room out.values,
        let next := saved out v size room
        let recorded := {row with result := .List next}
        let state := {s with memory_remaining := left}
        row.record s span v = .ok (.Ok false, recorded, state) ∧
        recorded.next = .ok (none, recorded) ∧
        match left.checked_sub header with
        | none => recorded.finish state span = .ok (.Err (memoryFailure span), state)
        | some final =>
          ∃ c : Collection Value, Owned next.values next.logical_size c ∧
            recorded.finish state span = .ok (.Ok (.List c), {s with memory_remaining := final})

theorem complete : Checks.complete := by
  intro share text option header width sizes s row out v size span list valid allocated measured check cursor hi running past
  cases paid : s.memory_remaining.checked_sub width
  · exact IntervalList.record_memory_refused s s row out span v size width _
      list check sizes.element (ModeLayout.memory_refused text option s span (toStr "for") width paid)
  rename_i left
  have debit := debit_value paid
  have positive := sizes.elementPositive
  have room : IntervalMeasurement.room out.values := by unfold IntervalMeasurement.room; omega
  let next := saved out v size room
  let state := {s with memory_remaining := left}
  let recorded := {row with result := .List next}
  refine ⟨room,
    IntervalList.record s state row out span v size next.values width list check sizes.element
      (ModeLayout.memory_admitted option s span (toStr "for") width left paid) (append out.values v room),
    IntervalCursor.stop _ cursor hi running past, ?_⟩
  rw [IntervalList.finish state recorded next span rfl]
  cases backing : left.checked_sub header
  · exact ModeLayout.list_backing_refused text option
      ListBuilder.finish.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout
      state span (toStr "for") 0#usize (next.values, next.logical_size) header sizes.backing backing
  rename_i final
  have headerDebit := debit_value backing
  have overhead := sizes.headerPositive
  have newLen : next.values.val.length = out.values.val.length + 1 := by simp [next, saved, extend]
  have physical : next.values.val.length < Usize.max := by omega
  obtain ⟨layout, height⟩ := grow out v size room valid measured check
  have fits : Fits next.values next.logical_size := by
    refine ⟨?_, height⟩
    have items := layout.1
    change min Usize.max (next.values.val.length + 1) ≤ next.logical_size.layout.usage.items.val at items
    rw [min_eq_right (by omega)] at items
    change next.values.val.length < next.logical_size.layout.usage.items.val
    omega
  obtain ⟨c, owned, built⟩ := finish share out v size room fits
  have shallow : next.logical_size.layout.height ≤ StackExtract.limits.MAX_VALUE_DEPTH := layout.2
  have depth : StackExtract.value.ValueLayout.check_depth next.logical_size.layout = .ok (.Ok ()) := by
    simp only [StackExtract.value.ValueLayout.check_depth, not_lt.mpr shallow, ↓reduceIte]
  exact ⟨c, owned, IntervalBuilder.finish_list option state span header width final sizes next c backing depth built⟩

end
end Feelite.IntervalRows

#print axioms Feelite.IntervalRows.initial
#print axioms Feelite.IntervalRows.advance
#print axioms Feelite.IntervalRows.limit
#print axioms Feelite.IntervalRows.complete
