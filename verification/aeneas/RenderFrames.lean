import RenderValue

namespace Feelite.RenderFrames

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
open PowerBudgetExtract.eval.state (Evaluation)
open RenderText (Bytes limit AppendsReturn Continues writeCalls)
open PublicClassificationSpecIndependent (Publishable signedValue)
open DecimalTextRenderingSpec (Plain)

noncomputable section

abbrev Iter := core.slice.iter.Iter Entry

structure Library : Prop extends RenderValue.Library where
  view : ∀ {α : Type} (a : Arc α),
    alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val
  nil : ∀ s : Slice Value, s.val = [] → core.slice.Slice.split_first s = .ok none
  cons : ∀ (s : Slice Value) v vs, s.val = v :: vs →
    ∃ t, core.slice.Slice.split_first s = .ok (some (v, t)) ∧ t.val = vs

def Valid (r : StringRendering) : Prop :=
  r.text.utf8ByteSize ≤ RenderText.capacity r

def Emitted (r : StringRendering) (s : RenderStep) (y : String) (v : alloc.vec.Vec RenderStep)
    (calls : List (String × Str)) : Prop :=
  if r.text.utf8ByteSize + y.utf8ByteSize ≤ RenderText.capacity r then
    Continues (AppendsReturn calls) (r.advance s) (.ok (.Ok (), {r with pending := v, text := r.text ++ y}))
  else ∃ z, Continues (AppendsReturn calls) (r.advance s) (.ok (.Err (.Failure (limit r.span)), z))

def after (state : Evaluation) (r : StringRendering) (y : String) :=
  if r.text.utf8ByteSize + y.utf8ByteSize ≤ RenderText.capacity r then
    render_string_loop r.span state {r with text := r.text ++ y}
  else .ok (.Err (.Failure (limit r.span)), state)

theorem forward (T : Type) (e : EvaluationFailure) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame EvaluationFailure) (.Err e) =
      .ok (core.result.Result.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  exact Std.bind_ok e (fun ef => .ok (core.result.Result.Err (T := T) ef))

theorem popped (lib : Library) (state : Evaluation) (r : StringRendering) (s : RenderStep)
    (v stack : alloc.vec.Vec RenderStep)
    (top : stack.val = r.pending.val ++ [s]) (y : String) {calls} (step : Emitted r s y v calls) :
    Continues (AppendsReturn calls) (render_string_loop r.span state {r with pending := stack})
      (after state {r with pending := v} y) := by
  have pop := lib.pop stack s r.pending top
  cases r
  unfold Emitted RenderText.capacity at step
  rw [render_string_loop, loop.eq_1]
  simp only [render_string_loop.body, pop, Std.uncurry_apply_pair, Std.bind_ok]
  unfold after RenderText.capacity
  split at step
  · rename_i h
    rw [ite_eq_left h]
    intro out
    simp only [Std.bind_assoc, step.bind, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  · rename_i h
    obtain ⟨z, err⟩ := step
    rw [ite_eq_right h]
    intro out
    simp only [Std.bind_assoc, err.bind, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, forward]

abbrev Calls := String → Nat → List (String × Str)

def following (y : String) (tail : Calls) (x : String) (cap : Nat) : List (String × Str) :=
  if x.utf8ByteSize + y.utf8ByteSize ≤ cap then tail (x ++ y) cap else []

def thenCalls (y : String) (first tail : Calls) (x : String) (cap : Nat) : List (String × Str) :=
  first x cap ++ following y tail x cap

theorem follow (state : Evaluation) (r : StringRendering) (b : alloc.vec.Vec RenderStep) (y z : String)
    (calls : Calls) (run : (r.text ++ y).utf8ByteSize ≤ RenderText.capacity r →
      Continues (AppendsReturn (calls (r.text ++ y) (RenderText.capacity r)))
        (render_string_loop r.span state {r with text := r.text ++ y})
        (after state {r with pending := b, text := r.text ++ y} z)) :
    Continues (AppendsReturn (following y calls r.text (RenderText.capacity r)))
      (after state r y) (after state {r with pending := b} (y ++ z)) := by
  by_cases h : r.text.utf8ByteSize + y.utf8ByteSize ≤ RenderText.capacity r
  · have next := run (by simpa using h)
    simp only [following, after, ite_eq_left h]
    simpa only [after, RenderText.capacity, String.utf8ByteSize_append,
      String.append_assoc, Nat.add_assoc] using next
  · have bad : ¬r.text.utf8ByteSize + (y ++ z).utf8ByteSize ≤ RenderText.capacity {r with pending := b} := by
      change ¬r.text.utf8ByteSize + (y ++ z).utf8ByteSize ≤ RenderText.capacity r
      rw [String.utf8ByteSize_append]
      omega
    simp only [following, after, ite_eq_right h, ite_eq_right bad, Continues, AppendsReturn, true_and,
      iff_self, implies_true]

theorem literal (y : String) (h : y.toByteArray.size ≤ U32.max) : Bytes (toStr y h) y := by
  simp only [Bytes, toStr, Slice.from_val, List.map_map, String.toUTF8_eq_toByteArray, BoundaryCommon.toList_eq]
  rfl

theorem single (r : StringRendering) (s : RenderStep) (y : String) (piece : Str)
    (run : Continues (AppendsReturn (writeCalls r piece y)) (r.advance s) (.ok (RenderText.outcome r y))) :
    Emitted r s y r.pending (writeCalls r piece y) := by
  unfold Emitted
  unfold RenderText.outcome at run
  split at run
  · rename_i h
    rw [ite_eq_left h]
    exact run
  · rename_i h
    rw [ite_eq_right h]
    exact ⟨_, run⟩

theorem next (it : Iter) (e : Entry) (es : List Entry) (rows : it.slice.val.drop it.i = e :: es) :
    core.slice.iter.IteratorSliceIter.next it = .ok (some e, {it with i := it.i + 1}) ∧
      it.slice.val.drop (it.i + 1) = es := by
  have available : it.i < it.slice.val.length := by
    have eq := congrArg List.length rows
    rw [List.length_drop, List.length_cons] at eq
    omega
  have hd := congrArg List.head? rows
  have same : it.slice.val[it.i] = e := by simpa [List.head?_drop, available] using hd
  constructor
  · rw [core.slice.iter.IteratorSliceIter.next, dite_eq_left (by simpa using available)]
    simp
    exact same
  · rw [← List.drop_drop, rows]; rfl

theorem done (it : Iter) (rows : it.slice.val.drop it.i = []) :
    core.slice.iter.IteratorSliceIter.next it = .ok (none, it) := by
  have eq := congrArg List.length rows
  rw [List.length_drop, List.length_nil] at eq
  rw [core.slice.iter.IteratorSliceIter.next, dite_eq_right (by simp; omega)]

def Runs (s : RenderStep) (frames : Nat) (word : String) (calls : Calls) : Prop :=
  ∀ (state : Evaluation) (r : StringRendering) (stack : alloc.vec.Vec RenderStep),
    stack.val = r.pending.val ++ [s] → Valid r → r.pending.val.length + frames ≤ Usize.max →
    Continues (AppendsReturn (calls r.text (RenderText.capacity r)))
      (render_string_loop r.span state {r with pending := stack}) (after state r word)

theorem leaf (lib : Library) {s : RenderStep} {y : String} {frames : Nat} {calls : Calls}
    (step : ∀ r : StringRendering, Valid r → Emitted r s y r.pending (calls r.text (RenderText.capacity r))) :
    Runs s frames y calls := by
  intro state r stack top small _
  exact popped lib state r s r.pending stack top y (step r small)

theorem descend (lib : Library) {s next : RenderStep} {x y : String} {frames : Nat} {first rest : Calls}
    (step : ∀ r : StringRendering, Valid r → r.pending.val.length < Usize.max →
      ∃ v : alloc.vec.Vec RenderStep, v.val = r.pending.val ++ [next] ∧
        Emitted r s x v (first r.text (RenderText.capacity r)))
    (tail : Runs next frames y rest) : Runs s (max 1 frames) (x ++ y) (thenCalls x first rest) := by
  intro state r stack top small space
  obtain ⟨v, eq, run⟩ := step r small (by omega)
  have later := follow state {r with pending := v} r.pending x y rest (fun h =>
    tail state {r with text := r.text ++ x} v eq h (by
      change r.pending.val.length + frames ≤ Usize.max
      omega))
  exact (popped lib state r s v stack top x run).trans later

def Adds (r : StringRendering) (s : RenderStep) (x : String)
    (next : RenderStep) (child : Value) (calls : Calls) : Prop :=
  ∃ a b : alloc.vec.Vec RenderStep, a.val = r.pending.val ++ [next] ∧ b.val = a.val ++ [.Value child] ∧
    Emitted r s x b (calls r.text (RenderText.capacity r))

def visitFrames (child tail : Nat) := max (max 2 (1 + child)) tail

theorem visit (lib : Library) {s next : RenderStep} {child : Value} {x y z : String} {cf tf : Nat}
    {calls children rest : Calls}
    (step : ∀ r, Valid r → r.pending.val.length + 2 ≤ Usize.max → Adds r s x next child calls)
    (item : Runs (.Value child) cf y children) (tail : Runs next tf z rest) :
    Runs s (visitFrames cf tf) (x ++ (y ++ z)) (thenCalls x calls (thenCalls y children rest)) := by
  intro state r stack top small space
  unfold visitFrames at space
  obtain ⟨a, b, ea, eb, run⟩ := step r small (by omega)
  have next (h : (r.text ++ x).utf8ByteSize ≤ RenderText.capacity r) := by
    have first := item state {r with pending := a, text := r.text ++ x} b eb h (by
      simp only [ea, List.length_append, List.length_cons, List.length_nil]
      omega)
    have last := follow state {r with pending := a, text := r.text ++ x} r.pending y z rest
      (fun h' => tail state {r with text := (r.text ++ x) ++ y} a ea h' (by
        change r.pending.val.length + tf ≤ Usize.max
        omega))
    exact first.trans last
  have later := follow state {r with pending := b} r.pending x (y ++ z) (thenCalls y children rest) next
  exact (popped lib state r s b stack top x run).trans later

theorem push (r : StringRendering) (t : RenderStep) (room : r.pending.val.length < Usize.max) :
    ∃ v : alloc.vec.Vec RenderStep, alloc.vec.Vec.push r.pending t = .ok v ∧ v.val = r.pending.val ++ [t] := by
  obtain ⟨v, run, eq⟩ := DivisionProof.checked (alloc.vec.Vec.push_spec r.pending t room)
  exact ⟨v, run, by simpa using eq⟩

theorem pushPair (r : StringRendering) (next : RenderStep) (child : Value)
    (room : r.pending.val.length + 2 ≤ Usize.max) :
    ∃ a b : alloc.vec.Vec RenderStep, a.val = r.pending.val ++ [next] ∧ b.val = a.val ++ [.Value child] ∧
      alloc.vec.Vec.push r.pending next = .ok a ∧ alloc.vec.Vec.push a (.Value child) = .ok b := by
  obtain ⟨a, first, eq⟩ := push r next (by omega)
  have fits : a.val.length < Usize.max := by
    rw [eq, List.length_append]
    change r.pending.val.length + 1 < Usize.max
    omega
  obtain ⟨b, second, entries⟩ := DivisionProof.checked (alloc.vec.Vec.push_spec a (.Value child) fits)
  exact ⟨a, b, eq, by simpa using entries, first, second⟩

end
end Feelite.RenderFrames
