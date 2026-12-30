import RenderFrames

namespace Feelite.RenderContainers

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
open RenderText (Bytes limit)
open PublicClassificationSpecIndependent (Publishable signedValue)
open DecimalTextRenderingSpec (Plain)

noncomputable section

open RenderFrames

def slice {α : Type} (c : Collection α) : Slice α := alloc.vec.Vec.deref c.rows.val.rows

theorem view (lib : Library) {α : Type} (c : Collection α) :
    c.as_slice = .ok (slice c) := by
  simp only [Collection.as_slice, lib.view, Std.bind_ok, slice]

def sep (more : Bool) : String := if more then ", " else ""
def endList (more : Bool) : String := if more then " ]" else "]"
def endContext (more : Bool) : String := if more then " }" else "}"

theorem list (lib : Library) (text : PowerDiagnostics.Text) (c : Collection Value) (y : String)
    (tail : Runs (.List (slice c) false) 1 y) :
    Runs (.Value (.List c)) 0 ("[ " ++ y) := by
  refine descend lib (by decide +kernel) ?_ tail
  intro r h
  obtain ⟨v, add, eq⟩ := push r (.List (slice c) false) h
  refine ⟨v, eq, ?_⟩
  have run := RenderText.write lib.toBuffer text r (toStr "[ ") _ (literal _ _) h.1
  unfold RenderText.outcome at run
  unfold Emitted
  split at run
  · rename_i fits
    rw [ite_eq_left fits]
    simp only [StringRendering.advance, run, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, view lib, add]
  · rename_i full
    rw [ite_eq_right full]
    exact ⟨r, by simp only [StringRendering.advance, run, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, forward]⟩

theorem context (lib : Library) (text : PowerDiagnostics.Text) (c : Collection Entry) (y : String)
    (tail : Runs (.Context ⟨slice c, 0⟩ false) 1 y) :
    Runs (.Value (.Context c)) 0 ("{ " ++ y) := by
  refine descend lib (by decide +kernel) ?_ tail
  intro r h
  obtain ⟨v, add, eq⟩ := push r (.Context ⟨slice c, 0⟩ false) h
  refine ⟨v, eq, ?_⟩
  have run := RenderText.write lib.toBuffer text r (toStr "{ ") _ (literal _ _) h.1
  unfold RenderText.outcome at run
  unfold Emitted
  split at run
  · rename_i fits
    rw [ite_eq_left fits]
    simp only [StringRendering.advance, run, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, view lib, core.slice.Slice.iter, add]
  · rename_i full
    rw [ite_eq_right full]
    exact ⟨r, by simp only [StringRendering.advance, run, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, forward]⟩

theorem listEnd (lib : Library) (text : PowerDiagnostics.Text) (s : Slice Value) (more : Bool)
    (done : s.val = []) : Runs (.List s more) 1 (endList more) := by
  apply leaf lib
  intro r h
  apply single
  cases more
  · simp [StringRendering.advance, lib.nil s done, endList]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) h.1
  · simp [StringRendering.advance, lib.nil s done, endList]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) h.1

theorem contextEnd (lib : Library) (text : PowerDiagnostics.Text) (it : Iter) (more : Bool)
    (finish : it.slice.val.drop it.i = []) : Runs (.Context it more) 1 (endContext more) := by
  apply leaf lib
  intro r h
  apply single
  cases more
  · simp [StringRendering.advance, done it finish, endContext]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) h.1
  · simp [StringRendering.advance, done it finish, endContext]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) h.1

theorem item (lib : Library) (text : PowerDiagnostics.Text) (s : Slice Value) (more : Bool)
    (v : Value) (vs : List Value) (y z : String) (rows : s.val = v :: vs)
    (child : Runs (.Value v) 0 y) (tail : ∀ t : Slice Value, t.val = vs → Runs (.List t true) 1 z) :
    Runs (.List s more) 1 (sep more ++ (y ++ z)) := by
  obtain ⟨t, first, ht⟩ := lib.cons s v vs rows
  refine visit lib ?_ child (tail t ht)
  intro r h
  obtain ⟨a,b,ea,eb,ha,hb⟩ := pushPair r (.List t true) v h
  refine ⟨a,b,ea,eb,?_⟩
  cases more
  · simp [Emitted, sep, StringRendering.advance, first, ha, hb, h.1]
  · have run := RenderText.write lib.toBuffer text r (toStr ", ") _ (literal _ _) h.1
    unfold RenderText.outcome at run
    simp only [Emitted, sep, ↓reduceIte]
    split at run
    · rename_i fits
      rw [ite_eq_left fits]
      simp only [StringRendering.advance, first, run, Std.bind_ok, Std.uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, ha, hb]
    · rename_i full
      rw [ite_eq_right full]
      exact ⟨r, by simp only [StringRendering.advance, first, run, Std.uncurry_apply_pair, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, forward]⟩

def label (more : Bool) (key : String) := (sep more ++ key) ++ " : "

theorem field (lib : Library) (text : PowerDiagnostics.Text) (it : Iter) (more : Bool)
    (k : Arc Str) (v : Value) (vs : List Entry) (key y z : String)
    (rows : it.slice.val.drop it.i = .mk k v :: vs) (keyBytes : Bytes k.val key)
    (child : Runs (.Value v) 0 y)
    (tail : ∀ t : Iter, t.slice.val.drop t.i = vs → Runs (.Context t true) 1 z) :
    Runs (.Context it more) 1 (label more key ++ (y ++ z)) := by
  obtain ⟨first, ht⟩ := RenderFrames.next it _ _ rows
  let t : Iter := {it with i := it.i + 1}
  refine visit lib ?_ child (tail t ht)
  intro r h
  obtain ⟨a,b,ea,eb,ha,hb⟩ := pushPair r (.Context t true) v h
  refine ⟨a,b,ea,eb,?_⟩
  have comma := RenderText.write lib.toBuffer text r (toStr ", ") _ (literal _ _) h.1
  unfold RenderText.outcome at comma
  unfold Emitted
  by_cases fits : (r.text ++ sep more).utf8ByteSize ≤ 65536
  · let p := { r with text := r.text ++ sep more }
    have hk := RenderText.write lib.toBuffer text p k.val key keyBytes fits
    have hc : more = true → r.write (toStr ", ") = .ok (.Ok (), p) := by
      intro hmore
      subst more
      rw [comma, ite_eq_left (by simpa [sep] using fits)]
      rfl
    unfold RenderText.outcome at hk
    split at hk
    · rename_i keyFits
      let q := { p with text := p.text ++ key }
      have hc' : q.text.utf8ByteSize ≤ 65536 := by simpa [q] using keyFits
      have mark := RenderText.write lib.toBuffer text q (toStr " : ") _ (literal _ _) hc'
      unfold RenderText.outcome at mark
      split at mark
      · rename_i small
        rw [ite_eq_left (by simpa [label, q, p, Nat.add_assoc] using small)]
        cases more <;>
          simp [p, q, sep, String.append_assoc] at hc hk mark <;>
          simp [StringRendering.advance, first, hc, lib.view, hk, mark, ha, hb, t, sep, label,
            core.result.Result.Insts.CoreOpsTry.branch, String.append_assoc]
      · rename_i full
        rw [ite_eq_right (by simpa [label, q, p, Nat.add_assoc] using full)]
        refine ⟨q, ?_⟩
        cases more <;>
          simp [p, q, sep] at hc hk mark ⊢ <;>
          simp [StringRendering.advance, first, hc, lib.view, hk, mark,
            core.result.Result.Insts.CoreOpsTry.branch, forward]
    · rename_i full
      rw [ite_eq_right (by
        simp only [p, String.utf8ByteSize_append] at full
        simp only [label, String.utf8ByteSize_append]; omega)]
      refine ⟨p, ?_⟩
      cases more <;>
        simp [p, sep] at hc hk ⊢ <;>
        simp [StringRendering.advance, first, hc, lib.view, hk,
          core.result.Result.Insts.CoreOpsTry.branch, forward]
  · rw [ite_eq_right (by
      simp only [String.utf8ByteSize_append] at fits
      simp only [label, String.utf8ByteSize_append]; omega)]
    cases more
    · exact (fits (by simpa [sep] using h.1)).elim
    · rw [ite_eq_right (by simpa [sep] using fits)] at comma
      exact ⟨r, by simp [StringRendering.advance, first, comma, core.result.Result.Insts.CoreOpsTry.branch, forward]⟩

end
end Feelite.RenderContainers
