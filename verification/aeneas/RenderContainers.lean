import RenderFrames

namespace Feelite.RenderContainers

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
open RenderText (Bytes limit AppendsReturn Continues writeCalls appendCalls)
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

def endListCalls (more : Bool) : Calls :=
  if more then appendCalls (toStr " ]") " ]" else appendCalls (toStr "]") "]"

def endContextCalls (more : Bool) : Calls :=
  if more then appendCalls (toStr " }") " }" else appendCalls (toStr "}") "}"

def sepCalls (more : Bool) : Calls :=
  if more then appendCalls (toStr ", ") ", " else fun _ _ => []

theorem list (lib : Library) (text : PowerDiagnostics.Text) (c : Collection Value) (y : String)
    (tail : Runs (.List (slice c) false) frames y rest) :
    Runs (.Value (.List c)) (max 1 frames) ("[ " ++ y)
      (thenCalls "[ " (appendCalls (toStr "[ ") "[ ") rest) := by
  refine descend lib ?_ tail
  intro r h room
  obtain ⟨v, add, eq⟩ := push r (.List (slice c) false) room
  refine ⟨v, eq, ?_⟩
  have run := RenderText.write lib.toBuffer text r (toStr "[ ") _ (literal _ _) (h.trans (RenderText.capacity_le _))
  unfold RenderText.outcome at run
  unfold Emitted
  split at run
  · rename_i fits
    rw [ite_eq_left fits]
    intro out
    simp only [StringRendering.advance, run.bind, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, view lib, add]
  · rename_i full
    rw [ite_eq_right full]
    exact ⟨r, fun out => by simp only [StringRendering.advance, run.bind, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, forward]⟩

theorem context (lib : Library) (text : PowerDiagnostics.Text) (c : Collection Entry) (y : String)
    (tail : Runs (.Context ⟨slice c, 0⟩ false) frames y rest) :
    Runs (.Value (.Context c)) (max 1 frames) ("{ " ++ y)
      (thenCalls "{ " (appendCalls (toStr "{ ") "{ ") rest) := by
  refine descend lib ?_ tail
  intro r h room
  obtain ⟨v, add, eq⟩ := push r (.Context ⟨slice c, 0⟩ false) room
  refine ⟨v, eq, ?_⟩
  have run := RenderText.write lib.toBuffer text r (toStr "{ ") _ (literal _ _) (h.trans (RenderText.capacity_le _))
  unfold RenderText.outcome at run
  unfold Emitted
  split at run
  · rename_i fits
    rw [ite_eq_left fits]
    intro out
    simp only [StringRendering.advance, run.bind, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, view lib, core.slice.Slice.iter, add]
  · rename_i full
    rw [ite_eq_right full]
    exact ⟨r, fun out => by simp only [StringRendering.advance, run.bind, Std.uncurry_apply_pair, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, forward]⟩

theorem listEnd (lib : Library) (text : PowerDiagnostics.Text) (s : Slice Value) (more : Bool)
    (done : s.val = []) : Runs (.List s more) 1 (endList more) (endListCalls more) := by
  apply leaf lib
  intro r h
  cases more
  · apply single _ _ _ (toStr "]")
    simp only [StringRendering.advance, lib.nil s done, endList, Std.bind_ok]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _))
  · apply single _ _ _ (toStr " ]")
    simp only [StringRendering.advance, lib.nil s done, endList, Std.bind_ok]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _))

theorem contextEnd (lib : Library) (text : PowerDiagnostics.Text) (it : Iter) (more : Bool)
    (finish : it.slice.val.drop it.i = []) : Runs (.Context it more) 1 (endContext more) (endContextCalls more) := by
  apply leaf lib
  intro r h
  cases more
  · apply single _ _ _ (toStr "}")
    simp only [StringRendering.advance, done it finish, endContext, Std.bind_ok]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _))
  · apply single _ _ _ (toStr " }")
    simp only [StringRendering.advance, done it finish, endContext, Std.bind_ok]
    exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _))

theorem item (lib : Library) (text : PowerDiagnostics.Text) (s : Slice Value) (more : Bool)
    (v : Value) (vs : List Value) (y z : String) (rows : s.val = v :: vs)
    (child : Runs (.Value v) cf y children) (tail : ∀ t : Slice Value, t.val = vs → Runs (.List t true) tf z rest) :
    Runs (.List s more) (visitFrames cf tf) (sep more ++ (y ++ z))
      (thenCalls (sep more) (sepCalls more) (thenCalls y children rest)) := by
  obtain ⟨t, first, ht⟩ := lib.cons s v vs rows
  refine visit lib ?_ child (tail t ht)
  intro r h room
  obtain ⟨a,b,ea,eb,ha,hb⟩ := pushPair r (.List t true) v room
  refine ⟨a, b, ea, eb, ?_⟩
  cases more
  · simp [Emitted, sep, sepCalls, StringRendering.advance, first, ha, hb, Valid, Continues, AppendsReturn] at h ⊢
    exact h
  · have run := RenderText.write lib.toBuffer text r (toStr ", ") _ (literal _ _) (h.trans (RenderText.capacity_le _))
    unfold RenderText.outcome at run
    simp only [Emitted, sep, sepCalls, ↓reduceIte]
    split at run
    · rename_i fits
      rw [ite_eq_left fits]
      intro out
      simp only [StringRendering.advance, first, run.bind, Std.bind_ok, Std.uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, ha, hb]
    · rename_i full
      rw [ite_eq_right full]
      exact ⟨r, fun out => by simp only [StringRendering.advance, first, run.bind, Std.uncurry_apply_pair, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, forward]⟩

def label (more : Bool) (key : String) := (sep more ++ key) ++ " : "

def labelCalls (more : Bool) (s : Str) (key : String) : Calls :=
  thenCalls (sep more) (sepCalls more)
    (thenCalls key (appendCalls s key) (appendCalls (toStr " : ") " : "))

theorem field (lib : Library) (text : PowerDiagnostics.Text) (it : Iter) (more : Bool)
    (k : Arc Str) (v : Value) (vs : List Entry) (key y z : String)
    (rows : it.slice.val.drop it.i = .mk k v :: vs) (keyBytes : Bytes k.val key)
    (child : Runs (.Value v) cf y children)
    (tail : ∀ t : Iter, t.slice.val.drop t.i = vs → Runs (.Context t true) tf z rest) :
    Runs (.Context it more) (visitFrames cf tf) (label more key ++ (y ++ z))
      (thenCalls (label more key) (labelCalls more k.val key) (thenCalls y children rest)) := by
  obtain ⟨first, ht⟩ := RenderFrames.next it _ _ rows
  let t : Iter := {it with i := it.i + 1}
  refine visit lib ?_ child (tail t ht)
  intro r h room
  obtain ⟨a,b,ea,eb,ha,hb⟩ := pushPair r (.Context t true) v room
  refine ⟨a, b, ea, eb, ?_⟩
  have comma := RenderText.write lib.toBuffer text r (toStr ", ") _ (literal _ _) (h.trans (RenderText.capacity_le _))
  unfold RenderText.outcome at comma
  by_cases fits : (r.text ++ sep more).utf8ByteSize ≤ RenderText.capacity r
  · let p := { r with text := r.text ++ sep more }
    let commaCalls := sepCalls more r.text (RenderText.capacity r)
    have commaFits : r.text.utf8ByteSize + (sep more).utf8ByteSize ≤ RenderText.capacity r := by
      simpa only [String.utf8ByteSize_append] using fits
    have hk := RenderText.write lib.toBuffer text p k.val key keyBytes (fits.trans (RenderText.capacity_le r))
    have hc : more = true → Continues (AppendsReturn commaCalls)
        (r.write (toStr ", ")) (.ok (.Ok (), p)) := by
      intro hmore
      subst more
      rw [ite_eq_left (by simpa [sep] using fits)] at comma
      exact comma
    unfold RenderText.outcome at hk
    split at hk
    · rename_i keyFits
      let q := { p with text := p.text ++ key }
      have hc' : q.text.utf8ByteSize ≤ r.max_bytes.val := by
        simpa [q] using keyFits.trans (RenderText.capacity_le p)
      have mark := RenderText.write lib.toBuffer text q (toStr " : ") _ (literal _ _) hc'
      unfold RenderText.outcome at mark
      have calls : labelCalls more k.val key r.text (RenderText.capacity r) =
          commaCalls ++ writeCalls p k.val key ++ writeCalls q (toStr " : ") " : " := by
        have keyOk : (r.text ++ sep more).utf8ByteSize + key.utf8ByteSize ≤ RenderText.capacity r := keyFits
        simp only [labelCalls, thenCalls, following, ite_eq_left commaFits, ite_eq_left keyOk, List.append_assoc]
        rfl
      rw [calls]
      unfold Emitted
      split at mark
      · rename_i small
        rw [ite_eq_left (by simpa [label, q, p, RenderText.capacity, Nat.add_assoc] using small)]
        intro out
        cases more
        · simp [p, q, sep, String.append_assoc] at hk mark
          simp [StringRendering.advance, first, lib.view, hk.bind, mark.bind,
            ha, hb, t, sep, label, commaCalls, sepCalls, p, q, and_assoc,
            core.result.Result.Insts.CoreOpsTry.branch]
        · have commaOk := hc rfl
          simp [p, q, sep, String.append_assoc] at commaOk hk mark
          simp [StringRendering.advance, first, commaOk.bind, lib.view, hk.bind, mark.bind,
            ha, hb, t, sep, label, commaCalls, sepCalls, p, q, and_assoc,
            core.result.Result.Insts.CoreOpsTry.branch, String.append_assoc]
      · rename_i full
        rw [ite_eq_right (by simpa [label, q, p, RenderText.capacity, Nat.add_assoc] using full)]
        refine ⟨q, fun out => ?_⟩
        cases more
        · simp [p, q, sep] at hk mark
          simp [StringRendering.advance, first, lib.view, hk.bind, mark.bind,
            commaCalls, sepCalls, p, q, sep, and_assoc, core.result.Result.Insts.CoreOpsTry.branch, forward]
        · have commaOk := hc rfl
          simp [p, q, sep] at commaOk hk mark
          simp [StringRendering.advance, first, commaOk.bind, lib.view, hk.bind, mark.bind,
            commaCalls, sepCalls, p, q, sep, and_assoc, core.result.Result.Insts.CoreOpsTry.branch, forward]
    · rename_i full
      have calls : labelCalls more k.val key r.text (RenderText.capacity r) =
          commaCalls ++ writeCalls p k.val key := by
        have keyFull : ¬(r.text ++ sep more).utf8ByteSize + key.utf8ByteSize ≤ RenderText.capacity r := full
        simp only [labelCalls, thenCalls, following, ite_eq_left commaFits, ite_eq_right keyFull, List.append_nil]
        rfl
      rw [calls]
      unfold Emitted
      rw [ite_eq_right (by
        simp only [p, RenderText.capacity, String.utf8ByteSize_append] at full
        simp only [label, RenderText.capacity, String.utf8ByteSize_append]; omega)]
      refine ⟨p, fun out => ?_⟩
      cases more
      · simp [p, sep] at hk
        simp [StringRendering.advance, first, lib.view, hk.bind,
          commaCalls, sepCalls, p, sep, core.result.Result.Insts.CoreOpsTry.branch, forward]
      · have commaOk := hc rfl
        simp [p, sep] at commaOk hk
        simp [StringRendering.advance, first, commaOk.bind, lib.view, hk.bind,
          commaCalls, sepCalls, p, sep, and_assoc, core.result.Result.Insts.CoreOpsTry.branch, forward]
  · unfold Emitted
    rw [ite_eq_right (by
      simp only [RenderText.capacity, String.utf8ByteSize_append] at fits
      simp only [label, RenderText.capacity, String.utf8ByteSize_append]; omega)]
    cases more
    · exact (fits (by simpa [sep, Valid] using h)).elim
    · have full : ¬r.text.utf8ByteSize + ", ".utf8ByteSize ≤ RenderText.capacity r := by simpa [sep] using fits
      rw [ite_eq_right full, writeCalls, appendCalls, ite_eq_right full] at comma
      exact ⟨r, fun out => by simp [StringRendering.advance, first, comma.bind, labelCalls, thenCalls,
        following, sepCalls, sep, appendCalls, full, core.result.Result.Insts.CoreOpsTry.branch, forward]⟩

end
end Feelite.RenderContainers
