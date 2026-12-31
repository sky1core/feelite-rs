import RenderContainers

namespace Feelite.RenderCharge

open RenderExtract.value (Value Entry Collection)

inductive ContainsWide : Value → Prop where
  | number (p : RestatementView.Pointer) : ContainsWide (.Number (.Wide p))
  | list {c : Collection Value} {v} :
      v ∈ c.rows.val.rows.val → ContainsWide v → ContainsWide (.List c)
  | context {c : Collection Entry} {e} :
      e ∈ c.rows.val.rows.val → ContainsWide e.value → ContainsWide (.Context c)

end Feelite.RenderCharge

namespace Feelite.RenderSpelling

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
open PowerBudgetExtract.eval.state (Evaluation)
open RenderText (Bytes limit AppendsReturn Continues appendCalls)
open PublicClassificationSpecIndependent (Publishable)
open RestatementView (IsNarrow WideReads stored)
open RenderCharge (ContainsWide)
open DecimalTextRenderingSpec (Plain)

noncomputable section

open RenderFrames
open RenderContainers (endList endContext endListCalls endContextCalls sep sepCalls label labelCalls slice)

inductive Part where
  | value (v : Value)
  | items (more : Bool) (xs : List Value)
  | fields (more : Bool) (xs : List Entry)

def Part.Reads : Part → Prop
  | .value v => ContainsWide v → WideReads
  | .items _ xs => ∀ v ∈ xs, ContainsWide v → WideReads
  | .fields _ xs => ∀ e ∈ xs, ContainsWide e.value → WideReads

private theorem numberReads (n : feelite.number.Number) (reads : (Part.value (.Number n)).Reads) :
    IsNarrow n ∨ WideReads := by
  cases n with
  | Narrow n => exact Or.inl trivial
  | Wide p => exact Or.inr (reads (.number p))

def booleanText (b : Bool) := if b then "true" else "false"

def booleanCalls (b : Bool) : Calls :=
  if b then appendCalls (toStr "true") "true" else appendCalls (toStr "false") "false"

inductive Spells : Part → Nat → String → Calls → Prop where
  | null : Spells (.value .Null) 1 "null" (appendCalls (toStr "null") "null")
  | bool (b : Bool) : Spells (.value (.Boolean b)) 1 (booleanText b) (booleanCalls b)
  | string {a : Arc Str} {x} : Bytes a.val x → Spells (.value (.String a)) 1 x (appendCalls a.val x)
  | number {n : feelite.number.Number} {codes} {s : Str} :
      Publishable (RestatementView.value (stored n).1) → Plain (RestatementView.value (stored n).1) codes →
      Bytes s (String.ofList (codes.map Char.ofNat)) →
      Spells (.value (.Number n)) 1 (String.ofList (codes.map Char.ofNat))
        (appendCalls s (String.ofList (codes.map Char.ofNat)))
  | list {c : Collection Value} {f y calls} : Spells (.items false c.rows.val.rows.val) f y calls →
      Spells (.value (.List c)) (max 1 f) ("[ " ++ y) (thenCalls "[ " (appendCalls (toStr "[ ") "[ ") calls)
  | context {c : Collection Entry} {f y calls} : Spells (.fields false c.rows.val.rows.val) f y calls →
      Spells (.value (.Context c)) (max 1 f) ("{ " ++ y) (thenCalls "{ " (appendCalls (toStr "{ ") "{ ") calls)
  | emptyList (b : Bool) : Spells (.items b []) 1 (endList b) (endListCalls b)
  | emptyContext (b : Bool) : Spells (.fields b []) 1 (endContext b) (endContextCalls b)
  | item {b v vs cf tf y z child tail} :
      Spells (.value v) cf y child → Spells (.items true vs) tf z tail →
      Spells (.items b (v :: vs)) (visitFrames cf tf) (sep b ++ (y ++ z))
        (thenCalls (sep b) (sepCalls b) (thenCalls y child tail))
  | field {b} {k : Arc Str} {v vs cf tf x y z child tail} : Bytes k.val x →
      Spells (.value v) cf y child → Spells (.fields true vs) tf z tail →
      Spells (.fields b (.mk k v :: vs)) (visitFrames cf tf) (label b x ++ (y ++ z))
        (thenCalls (label b x) (labelCalls b k.val x) (thenCalls y child tail))

def Consumes (p : Part) (frames : Nat) (x : String) (calls : Calls) : Prop :=
  match p with
  | .value v => Runs (.Value v) frames x calls
  | .items b xs => ∀ s : Slice Value, s.val = xs → Runs (.List s b) frames x calls
  | .fields b xs => ∀ it : Iter, it.slice.val.drop it.i = xs → Runs (.Context it b) frames x calls

theorem consume (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    {p : Part} {frames : Nat} {x : String} {calls : Calls}
    (syntaxTree : Spells p frames x calls) : p.Reads → Consumes p frames x calls := by
  induction syntaxTree with
  | null =>
    intro _
    apply leaf lib
    intro r h
    exact single _ _ _ _ (RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _)))
  | bool b =>
    intro _
    apply leaf lib
    intro r h
    cases b
    · apply single _ _ _ (toStr "false")
      simp only [StringRendering.advance, ↓reduceIte, Bool.false_eq_true]
      exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _))
    · apply single _ _ _ (toStr "true")
      simp only [StringRendering.advance, ↓reduceIte]
      exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) (h.trans (RenderText.capacity_le _))
  | @string a x view =>
    intro _
    apply leaf lib
    intro r h
    apply single _ _ _ a.val
    simp only [StringRendering.advance, lib.view, Std.bind_ok]
    exact RenderText.write lib.toBuffer text _ _ _ view (h.trans (RenderText.capacity_le _))
  | @number n codes s fits plain bytes =>
    intro reads
    apply leaf lib
    intro r h
    obtain ⟨digits, piece, correct, _, read, step⟩ := RenderText.number lib.toBuffer text c r n (h.trans (RenderText.capacity_le _)) fits (numberReads n reads)
    cases DecimalTextRenderingMath.plain_unique plain correct
    cases RenderText.bytes_unique bytes read
    exact single _ _ _ s step
  | @list a _ y _ _ ih =>
    intro reads
    exact RenderContainers.list lib text a y
      (ih (fun _ mem wide => reads (.list mem wide)) (slice a)
        (by simp [slice, alloc.vec.Vec.deref, Slice.from_val]))
  | @context a _ y _ _ ih =>
    intro reads
    exact RenderContainers.context lib text a y
      (ih (fun _ mem wide => reads (.context mem wide)) ⟨slice a, 0⟩
        (by simp [slice, alloc.vec.Vec.deref, Slice.from_val]))
  | emptyList b => exact fun _ s h => RenderContainers.listEnd lib text s b h
  | emptyContext b => exact fun _ it h => RenderContainers.contextEnd lib text it b h
  | item _ _ child tail =>
    intro reads s h
    exact RenderContainers.item lib text s _ _ _ _ _ h
      (child (fun wide => reads _ (by simp) wide))
      (tail (fun _ mem wide => reads _ (List.mem_cons_of_mem _ mem) wide))
  | @field _ key value _ _ _ _ _ _ _ _ view _ _ child tail =>
    intro reads it h
    exact RenderContainers.field lib text it _ _ _ _ _ _ _ h view
      (child (fun wide => reads (.mk key value) List.mem_cons_self wide))
      (tail (fun _ mem wide => reads _ (List.mem_cons_of_mem _ mem) wide))

abbrev ResultFor (state : Evaluation) (span : Span) (x : String) (calls : Calls)
    (run : Result RenderValue.Packet) : Prop :=
  RenderValue.ResultFor state span x (calls "" (min state.memory_remaining.val RenderText.byteCeiling)) run

theorem finish (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    (state : Evaluation) (span : Span) (v : Value) (x : String)
    {frames : Nat} {calls : Calls} (meaning : Spells (.value v) frames x calls) (bounded : frames ≤ Usize.max)
    (reads : ContainsWide v → WideReads) :
    ResultFor state span x calls
      (render_string_loop span state ⟨RenderValue.one (.Value v), "", span, state.memory_remaining⟩) := by
  have runs : Runs (.Value v) frames x calls := consume lib text c meaning reads
  have done := runs state ⟨alloc.vec.Vec.new RenderStep, "", span, state.memory_remaining⟩
    (RenderValue.one (.Value v)) rfl (by simp [Valid, RenderText.capacity]) (by simpa [alloc.vec.Vec.new] using bounded)
  simp only [after, RenderText.capacity, String.utf8ByteSize_empty, Nat.zero_add, String.empty_append] at done
  unfold ResultFor RenderValue.ResultFor
  by_cases fits : x.utf8ByteSize ≤ min state.memory_remaining.val RenderText.byteCeiling
  · rw [ite_eq_left fits]
    rw [ite_eq_left fits] at done
    apply done.run
    simpa only [RenderValue.ResultFor, ite_eq_left fits, AppendsReturn, true_and] using
      RenderValue.finish lib.toLibrary state span x fits
  · rw [ite_eq_right fits] at done ⊢
    exact done

inductive Printable : Value → Nat → Prop where
  | null : Printable .Null depth
  | boolean (b : Bool) : Printable (.Boolean b) depth
  | string {a : Arc Str} : (∃ x, Bytes a.val x) → Printable (.String a) depth
  | number {n : feelite.number.Number} :
      Publishable (RestatementView.value (stored n).1) → Printable (.Number n) depth
  | list {c : Collection Value} :
      (∀ v ∈ c.rows.val.rows.val, Printable v depth) → Printable (.List c) (depth + 1)
  | context {c : Collection Entry} :
      (∀ e ∈ c.rows.val.rows.val, ∃ x, Bytes e.name.val x) →
      (∀ e ∈ c.rows.val.rows.val, Printable e.value depth) → Printable (.Context c) (depth + 1)

theorem exists_spelling (c : DecimalTextRenderingPremises.Contracts) {v : Value} {depth : Nat}
    (h : Printable v depth) (reads : ContainsWide v → WideReads) :
    ∃ (frames : Nat) (y : String) (calls : Calls), Spells (.value v) frames y calls ∧ frames ≤ depth + 1 := by
  induction h with
  | null => exact ⟨_, _, _, .null, by omega⟩
  | boolean b => exact ⟨_, _, _, .bool b, by omega⟩
  | string valid =>
    obtain ⟨x, hx⟩ := valid
    exact ⟨_, _, _, .string hx, by omega⟩
  | @number _ n fits =>
    obtain ⟨codes, _, s, plain, _, _, _, _, bytes, _⟩ := RenderText.bytes c n fits (numberReads n reads)
    exact ⟨_, _, _, .number fits plain bytes, by omega⟩
  | @list d a _ ih =>
    suffices items : ∃ (f : Nat) (y : String) (calls : Calls), Spells (.items false a.rows.val.rows.val) f y calls ∧ f ≤ d + 2 by
      obtain ⟨f, y, calls, shape, small⟩ := items
      exact ⟨_, _, _, .list shape, by omega⟩
    have readItems : (Part.items false a.rows.val.rows.val).Reads :=
      fun _ mem wide => reads (.list mem wide)
    generalize a.rows.val.rows.val = xs at ih readItems ⊢
    suffices all : ∀ b, (Part.items b xs).Reads → ∃ (f : Nat) (y : String) (calls : Calls), Spells (.items b xs) f y calls ∧ f ≤ d + 2 from
      all false readItems
    clear readItems reads
    induction xs with
    | nil => exact fun b _ => ⟨_, _, _, .emptyList b, by omega⟩
    | cons x xs tail =>
      intro b hs
      obtain ⟨cf, y, childCalls, first, cfSmall⟩ := ih x (by simp) (fun wide => hs x (by simp) wide)
      obtain ⟨tf, z, restCalls, rest, tfSmall⟩ := tail (fun e mem => ih e (List.mem_cons_of_mem _ mem)) true
        (fun e mem wide => hs e (List.mem_cons_of_mem _ mem) wide)
      exact ⟨_, _, _, .item first rest, by unfold visitFrames; omega⟩
  | @context d a keys _ ih =>
    suffices fields : ∃ (f : Nat) (y : String) (calls : Calls), Spells (.fields false a.rows.val.rows.val) f y calls ∧ f ≤ d + 2 by
      obtain ⟨f, y, calls, shape, small⟩ := fields
      exact ⟨_, _, _, .context shape, by omega⟩
    have readFields : (Part.fields false a.rows.val.rows.val).Reads :=
      fun _ mem wide => reads (.context mem wide)
    generalize a.rows.val.rows.val = xs at keys ih readFields ⊢
    suffices all : ∀ b, (Part.fields b xs).Reads → ∃ (f : Nat) (y : String) (calls : Calls), Spells (.fields b xs) f y calls ∧ f ≤ d + 2 from
      all false readFields
    clear readFields reads
    induction xs with
    | nil => exact fun b _ => ⟨_, _, _, .emptyContext b, by omega⟩
    | cons x xs tail =>
      intro b hs
      obtain ⟨key, hk⟩ := keys x (by simp)
      obtain ⟨cf, y, childCalls, first, cfSmall⟩ := ih x (by simp) (fun wide => hs x (by simp) wide)
      obtain ⟨tf, z, restCalls, rest, tfSmall⟩ := tail (fun e mem => keys e (List.mem_cons_of_mem _ mem))
        (fun e mem => ih e (List.mem_cons_of_mem _ mem)) true
        (fun e mem wide => hs e (List.mem_cons_of_mem _ mem) wide)
      cases x
      exact ⟨_, _, _, .field hk first rest, by unfold visitFrames; omega⟩

end
end Feelite.RenderSpelling
