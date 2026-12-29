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
open RenderText (Bytes limit)
open PublicClassificationSpecIndependent (Publishable)
open RestatementView (IsNarrow WideReads stored)
open RenderCharge (ContainsWide)
open DecimalTextRenderingSpec (Plain)

noncomputable section

open RenderFrames
open RenderContainers (endList endContext sep label slice)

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

inductive Spells : Part → String → Prop where
  | null : Spells (.value .Null) "null"
  | bool (b : Bool) : Spells (.value (.Boolean b)) (if b then "true" else "false")
  | string {a : Arc Str} {x} : Bytes a.val x → Spells (.value (.String a)) x
  | number {n : feelite.number.Number} {codes} :
      Publishable (RestatementView.value (stored n).1) → Plain (RestatementView.value (stored n).1) codes →
      Spells (.value (.Number n)) (String.ofList (codes.map Char.ofNat))
  | list {c : Collection Value} {y} : Spells (.items false c.rows.val.rows.val) y →
      Spells (.value (.List c)) ("[ " ++ y)
  | context {c : Collection Entry} {y} : Spells (.fields false c.rows.val.rows.val) y →
      Spells (.value (.Context c)) ("{ " ++ y)
  | emptyList (b : Bool) : Spells (.items b []) (endList b)
  | emptyContext (b : Bool) : Spells (.fields b []) (endContext b)
  | item {b v vs y z} : Spells (.value v) y → Spells (.items true vs) z →
      Spells (.items b (v :: vs)) (sep b ++ (y ++ z))
  | field {b} {k : Arc Str} {v vs x y z} : Bytes k.val x →
      Spells (.value v) y → Spells (.fields true vs) z →
      Spells (.fields b (.mk k v :: vs)) (label b x ++ (y ++ z))

def Consumes (p : Part) (x : String) : Prop :=
  match p with
  | .value v => Runs (.Value v) 0 x
  | .items b xs => ∀ s : Slice Value, s.val = xs → Runs (.List s b) 1 x
  | .fields b xs => ∀ it : Iter, it.slice.val.drop it.i = xs → Runs (.Context it b) 1 x

theorem consume (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    {p : Part} {x : String} (syntaxTree : Spells p x) : p.Reads → Consumes p x := by
  induction syntaxTree with
  | null =>
    intro _
    apply leaf lib
    intro r h
    exact single _ _ _ (RenderText.write lib.toBuffer text _ _ _ (literal _ _) h.1)
  | bool b =>
    intro _
    apply leaf lib
    intro r h
    apply single
    cases b <;> simp [StringRendering.advance] <;>
      exact RenderText.write lib.toBuffer text _ _ _ (literal _ _) h.1
  | string view =>
    intro _
    apply leaf lib
    intro r h
    apply single
    simp only [StringRendering.advance, lib.view, Std.bind_ok]
    exact RenderText.write lib.toBuffer text _ _ _ view h.1
  | @number n codes fits plain =>
    intro reads
    apply leaf lib
    intro r h
    obtain ⟨digits, correct, _, step⟩ := RenderText.number lib.toBuffer text c r n h.1 fits (numberReads n reads)
    rw [DecimalTextRenderingMath.plain_unique plain correct]
    exact single _ _ _ step
  | @list a y _ ih =>
    intro reads
    exact RenderContainers.list lib text a y
      (ih (fun _ mem wide => reads (.list mem wide)) (slice a)
        (by simp [slice, alloc.vec.Vec.deref, Slice.from_val]))
  | @context a y _ ih =>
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
  | @field _ key value _ _ _ _ view _ _ child tail =>
    intro reads it h
    exact RenderContainers.field lib text it _ _ _ _ _ _ _ h view
      (child (fun wide => reads (.mk key value) List.mem_cons_self wide))
      (tail (fun _ mem wide => reads _ (List.mem_cons_of_mem _ mem) wide))

def ResultFor (span : Span) (x : String)
    (run : Result (core.result.Result Value EvaluationFailure)) : Prop :=
  if x.utf8ByteSize ≤ 65536 then ∃ a : Arc Str, Bytes a.val x ∧ run = .ok (.Ok (.String a))
  else run = .ok (.Err (.Failure (limit span)))

theorem finish (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    (span : Span) (v : Value) (x : String) (meaning : Spells (.value v) x)
    (reads : ContainsWide v → WideReads) :
    ResultFor span x (render_string_loop ⟨RenderValue.one (.Value v), "", span⟩) := by
  have runs : Runs (.Value v) 0 x := consume lib text c meaning reads
  have done := runs ⟨alloc.vec.Vec.new RenderStep, "", span⟩ (RenderValue.one (.Value v)) rfl (by simp) (by
    simp [alloc.vec.Vec.new])
  rw [done]
  simp only [ResultFor, after, String.utf8ByteSize_empty, Nat.zero_add, String.empty_append]
  split
  · exact RenderValue.finish lib.toLibrary span x (by assumption)
  · rfl

inductive Printable : Value → Prop where
  | null : Printable .Null
  | boolean (b : Bool) : Printable (.Boolean b)
  | string {a : Arc Str} : (∃ x, Bytes a.val x) → Printable (.String a)
  | number {n : feelite.number.Number} : Publishable (RestatementView.value (stored n).1) → Printable (.Number n)
  | list {c : Collection Value} : (∀ v ∈ c.rows.val.rows.val, Printable v) → Printable (.List c)
  | context {c : Collection Entry} :
      (∀ e ∈ c.rows.val.rows.val, ∃ x, Bytes e.name.val x) →
      (∀ e ∈ c.rows.val.rows.val, Printable e.value) → Printable (.Context c)

theorem exists_spelling (c : DecimalTextRenderingPremises.Contracts) {v : Value} (h : Printable v) :
    (ContainsWide v → WideReads) → ∃ y, Spells (.value v) y := by
  induction h with
  | null => exact fun _ => ⟨_, .null⟩
  | boolean b => exact fun _ => ⟨_, .bool b⟩
  | string valid =>
    intro _
    obtain ⟨x, hx⟩ := valid
    exact ⟨x, .string hx⟩
  | @number n fits =>
    intro reads
    obtain ⟨codes, _, _, plain, _⟩ := RenderText.bytes c n fits (numberReads n reads)
    exact ⟨_, .number fits plain⟩
  | @list a _ ih =>
    intro reads
    suffices items : ∃ y, Spells (.items false a.rows.val.rows.val) y from
      items.elim (fun _ e => ⟨_, .list e⟩)
    have readItems : (Part.items false a.rows.val.rows.val).Reads :=
      fun _ mem wide => reads (.list mem wide)
    generalize a.rows.val.rows.val = xs at ih readItems ⊢
    suffices all : ∀ b, (Part.items b xs).Reads → ∃ y, Spells (.items b xs) y from
      all false readItems
    clear readItems reads
    induction xs with
    | nil => exact fun b _ => ⟨_, .emptyList b⟩
    | cons x xs tail =>
      intro b hs
      obtain ⟨y, first⟩ := ih x (by simp) (fun wide => hs x (by simp) wide)
      obtain ⟨z, rest⟩ := tail (fun e mem => ih e (List.mem_cons_of_mem _ mem)) true
        (fun e mem wide => hs e (List.mem_cons_of_mem _ mem) wide)
      exact ⟨_, .item first rest⟩
  | @context a keys _ ih =>
    intro reads
    suffices fields : ∃ y, Spells (.fields false a.rows.val.rows.val) y from
      fields.elim (fun _ e => ⟨_, .context e⟩)
    have readFields : (Part.fields false a.rows.val.rows.val).Reads :=
      fun _ mem wide => reads (.context mem wide)
    generalize a.rows.val.rows.val = xs at keys ih readFields ⊢
    suffices all : ∀ b, (Part.fields b xs).Reads → ∃ y, Spells (.fields b xs) y from
      all false readFields
    clear readFields reads
    induction xs with
    | nil => exact fun b _ => ⟨_, .emptyContext b⟩
    | cons x xs tail =>
      intro b hs
      obtain ⟨key, hk⟩ := keys x (by simp)
      obtain ⟨y, first⟩ := ih x (by simp) (fun wide => hs x (by simp) wide)
      obtain ⟨z, rest⟩ := tail (fun e mem => keys e (List.mem_cons_of_mem _ mem))
        (fun e mem => ih e (List.mem_cons_of_mem _ mem)) true
        (fun e mem wide => hs e (List.mem_cons_of_mem _ mem) wide)
      cases x
      exact ⟨_, .field hk first rest⟩

end
end Feelite.RenderSpelling
