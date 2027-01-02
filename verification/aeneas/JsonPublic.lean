import JsonNumbers
import DecimalConversion
import RestatementView

namespace Feelite.JsonPublic

open Aeneas Aeneas.Std
open RenderExtract
open JsonExtract
open JsonExtract.json_wire (Writer Format VERSION)
open JsonExtract.json_interchange (encode write_value JsonError)
open JsonExtract.json_interchange.Value (to_json to_tagged_json)
open JsonLabels (tag version number)
open JsonNumbers (tagged failure)
open feelite.number (Number)
open feelite.number.render_segments (DigitDomain)
open PublicClassificationSpecIndependent (signedValue Publishable Allowed)
open DecimalTextRenderingSpec (Plain)
open RestatementView (stored IsNarrow WideReads)
open private read_domain from DecimalTextRenderingHost

noncomputable section

def ErrorTotal : Prop := ∀ result : core.result.Result Unit DigitDomain,
  ∃ e, core.result.Result.err result = .ok e

theorem admitNumber (get : ErrorTotal) (n : Number) (reads : IsNarrow n ∨ WideReads) :
    ∃ v, value.Value.layout (.Number n) = .ok v ∧ v.contains_function = false := by
  obtain ⟨e, err⟩ := get (stored n).2
  simp only [value.Value.layout, read_domain n (fun wide => reads.resolve_left wide),
    err, Std.bind_ok, value.LayoutUse.scalar, value.ValueLayout.scalar]
  exact ⟨_, rfl, rfl⟩

def header : Writer → JsonWire.Run :=
  JsonWire.followedBy (·.put (JsonWire.unit 91#u8))
    (JsonWire.followedBy (·.quoted VERSION) (·.put (JsonWire.unit 44#u8)))

def framed (v : RenderExtract.value.Value) (f : Format) : Writer → JsonWire.Run :=
  match f with
  | .Standard => fun w => write_value w v f
  | .Tagged => JsonWire.followedBy header (JsonWire.followedBy (fun w => write_value w v f)
      (·.put (JsonWire.unit 93#u8)))

def frame (f : Format) (data : List Nat) (reply : JsonWire.Reply) : List Nat :=
  match f with
  | .Standard => data
  | .Tagged => tag version ++ data ++ (match reply with | .Ok _ => [93] | .Err _ => [])

def publicError : JsonExtract.json_wire.WireError → JsonError
  | .Limit => .ResourceLimit
  | .UnsupportedType => .UnsupportedType
  | .NumberFormat d => failure d
  | .InvalidUnicode => .InvalidValue
  | .Malformed => .Malformed
  | .Trailing => .Trailing

theorem error (text : PowerDiagnostics.Text) (e : JsonExtract.json_wire.WireError) :
    JsonError.Insts.CoreConvertFromWireError.from e = .ok (publicError e) := by
  cases e <;> first | rfl | exact JsonNumbers.diagnostic text _

abbrev Public := Result (core.result.Result (alloc.vec.Vec U8) JsonError)

def forward (e : core.result.Result Never JsonExtract.json_wire.WireError) : Public :=
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    (alloc.vec.Vec U8) JsonError.Insts.CoreConvertFromWireError e

def finish (a : Writer → JsonWire.Run) (w : Writer) : Public := do
  let (r, v) ← a w
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue _ => do
    let out ← v.finish
    .ok (.Ok out)
  | .Break e => forward e

theorem finishFollowing (a b : Writer → JsonWire.Run) (w : Writer) :
    finish (JsonWire.followedBy a b) w = (do
      let (r, v) ← a w
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => finish b v
      | .Break e => forward e) := by
  unfold finish JsonWire.followedBy
  simp only [Std.bind_assoc]
  congr 1
  funext pair
  obtain ⟨r, v⟩ := pair
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, forward, Std.bind_tc_eq, Std.bind_ok]

theorem execute (v : RenderExtract.value.Value) (l : RenderExtract.value.ValueLayout)
    (layout : v.layout = .ok l) (clear : l.contains_function = false)
    (cap : Usize) (f : Format) (w : Writer) (start : Writer.new cap = .ok w) :
    encode v f cap = finish (framed v f) w := by
  cases f
  · unfold encode framed finish forward
    simp only [layout, clear, Bool.false_eq_true, ite_false, Std.bind_ok, start, JsonNumbers.format, tagged]
    rfl
  · unfold framed header
    simp only [JsonWire.followedBy_assoc_fun]
    simp only [finishFollowing]
    unfold encode finish forward JsonWire.unit
    simp only [layout, clear, Bool.false_eq_true, Std.bind_ok, start, JsonNumbers.format, tagged,
      lift, ↓reduceIte]
    rfl

def Deliver (cap : Usize) (data : List Nat) (reply : JsonWire.Reply) (run : Public) : Prop :=
  match reply with
  | .Ok _ =>
    if data.length ≤ JsonWire.effective cap then
      ∃ v, run = .ok (.Ok v) ∧ v.val.map (fun b => b.val) = data
    else run = .ok (.Err .ResourceLimit)
  | .Err e =>
    run = .ok (.Err (publicError e)) ∨
      (JsonWire.effective cap < data.length ∧ run = .ok (.Err .ResourceLimit))

theorem frameRun (lib : JsonQuoted.Library) (buffer : JsonWire.Buffer) (v : RenderExtract.value.Value)
    (f : Format) (data : List Nat) (reply : JsonWire.Reply)
    (run : JsonWire.Executes data reply (fun w => write_value w v f)) :
    JsonWire.Executes (frame f data reply) reply (framed v f) := by
  cases f
  · exact run
  · cases reply with
    | Ok u =>
      cases u
      have actual := JsonWire.concatenate (JsonLabels.envelope lib buffer)
        (JsonWire.concatenate run (JsonWire.atom buffer 93#u8))
      rw [show (93#u8).val = 93 from rfl] at actual
      simpa only [frame, framed, header, List.append_assoc] using actual
    | Err e =>
      simpa only [frame, framed, header, List.append_nil] using JsonWire.concatenate (JsonLabels.envelope lib buffer)
        (JsonWire.stops (b := (·.put (JsonWire.unit 93#u8))) run)

theorem delivered (lib : JsonQuoted.Library) (buffer : JsonWire.Buffer)
    (text : PowerDiagnostics.Text) (v : RenderExtract.value.Value) (l : RenderExtract.value.ValueLayout)
    (layout : v.layout = .ok l) (clear : l.contains_function = false)
    (cap : Usize) (f : Format) (data : List Nat) (reply : JsonWire.Reply)
    (run : JsonWire.Executes data reply (fun w => write_value w v f)) :
    Deliver cap (frame f data reply) reply (encode v f cap) := by
  obtain ⟨w, start, blank, capEq⟩ := JsonWire.new cap
  rw [execute v l layout clear cap f w start]
  have write := frameRun lib buffer v f data reply run w (by
    rw [capEq]; exact min_le_right _ _) (by simp [blank])
  rw [blank, List.length_nil, Nat.zero_add, capEq] at write
  by_cases fits : (frame f data reply).length ≤ JsonWire.effective cap
  · obtain ⟨z, done, result, _⟩ := (ite_eq_left fits) ▸ write
    cases reply with
    | Ok u =>
      cases u
      rw [Deliver, ite_eq_left fits]
      refine ⟨z.output, ?_, ?_⟩
      · simp [finish, done, core.result.Result.Insts.CoreOpsTry.branch, Writer.finish]
      · simpa [JsonWire.bytes, blank] using result
    | Err e =>
      apply Or.inl
      simp [finish, done, core.result.Result.Insts.CoreOpsTry.branch, forward,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, error text e]
  · obtain ⟨z, done⟩ := (ite_eq_right fits) ▸ write
    have refused : finish (framed v f) w = .ok (.Err .ResourceLimit) := by
      simp [finish, done, core.result.Result.Insts.CoreOpsTry.branch, forward,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, error text .Limit, publicError]
    cases reply with
    | Ok u => simpa only [Deliver, ite_eq_right fits] using refused
    | Err e => exact Or.inr ⟨Nat.lt_of_not_ge fits, refused⟩

def wire (codes : List Nat) := tag version ++ tag number ++ [34] ++ codes ++ [34, 93, 93]

def Checks.output_bound : Prop :=
  JsonWire.Buffer → ∀ (v : RenderExtract.value.Value) (f : Format) (cap : Usize)
    (out : alloc.vec.Vec U8), encode v f cap = .ok (.Ok out) → out.val.length ≤ cap.val

def Checks.encodeNumber : Prop :=
  JsonQuoted.Library → JsonWire.Buffer → ErrorTotal → PowerDiagnostics.Text → DecimalConversion.Calls →
  ∀ (n : Number) (cap : Usize), Allowed (signedValue (stored n).1) (stored n).2 →
    let standard := to_json (.Number n) cap
    let wrapped := to_tagged_json (.Number n) cap
    (IsNarrow n ∨ WideReads) →
    (Publishable (signedValue (stored n).1) →
      ∃ codes, Plain (signedValue (stored n).1) codes ∧
        Deliver cap codes (.Ok ()) standard ∧ Deliver cap (wire codes) (.Ok ()) wrapped) ∧
    (¬ Publishable (signedValue (stored n).1) →
      ∃ d, (stored n).2 = .Err d ∧ standard = .ok (.Err (failure d)) ∧
        Deliver cap (tag version ++ tag number) (.Err (.NumberFormat d)) wrapped)

theorem encodeNumber : Checks.encodeNumber := by
  intro lib buffer get text c n cap cache
  dsimp only
  intro reads
  obtain ⟨l, layout, valid⟩ := admitNumber get n reads
  constructor
  · intro fits
    obtain ⟨codes, out, s, plain, digits, view, eq, _⟩ :=
      JsonNumbers.public_bytes c.contracts n reads fits
    have ok := PublicClassificationSpecIndependent.allowed_publishable _ _ fits cache
    have domain := (read_domain n (fun wide => reads.resolve_left wide)).trans (congrArg Result.ok ok)
    have rendered := JsonNumbers.rendered n out domain digits
    refine ⟨codes, plain, ?_, ?_⟩
    · simpa only [frame, eq, to_json] using delivered lib buffer text _ l layout valid cap .Standard _ _
        (JsonNumbers.standard buffer n out s rendered view)
    · simpa only [frame, eq, wire, to_tagged_json, List.append_assoc, List.cons_append, List.nil_append] using
        delivered lib buffer text _ l layout valid cap .Tagged _ _
          (JsonNumbers.wrapped lib buffer n out s rendered view)
  intro bad
  cases h : (stored n).2 with
  | Ok u =>
    cases u
    rw [h] at cache
    exact (bad cache).elim
  | Err d =>
    have domain := (read_domain n (fun wide => reads.resolve_left wide)).trans (congrArg Result.ok h)
    have raw := delivered lib buffer text _ l layout valid cap .Standard _ _
      (JsonNumbers.rejected lib buffer n d .Standard domain)
    have tagged := delivered lib buffer text _ l layout valid cap .Tagged _ _
      (JsonNumbers.rejected lib buffer n d .Tagged domain)
    refine ⟨d, rfl, ?_, ?_⟩
    · simpa [frame, Deliver, publicError, JsonNumbers.tagBytes, JsonNumbers.tagged, to_json] using raw
    · simpa only [frame, JsonNumbers.tagBytes, JsonNumbers.tagged, ↓reduceIte, List.append_nil,
        to_tagged_json] using tagged

end
end Feelite.JsonPublic

section

open Aeneas Aeneas.Std JsonExtract
open JsonExtract.json_wire (Writer WireError)
open Feelite.JsonWire

namespace Feelite.JsonOutputBound

private def Valid (w : Writer) :=
  w.max_bytes.val ≤ byteCeiling ∧ (bytes w).length ≤ w.max_bytes.val

private def Safe (w : Writer) (r : Run) :=
  ∀ v, Valid w → r = .ok (.Ok (), v) → Valid v ∧ v.max_bytes = w.max_bytes

private theorem ofWrites {w : Writer} {data : List Nat} {a : Writer → Run} (h : Writes data a) :
    Safe w (a w) := by
  intro v hw out
  have h := h w hw.1 hw.2
  split at h
  · rename_i fits
    obtain ⟨z, hz, bytesEq, keep⟩ := h
    have same : z = v := congrArg Prod.snd (Result.ok_injective (hz.symm.trans out))
    subst v
    exact ⟨⟨keep.symm ▸ hw.1, by rwa [keep, bytesEq, List.length_append]⟩, keep⟩
  · obtain ⟨z, hz⟩ := h
    have no := congrArg Prod.fst (Result.ok_injective (hz.symm.trans out))
    cases no

private theorem forPut (lib : Buffer) (w : Writer) (s : Slice U8) : Safe w (w.put s) :=
  ofWrites (put lib s)

private theorem resultOk (w : Writer) (u : Unit) : Safe w (.ok (.Ok u, w)) := by
  intro v hw h
  have e : w = v := congrArg Prod.snd (Result.ok_injective h)
  subst v
  exact ⟨hw, rfl⟩

private theorem resultErr (w v : Writer) (e : WireError) : Safe w (.ok (.Err e, v)) := by
  intro _ _ h
  cases congrArg Prod.fst (Result.ok_injective h)

private theorem residualSafe (w : Writer) (residual : core.result.Result Never WireError) :
    Safe w (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame WireError) residual
      .ok (r, w)) := by
  cases residual with
  | Ok o => cases o
  | Err e =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using resultErr w w e

private theorem existsBind {a : Result α} {b : α → Result β} {y : β} (h : Std.bind a b = .ok y) :
    ∃ x, a = .ok x ∧ b x = .ok y := by
  cases a with
  | ret x => exact ⟨x, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at h
  | div => simp only [Std.bind_div, div_not_ok] at h

private theorem otherBind (a : Result α) (b : α → Run) (w : Writer) (h : ∀ x, Safe w (b x)) :
    Safe w (Std.bind a b) := by
  intro v hw run
  obtain ⟨x, _, out⟩ := existsBind run
  exact h x v hw out

private theorem writerBind (a : Run) (b : Writer → Run) (w : Writer)
    (first : Safe w a) (rest : ∀ v, Safe v (b v)) :
    Safe w (followedBy (fun _ => a) b w) := by
  intro z hw run
  unfold followedBy at run
  obtain ⟨⟨r, v⟩, read, step⟩ := existsBind run
  cases r with
  | Ok u =>
    cases u
    have next := first v hw read
    have finished := rest v z next.1 (by simpa [core.result.Result.Insts.CoreOpsTry.branch] using step)
    exact ⟨finished.1, finished.2.trans next.2⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at step

private theorem writerBindDirect (a : Run) (b : Writer → Run) (w : Writer)
    (first : Safe w a) (rest : ∀ v, Safe v (b v)) :
    Safe w (Std.bind a (Std.uncurry fun r v =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (fun cf =>
        match cf with
        | .Continue _ => b v
        | .Break e => Std.bind
            (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame WireError) e)
            (fun err => .ok (err, v))))) := by
  exact writerBind a b w first rest

private theorem writerBindNeutral (w : Writer) (a : Run)
    (b : core.result.Result Unit WireError × Writer → Run)
    (first : Safe w a) (rest : ∀ v, Safe v (b (.Ok (), v)))
    (refuse : ∀ e v z, b (.Err e, v) ≠ .ok (.Ok (), z)) :
    Safe w (Std.bind a b) := by
  intro z hw run
  obtain ⟨⟨r, v⟩, read, step⟩ := existsBind run
  cases r with
  | Ok u =>
    cases u
    have next := first v hw read
    have finished := rest v z next.1 step
    exact ⟨finished.1, finished.2.trans next.2⟩
  | Err e => exact (refuse e v z step).elim

open Lean Meta Elab Tactic in
elab "writer_bind" : tactic => withMainContext do
  let target ← getMainTarget
  let some r := target.getAppArgs.back? | throwError "expected Safe"
  let r := r.headBeta
  let args := r.getAppArgs
  unless (r.getAppFn.isConstOf ``Std.bind || r.getAppFn.isConstOf ``Bind.bind) do throwError "expected bind"
  let ty ← inferType args[args.size - 2]!
  unless ← isDefEq ty (mkConst ``Run) do throwError "not a writer bind"
  evalTactic (← `(tactic| apply writerBindNeutral))
  evalTactic (← `(tactic| case' rest => intro out))
  evalTactic (← `(tactic| case refuse =>
    intro e v z
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]))

open Lean Meta Elab Tactic in
elab "nonwriter_bind" : tactic => withMainContext do
  let target ← getMainTarget
  let some r := target.getAppArgs.back? | throwError "expected Safe"
  let r := r.headBeta
  unless (r.getAppFn.isConstOf ``Std.bind || r.getAppFn.isConstOf ``Bind.bind) do throwError "expected bind"
  let args := r.getAppArgs
  let a := args[args.size - 2]!
  let ty ← inferType a
  if ← isDefEq ty (mkConst ``Run) then throwError "writer bind"
  evalTactic (← `(tactic| apply otherBind; intro x))

private theorem safeIf (p : Prop) [Decidable p] (a b : Run) (w : Writer)
    (yes : p → Safe w a) (no : ¬p → Safe w b) :
    Safe w (if p then a else b) := by
  by_cases h : p
  · simpa only [ite_eq_left h] using yes h
  · simpa only [ite_eq_right h] using no h

unseal Result in
private theorem quotedBound (lib : Buffer) (w : Writer) (s : Str) : Safe w (w.quoted s) := by
  unfold Writer.quoted
  simp only [lift, Std.bind_ok]
  apply writerBindDirect
  · exact forPut lib _ _
  · intro v
    apply otherBind
    intro it
    exact (by
      let P := fun (g : JsonExtract.core.str.iter.CharIndices → Writer → Usize → Run) =>
        ∀ it w start, Safe w (g it w start)
      have adm : Lean.Order.admissible P := by
        unfold P Safe
        apply Lean.Order.admissible_pi; intro i
        apply Lean.Order.admissible_pi; intro w
        apply Lean.Order.admissible_pi; intro pos
        apply Lean.Order.admissible_apply (fun _ (g : Writer → Usize → Run) => Safe w (g w pos)) i
        apply Lean.Order.admissible_apply (fun _ (g : Usize → Run) => Safe w (g pos)) w
        apply Lean.Order.admissible_apply (fun _ r => Safe w r) pos
        unfold Safe
        apply Lean.Order.admissible_pi; intro o
        apply Lean.Order.admissible_pi
        intro _ chain chainOrder each returned
        exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chainOrder returned) rfl
      apply JsonExtract.json_wire.Writer.quoted_loop.fixpoint_induct s P adm
      intro loop ih it w start
      change ∀ it w start, Safe w (loop it w start) at ih
      repeat' first
      | writer_bind
      | exact forPut lib _ _
      | exact ih _ _ _
      | nonwriter_bind
      | casesm _ × _
      | simp (config := { failIfUnchanged := true }) only [Std.uncurry_apply_pair, lift, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      | split
      | apply safeIf <;> intro branch)
unseal Result in
private theorem admissibleSafe (w : Writer) : Lean.Order.admissible (Safe w) := by
  unfold Safe
  apply Lean.Order.admissible_pi; intro o
  apply Lean.Order.admissible_pi
  intro _ chain chainOrder each returned
  exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chainOrder returned) rfl

open Lean.Order

private def LoopSafe {α : Type} (g : α → Writer → Bool → Run) :=
  ∀ it w tagged, Safe w (g it w tagged)

private theorem loopAdmissible {α : Type} : admissible (LoopSafe (α := α)) := by
  unfold LoopSafe
  apply admissible_pi; intro i
  apply admissible_pi; intro w
  apply admissible_pi; intro tag
  apply admissible_apply (fun _ (g : Writer → Bool → Run) => Safe w (g w tag)) i
  apply admissible_apply (fun _ (g : Bool → Run) => Safe w (g tag)) w
  exact admissible_apply (fun _ r => Safe w r) tag (admissibleSafe w)

private def ValueSafe (g : Writer → RenderExtract.value.Value → Run) :=
  ∀ w v, Safe w (g w v)

private theorem valueAdmissible : admissible ValueSafe := by
  unfold ValueSafe
  apply admissible_pi; intro w
  apply admissible_pi; intro v
  apply admissible_apply (fun _ (g : RenderExtract.value.Value → Run) => Safe w (g v)) w
  exact admissible_apply (fun _ r => Safe w r) v (admissibleSafe w)

macro "writer_safe" buf:term : tactic => `(tactic|
  repeat' first
  | exact resultOk _ _
  | exact resultErr _ _ _
  | exact residualSafe _ _
  | exact forPut $buf _ _
  | exact quotedBound $buf _ _
  | writer_bind
  | nonwriter_bind
  | casesm _ × _
  | simp (config := { failIfUnchanged := true }) only [Std.uncurry_apply_pair, lift, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | split)

private theorem tagSafe (lib : Buffer) (w : Writer) (tagged : Bool) (s : Str) (sep : Slice U8) :
    Safe w (JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8ResultTupleWireError.call
      tagged (w, s, sep)) := by
  unfold JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8ResultTupleWireError.call
  writer_safe lib

private theorem decimalSafe (lib : Buffer) (w : Writer) (s : feelite.number.decimal_text.PlainDecimal) :
    Safe w (w.quoted_decimal s) := by
  unfold Writer.quoted_decimal
  writer_safe lib

private theorem valueSafe (lib : Buffer) (f : JsonExtract.json_wire.Format) :
    ValueSafe (fun w v => JsonExtract.json_interchange.write_value w v f) := by
  apply JsonExtract.json_interchange.write_value.fixpoint_induct f
    LoopSafe ValueSafe LoopSafe LoopSafe loopAdmissible valueAdmissible loopAdmissible loopAdmissible
  all_goals
    unfold LoopSafe ValueSafe at *
    intros
    repeat' first
    | exact resultOk _ _
    | exact resultErr _ _ _
    | exact residualSafe _ _
    | exact forPut lib _ _
    | exact quotedBound lib _ _
    | exact decimalSafe lib _ _
    | exact tagSafe lib _ _ _ _
    | writer_bind
    | solve | apply_assumption
    | nonwriter_bind
    | casesm _ × _
    | simp (config := { failIfUnchanged := true }) only [Std.uncurry_apply_pair, lift, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    | split

private theorem framedSafe (lib : Buffer) (v : RenderExtract.value.Value) (f : JsonExtract.json_wire.Format)
    (w : Writer) : Safe w (Feelite.JsonPublic.framed v f w) := by
  cases f
  · exact valueSafe lib .Standard w v
  · simp only [Feelite.JsonPublic.framed, Feelite.JsonPublic.header]
    apply writerBind
    · apply writerBind
      · exact forPut lib _ _
      · intro out
        apply writerBind
        · exact quotedBound lib out _
        · intro out
          exact forPut lib out _
    · intro out
      apply writerBind
      · exact valueSafe lib .Tagged out v
      · intro out
        exact forPut lib out _

private theorem finishBound (a : Writer → Run) (w : Writer) (valid : Valid w)
    (safe : Safe w (a w)) {v : alloc.vec.Vec U8}
    (returned : Feelite.JsonPublic.finish a w = .ok (.Ok v)) : v.val.length ≤ w.max_bytes.val := by
  unfold Feelite.JsonPublic.finish at returned
  obtain ⟨⟨r, z⟩, read, reply⟩ := existsBind returned
  cases r with
  | Ok u =>
    cases u
    have h := safe z valid read
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Writer.finish] at reply
    have eq := Result.ok_injective reply
    cases eq
    simpa [bytes, h.2] using h.1.2
  | Err e =>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Feelite.JsonPublic.forward, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at reply
    obtain ⟨_, _, impossible⟩ := existsBind reply
    cases Result.ok_injective impossible

end Feelite.JsonOutputBound

namespace Feelite.JsonPublic

theorem output_bound : Checks.output_bound := by
  intro lib v f cap output run
  have unfolded := run
  unfold JsonExtract.json_interchange.encode at unfolded
  obtain ⟨l, layout, returned⟩ := JsonOutputBound.existsBind unfolded
  have clear : l.contains_function = false := by
    cases h : l.contains_function
    · rfl
    · simp only [h, ↓reduceIte] at returned
      cases Result.ok_injective returned
  obtain ⟨w, start, empty, capEq⟩ := JsonWire.new cap
  rw [execute v l layout clear cap f w start] at run
  have valid : JsonOutputBound.Valid w := ⟨by rw [capEq]; exact min_le_right _ _, by simp [empty]⟩
  exact (JsonOutputBound.finishBound _ w valid (JsonOutputBound.framedSafe lib v f w) run).trans
    (by rw [capEq]; exact min_le_left _ _)

end Feelite.JsonPublic

end

#print axioms Feelite.JsonPublic.encodeNumber
#print axioms Feelite.JsonPublic.output_bound
