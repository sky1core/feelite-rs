import RootCallers
import RestatementView
import PublicClassificationPremises
import DecimalClassification
import DecimalStorage
import BoundaryStore

namespace Feelite.DecimalRootCaller

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open RestatementView (stored StoredValue ValidSlots SelectsNarrow StoreValue StoreReturnsAt StoreReturnsFor withSlots storageFields Run)
open feelite.number (Number WideSlots NumberStorage)
open feelite.diagnostic (Span)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open RootCall.value (Value)

private abbrev Failure := feelite.eval.failure.EvaluationFailure
private abbrev Outcome (α : Type) := core.result.Result α Failure

abbrev Evaluation := Result (Outcome Value × WideSlots)

def Classified (v : StoredValue) : Prop :=
  PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue v.1.coefficient) v.1.exponent.val v.2 ∧
    (v.2 = .Ok () ↔ Fits 38 (PublicClassificationSpec.valueOf v.1))

def convert (n : Number) : RootCall.number.Number := n

def ConvertTotal : Prop :=
  ∀ n, RestatementView.stored (convert n) = RestatementView.stored n

private theorem classified (d : FixedExactDecimal) (r : PublicClassificationSpec.Classification)
    (allowed : PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue d.coefficient) d.exponent.val r) :
    Classified (d, r) := by
  refine ⟨allowed, ?_⟩
  rw [BoundaryCommon.valueOf_eq]
  exact DecimalClassification.classification d.coefficient d.exponent d.negative r allowed

theorem build :
  ∀ v : FixedExactDecimal,
    PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf v)) →
    (Fits 76 (PublicClassificationSpec.valueOf v) →
      ∃ n : NumberStorage, RootCall.number.decimal_text.stored_number v = .ok (some n) ∧
        (storageFields n).1 = v ∧ Classified (storageFields n)) ∧
    (¬ Fits 76 (PublicClassificationSpec.valueOf v) → RootCall.number.decimal_text.stored_number v = .ok none) := by
  intro v contracts
  rw [BoundaryCommon.valueOf_eq] at contracts ⊢
  change PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
    (Fits 76 (DecimalStoredNumber.rational v)) at contracts
  obtain ⟨r, allowed, _, someCase, noneCase⟩ := DecimalStoredNumber.storage_selected v contracts
  refine ⟨fun fit => ?_, noneCase⟩
  obtain ⟨n, call, fields, _⟩ := someCase fit
  exact ⟨n, call, congrArg Prod.fst fields, fields ▸ classified v r allowed⟩

noncomputable def overflowAs (V : Type) (slots : WideSlots) (span : Span) (op : Str) :
    Result (Outcome V × WideSlots) := do
  let f ← feelite.eval.numeric.range_overflow span op
  .ok (.Err f, slots)

noncomputable def overflow := overflowAs RootCall.value.Value

theorem overflow_ne :
  ∀ slots span op n out, overflow slots span op ≠ .ok (.Ok (.Number n), out) := by
  intro slots span op n out eq
  unfold overflow overflowAs at eq
  cases run : feelite.eval.numeric.range_overflow span op with
  | ret failure =>
    simp only [run, Std.bind_ok] at eq
    cases Result.ok_injective eq
  | vis _ _ =>
    simp only [run, Std.bind_vis] at eq
    exact vis_not_ok eq
  | div =>
    simp only [run, Std.bind_div] at eq
    exact div_not_ok eq

def Stored (v : FixedExactDecimal) (n : Number) : Prop :=
  (RestatementView.stored n).1 = v ∧ Classified (RestatementView.stored n)

def Returned (v : FixedExactDecimal) (run : Evaluation) : Prop :=
  ∃ n slots, run = .ok (.Ok (.Number n), slots) ∧ Stored v n

noncomputable def publishAs {V : Type} (number : Number → V) (slots : WideSlots)
    (span : Span) (op : Str) (v : FixedExactDecimal) : Result (Outcome V × WideSlots) := do
  let (result, slots') ← RootCall.eval.numeric.store slots span op v
  .ok ((match result with | .Ok n => .Ok (number n) | .Err f => .Err f), slots')

noncomputable def publish (slots : WideSlots) (span : Span) (op : Str)
    (v : FixedExactDecimal) : Evaluation :=
  publishAs RootCall.value.Value.Number slots span op v


def PublicationReturns (slots : WideSlots) (v : FixedExactDecimal) : Prop :=
  SelectsNarrow v ∨ ∃ w,
    RootCall.number.decimal_text.stored_number v = .ok (some (.Wide w)) ∧
    StoreReturnsAt slots w

def PublicationReturnsFor (v : FixedExactDecimal) : Prop :=
  SelectsNarrow v ∨ ∃ w,
    RootCall.number.decimal_text.stored_number v = .ok (some (.Wide w)) ∧
    StoreReturnsFor w

def Published (v : FixedExactDecimal) (out : Outcome Value × WideSlots) : Prop :=
  ValidSlots out.2 ∧ ∃ n, out.1 = .Ok (.Number n) ∧ Stored v n

def Checked (v : FixedExactDecimal) (span : Span) (op : Str) (slots : WideSlots)
    (run : Evaluation) : Prop :=
  (Fits 76 (PublicClassificationSpec.valueOf v) →
    (¬ SelectsNarrow v → StoreValue) →
    Run (PublicationReturns slots v) run (fun out =>
      (SelectsNarrow v → out.2 = slots) ∧ ValidSlots out.2 ∧
      ((SelectsNarrow v ∨ StoreValue) → ∃ n, out.1 = .Ok (.Number n) ∧ Stored v n))) ∧
  (¬ Fits 76 (PublicClassificationSpec.valueOf v) → run = overflow slots span op ∧
    ∀ out, run = .ok out → ValidSlots out.2)


def RootStore (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal) : Prop :=
  ∃ n out, RootCall.eval.numeric.store slots span op v = .ok (.Ok n, out) ∧ Stored v n

def RootStorageResult (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal) : Prop :=
  (¬ SelectsNarrow v → StoreValue) →
  Run (PublicationReturns slots v) (RootCall.eval.numeric.store slots span op v)
    (fun (result, out) => ValidSlots out ∧ (SelectsNarrow v → out = slots) ∧
      ((SelectsNarrow v ∨ StoreValue) → ∃ n, result = .Ok n ∧ Stored v n))

theorem storage_run (slots : WideSlots) (span : Span) (op : Str)
    (d : FixedExactDecimal) (valid : ValidSlots slots)
    (contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf d)))
    (fit : Fits 76 (PublicClassificationSpec.valueOf d)) :
    RootStorageResult slots span op d := by
  have exponent := contracts.exponent fit
  rw [BoundaryCommon.valueOf_eq] at contracts fit
  change Fits 76 (DecimalStoredNumber.rational d) at fit
  obtain ⟨r, allowed, _, someCase, _⟩ := DecimalStoredNumber.storage_selected d contracts
  obtain ⟨choice, selected, _, selectRun⟩ := someCase fit
  obtain ⟨other, otherRun, encoded, fields, width⟩ :=
    NumberStorageProof.selected exponent d r
  have same := Result.ok_injective (otherRun.symm.trans selectRun)
  subst other
  intro content
  change RootCall.number.decimal_text.stored_number d = .ok (some choice) at selected
  unfold RootCall.eval.numeric.store
  rw [selected, Std.bind_ok]
  let finish : Number × WideSlots → Outcome Number × WideSlots :=
    fun (n, out) => (.Ok n, out)
  have bindStep :
      (do let (n, out) ← NumberStorage.place choice slots; .ok (.Ok n, out) :
        Result (Outcome Number × WideSlots)) =
      Std.bind (NumberStorage.place choice slots) (fun pair => .ok (finish pair)) := by
    apply congrArg (Std.bind (NumberStorage.place choice slots))
    funext pair
    cases pair
    rfl
  change Run _ (do
    let (n, out) ← NumberStorage.place choice slots
    .ok (core.result.Result.Ok n, out)) _
  rw [bindStep]
  have result (n : Number) (h : n = NumberStorageSpec.placeResult choice) : Stored d n := by
    rw [h, encoded]
    unfold Stored
    rw [NumberStorageProof.encoded_fields exponent]
    exact ⟨rfl, classified d r allowed⟩
  cases choice with
  | Narrow n =>
    rw [NumberStorageProof.place.1, Std.bind_ok]
    exact ⟨fun out run => (Result.ok_injective run) ▸
      ⟨valid, fun _ => rfl, fun _ => ⟨.Narrow n, rfl, result (.Narrow n) rfl⟩⟩, fun _ => ⟨_, rfl⟩⟩
  | Wide w =>
    have wide : ¬ SelectsNarrow d := by
      intro narrow
      obtain ⟨_, impossible⟩ := width.mp narrow
      cases impossible
    have returned := NumberStorageProof.place.2 (content wide) w slots valid
    have mapped : Run (StoreReturnsAt slots w)
        (Std.bind (NumberStorage.place (.Wide w) slots) (fun pair => .ok (finish pair)))
        (fun (result, out) => ValidSlots out ∧ (SelectsNarrow d → out = slots) ∧
          ((SelectsNarrow d ∨ StoreValue) → ∃ n, result = .Ok n ∧ Stored d n)) :=
      NumberStorageProof.run_map returned
        (fun (n, out) h => ⟨h.2, fun hn => (wide hn).elim,
          fun _ => ⟨n, rfl, result n h.1⟩⟩)
    refine ⟨mapped.1, fun returns => mapped.2 ?_⟩
    rcases returns with narrow | ⟨actual, run, returns⟩
    · exact (wide narrow).elim
    · have eq : actual = w := by
        have := Result.ok_injective (run.symm.trans selected)
        cases this
        rfl
      exact eq ▸ returns

open private next_index read_slot from NumberStorageProof

private def loopBranchValid (start next : Usize) :
    ControlFlow (Usize × Array (Option RestatementView.Pointer) 8#usize)
      (RestatementView.Pointer × Array (Option RestatementView.Pointer) 8#usize × Usize) → Prop
  | .done result => result.2.2.val < 8
  | .cont (i, _) => i = next ∧ i ≠ start

private theorem loop_next_valid
    (slots : WideSlots) (w : feelite.number.WideNumber)
    (j : Nat) (remaining : j < 8)
    (index : Usize) (atIndex : index.val = (slots.next.val + j) % 8)
    (entries : Array (Option RestatementView.Pointer) 8#usize)
    (valid : ValidSlots slots) (out)
    (run : feelite.number.WideSlots.store_loop index entries w 8#usize slots.next = .ok out) :
    out.2.2.val < 8 := by
  have indexValid : index.val < 8 := by rw [atIndex]; exact Nat.mod_lt _ (by decide)
  have inside : index.val < entries.val.length := by rw [entries.property]; exact indexValid
  have startValid : slots.next.val < 8 := valid
  obtain ⟨step, next, add, mod, val⟩ := next_index index indexValid
  have nextValid : next.val < 8 := by rw [val]; exact Nat.mod_lt _ (by decide)
  have advance : next.val = (slots.next.val + (j + 1)) % 8 := by
    rw [val, atIndex]
    omega
  rw [feelite.number.WideSlots.store_loop, Std.loop.eq_1] at run
  obtain ⟨flow, body, rest⟩ := NumberStorageProof.bind_returned run
  have facts : loopBranchValid slots.next next flow := by
    simp only [Std.uncurry_apply_pair, feelite.number.WideSlots.store_loop.body,
      read_slot entries index (List.getElem?_eq_getElem inside), Std.bind_ok] at body
    cases cell : entries.val[index.val] with
    | none =>
      have guard : index < 8#usize := indexValid
      simp only [cell, add, mod, Std.bind_ok, massert, ite_eq_left guard] at body
      obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
      obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
      obtain ⟨⟨_, _⟩, _, body⟩ := NumberStorageProof.bind_returned body
      obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
      rw [← Result.ok_injective body]
      exact nextValid
    | some pointer =>
      simp only [cell] at body
      obtain ⟨⟨owned, back⟩, _, body⟩ := NumberStorageProof.bind_returned body
      cases owned with
      | some value =>
        simp only [add, mod, Std.bind_ok] at body
        obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
        rw [← Result.ok_injective body]
        exact nextValid
      | none =>
        simp only [add, mod, Std.bind_ok] at body
        by_cases wrap : next = slots.next
        · obtain ⟨step', next', add', mod', val'⟩ := next_index slots.next startValid
          have guard : slots.next < 8#usize := startValid
          simp only [ite_eq_left wrap, add', mod', Std.bind_ok,
            massert, ite_eq_left guard] at body
          obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
          obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
          obtain ⟨⟨_, _⟩, _, body⟩ := NumberStorageProof.bind_returned body
          obtain ⟨_, _, body⟩ := NumberStorageProof.bind_returned body
          rw [← Result.ok_injective body]
          change next'.val < 8
          rw [val']
          exact Nat.mod_lt _ (by decide)
        · simp only [ite_eq_right wrap] at body
          rw [← Result.ok_injective body]
          exact ⟨rfl, wrap⟩
  cases flow with
  | done result =>
    have same : result = out := Result.ok_injective rest
    exact same ▸ facts
  | cont state =>
    obtain ⟨i, entries'⟩ := state
    change i = next ∧ i ≠ slots.next at facts
    obtain ⟨rfl, different⟩ := facts
    have more : j + 1 < 8 := by
      by_contra! last
      have jLast : j + 1 = 8 := by omega
      apply different
      apply UScalar.eq_of_val_eq
      rw [advance, jLast]
      omega
    exact loop_next_valid slots w (j + 1) more i advance entries' valid out rest
termination_by 8 - j
decreasing_by omega

theorem publish_valid (slots : WideSlots) (span : Span) (op : Str)
    (d : FixedExactDecimal) (valid : ValidSlots slots) (out : Outcome Value × WideSlots)
    (run : publish slots span op d = .ok out) : ValidSlots out.2 := by
  unfold publish at run
  obtain ⟨⟨stored, updated⟩, storedRun, mapped⟩ := NumberStorageProof.bind_returned run
  rw [← (Result.ok_injective mapped)]
  change ValidSlots updated
  unfold RootCall.eval.numeric.store at storedRun
  obtain ⟨choice, _, returned⟩ := NumberStorageProof.bind_returned storedRun
  cases choice with
  | none =>
    obtain ⟨_, _, returned⟩ := NumberStorageProof.bind_returned returned
    have same : slots = updated := congrArg Prod.snd (Result.ok_injective returned)
    exact same ▸ valid
  | some choice =>
    obtain ⟨⟨n, final⟩, placement, packed⟩ := NumberStorageProof.bind_returned returned
    have slotsEq := congrArg Prod.snd (Result.ok_injective packed)
    dsimp only at slotsEq
    subst updated
    cases choice with
    | Narrow n =>
      rw [NumberStorageProof.place.1] at placement
      have same : slots = final := congrArg Prod.snd (Result.ok_injective placement)
      exact same ▸ valid
    | Wide w =>
      unfold NumberStorage.place at placement
      obtain ⟨⟨p, after⟩, storeRun, encoded⟩ := NumberStorageProof.bind_returned placement
      have slotsEq := congrArg Prod.snd (Result.ok_injective encoded)
      dsimp only at slotsEq
      subst final
      unfold feelite.number.WideSlots.store at storeRun
      have count : Slice.len slots.slots.to_slice = 8#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.val_to_slice, slots.slots.property]
      simp only [Std.lift, Std.bind_ok, count] at storeRun
      obtain ⟨⟨q, entries, index⟩, loopRun, assembled⟩ :=
        NumberStorageProof.bind_returned storeRun
      have same : (⟨entries, index⟩ : WideSlots) = after :=
        congrArg Prod.snd (Result.ok_injective assembled)
      rw [← same]
      change index.val < 8
      have first : slots.next.val = (slots.next.val + 0) % 8 := by
        simp [Nat.mod_eq_of_lt (show slots.next.val < 8 from valid)]
      exact loop_next_valid slots w 0 (by decide) slots.next first slots.slots valid _ loopRun

theorem publish_result :
  ∀ slots span op v, ValidSlots slots →
    PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf v)) → Checked v span op slots (publish slots span op v) := by
  intro slots span op d valid contracts
  let wrap : Outcome Number × WideSlots → Outcome Value × WideSlots :=
    fun (result, out) =>
      ((match result with | .Ok n => .Ok (.Number n) | .Err f => .Err f), out)
  have mapped : publish slots span op d =
      Std.bind (RootCall.eval.numeric.store slots span op d) (fun pair => .ok (wrap pair)) := by
    unfold publish
    apply congrArg (Std.bind (RootCall.eval.numeric.store slots span op d))
    funext pair
    cases pair
    rfl
  constructor
  · intro fit content
    have run := storage_run slots span op d valid contracts fit content
    rw [mapped]
    apply NumberStorageProof.run_map (f := wrap) run
    exact fun (result, out) h =>
        ⟨h.2.1, h.1, fun fields => by
          obtain ⟨n, rfl, stored⟩ := h.2.2 fields
          exact ⟨n, rfl, stored⟩⟩
  · intro outside
    have eqValue : PublicClassificationSpec.valueOf d = RestatementView.value d := by
      rw [BoundaryCommon.valueOf_eq]
      unfold RestatementView.value RestatementView.coefficientValue
      unfold PublicClassificationSpec.coefficientValue
      cases d.negative <;> simp
    rw [eqValue] at contracts outside
    have rejected := BoundaryCommon.store_rejected slots span op d contracts outside
    have same : publish slots span op d = overflow slots span op := by
      rw [mapped, rejected, Std.bind_assoc]
      unfold overflow
      apply congrArg (Std.bind (feelite.eval.numeric.range_overflow span op))
      funext failure
      rw [Std.bind_ok]
    refine ⟨same, fun out run => ?_⟩
    rw [same] at run
    unfold overflow overflowAs at run
    cases range : feelite.eval.numeric.range_overflow span op with
    | ret failure =>
      simp only [range, Std.bind_ok] at run
      exact (Result.ok_injective run) ▸ valid
    | vis _ _ =>
      simp only [range, Std.bind_vis] at run
      exact (vis_not_ok run).elim
    | div =>
      simp only [range, Std.bind_div] at run
      exact (div_not_ok run).elim

end Feelite.DecimalRootCaller
