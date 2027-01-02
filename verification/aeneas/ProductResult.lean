import SumResult
import AggregatePairProgram
import ProductBoundary
import CallLowering
import Batteries.Tactic.OpenPrivate

namespace Feelite.ProductResult

open Aeneas Aeneas.Std

noncomputable section

section

open BoundarySpec (Classified)
open RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open feelite.number (WideSlots Number)
open OperandCall.value (Value)
open ProgramExtract.program (Program)
open AggregatePairProgram (productKernel)
open private rational_eq_value from BoundaryCommon

private theorem pair_kernel (search : BoundaryFinalStatementTypes.OperandSearch)
    (lib : ProductBoundary.Contracts) (p : Program) (a b : Number)
    (aFits : Fits 38 (toRational (stored a))) (bFits : Fits 38 (toRational (stored b)))
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) :
    ∃ src d, ProductReader.operands (SumCost.pair a b) = .ok src ∧
      StackExtract.feelite_decnum.fixed_exact.product.fixed_product ProductReader.reader ProductReader.copy src =
        .ok (.Ok d) ∧
      productKernel p a b = .ok (.Ok d) ∧
      SumBoundary.StoredView (toRational (stored a) * toRational (stored b)) (.Ok d) := by
  let xs := SumCost.pair a b
  have read : WideReads ∨ IsNarrow a ∧ ∀ n ∈ [b], IsNarrow n :=
    reads.imp id (fun h => ⟨h.1, fun n mem => (List.mem_singleton.mp mem).symm ▸ h.2⟩)
  obtain ⟨src, _, _, r, start, _, returned, correct⟩ :=
    ProductReader.result search lib.mapping lib.copies lib.arithmetic xs a [b] (stored a) [stored b]
      rfl rfl rfl read (show 1 < 2 ^ 63 by decide)
  have correct : SumBoundary.StoredView (toRational (stored a) * toRational (stored b)) r := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using correct
  cases r with
  | Err e =>
    cases e
    exact (correct (DecimalSum.machine_fits (DecimalStorage.mul aFits bFits))).elim
  | Ok d =>
    refine ⟨src, d, start, returned, ?_, correct⟩
    change Std.bind (ProductReader.operands xs) (fun i =>
      StackExtract.feelite_decnum.fixed_exact.product.fixed_product ProductReader.reader ProductReader.copy i) = _
    rw [start, Std.bind_ok, returned]

private theorem pair_of_result (search : BoundaryFinalStatementTypes.OperandSearch)
    (lib : ProductBoundary.Contracts) :
    ∀ (slots : WideSlots) (p : Program) (op : Str) (a b : Number),
      ValidSlots slots → Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) → ProgramSum.KernelContent (productKernel p a b) →
      Run (∀ d, productKernel p a b = .ok (.Ok d) → SelectsNarrow (toFixed d) ∨ SumBoundary.StorageReturnsAt slots d)
        (ProductDispatch.compute slots (SumCost.pair a b) (ProgramProof.scaleOf p.environment)
          p.program.origin.span op)
        (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok (.Number n) ∧
          toRational (stored n) = toRational (stored a) * toRational (stored b) ∧
          Classified (stored n) ∧ DivisionNormalizeCanonical.Canonical (SumLink.decimal (stored n).1)) := by
  intro slots p op a b valid aFits bFits reads content
  let xs := SumCost.pair a b
  let span := p.program.origin.span
  let q := toRational (stored a) * toRational (stored b)
  have fits : Fits 76 q := DecimalStorage.mul aFits bFits
  obtain ⟨src, d, start, returned, kernelRun, correct⟩ := pair_kernel search lib p a b aFits bFits reads
  let r := (.Ok d : core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
    feelite.feelite_decnum.fixed_exact.normalized.FixedExactError)
  have calls d (eq : r = .Ok d) := content d (kernelRun.trans (congrArg Result.ok eq))
  obtain ⟨d', output, publication⟩ :=
    (ProductBoundary.publication_of_stored slots span op q r correct
      (fun d eq =>
        let c := (calls d eq).1.1
        ⟨c.classification.contracts, c.exponent, c.branch, c.fromResidual⟩)
      (fun d eq => (calls d eq).1.2)).2 fits valid
  dsimp only [r] at output
  cases output
  have store (wide : ¬ SelectsNarrow (toFixed d)) : StoreValue := by
    let f := toFixed d
    have observed : DivisionSpec.exactValue (SumLink.decimal f) = q ∧
        DivisionNormalizeCanonical.Canonical (SumLink.decimal f) := correct
    have value : RestatementView.value f = q := (SumLink.decimal_value f).symm.trans observed.1
    have domain : Fits 76 (DecimalStoredNumber.rational f) := by rwa [rational_eq_value, value]
    let c := (calls d rfl).1.1
    have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
        (Fits 76 (DecimalStoredNumber.rational f)) := by
      rw [rational_eq_value]
      exact ⟨c.classification.contracts, c.exponent, c.branch, c.fromResidual⟩
    obtain ⟨classification, _, _, selected, _⟩ := DecimalStoredNumber.storage_selected f library
    obtain ⟨choice, computed, _, select⟩ := selected domain
    cases choice with
    | Narrow n =>
      have fitsF : Fits 76 (RestatementView.value f) := by rwa [value]
      obtain ⟨_, run, _, _, width⟩ := NumberStorageProof.selected (c.exponent fitsF) f classification
      exact False.elim (wide (width.mpr ⟨n, Result.ok_injective (run.symm.trans select)⟩))
    | Wide w =>
      exact (calls d rfl).2 w
        ((DecimalStoredNumber.stored_exact_eq d library.classification).trans computed)
  obtain ⟨_, h, published⟩ := publication store
  cases h
  change Run _ (ProductBoundary.ProductRun slots xs span op) _
  rw [ProductBoundary.run_of_kernel slots xs span op src (.Ok d) start returned]
  exact ⟨published.1, fun returns => published.2 (returns d kernelRun)⟩

def Checks.pair : Prop :=
  BoundaryFinalStatementTypes.OperandSearch → ProductBoundary.Contracts →
  SumResult.Pair ProductDispatch.compute (· * ·) AggregatePairProgram.productKernel

theorem pair : Checks.pair := by
  intro search library slots p op a b slotValid fitA fitB reads content
  have checked := pair_of_result search library slots p op a b
    slotValid fitA fitB reads content
  refine ⟨?_, checked.2⟩
  intro out run
  obtain ⟨valid, n, eq, value, classified, canonical⟩ := checked.1 out run
  exact ⟨valid, n, eq, ⟨stored n, rfl, value, classified, canonical⟩⟩

def Checks.pairFromWords : Prop :=
  BoundaryFinalStatementTypes.OperandSearch →
  ProductBoundary.FromWords
    (SumResult.Pair ProductDispatch.compute (· * ·) AggregatePairProgram.productKernel)

theorem pairFromWords : Checks.pairFromWords :=
  fun search => ProductBoundary.viaWords (pair search)

end

section

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Holds Outcome Span)
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open feelite.diagnostic (Diagnostic)
open feelite.number (Number WideNumber WideSlots)
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open OutcomeCall.syntax.names (Builtin)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open ProgramProof (Inputs start ProgramTake ConstantReturns emptyWideSlots scaleOf limitsOf)
open ProgramExtract.environment (EvaluationLimits)
open private pairChecked from SumResult
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearAggregateExtract.eval.linear (LinearProgram)
open LinearAggregateExtract.eval.source_eval (evaluate run_next)
open CallInstructions CallLowering CallExecution
open SumCost (builtin)
open NumberStorageProof (bind_returned)

private theorem call_of_returned
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library)
    (p : Program) (root left right : Expr) (fn : Builtin) (a b : Number)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (polls : Polls) (s : Evaluation) (steps : Usize) (admitted : AggregateRun.TwoSteps steps)
    (first : polls 0#u32 s.context = .ok false)
    (second : polls 1#u32 s.context = .ok false)
    (third : polls 2#u32 s.context = .ok false)
    {result} (returned : evaluate.answer.observed polls s p.program steps = .ok result) :
    ∃ out, StackExtract.eval.eval_builtin_values s root.span fn (builtinName fn)
      ⟨twoArguments (.Number a) (.Number b), 4#u8, none⟩ = .ok out := by
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  have same : p.program = program :=
    Result.ok_injective (compiled.symm.trans (lower_builtin_two borrowed cloned lib root left right fn a b shape lhs rhs))
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site left) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At program 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site right) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have argLeft : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have argRight : Index program.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
  have copyArg (n : Number) :
      LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) = .ok (.Number n) := by
    simp only [LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  obtain ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩ := admitted
  have guard₁ := AggregateRun.admitted polls 0#u32 s steps afterLeft payL first
  have guard₂ := AggregateRun.admitted polls 1#u32 s afterLeft afterRight payR second
  have guard₃ := AggregateRun.admitted polls 2#u32 s afterRight afterCall payC third
  have leftStep := copy_admitted (next := 1#u32) load argLeft (copyArg a)
    (items := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) (offset := 1)
    rfl (by scalar_tac) guard₁ (by rfl)
  have rightStep := copy_admitted (next := 2#u32) loadRight argRight (copyArg b)
    (items := [.Null, .Number a, .Null]) (bound := by simp; scalar_tac) (offset := 2)
    rfl (by scalar_tac) guard₂ (by rfl)
  simp only [List.set] at leftStep rightStep
  rw [same, evaluate.answer.observed_start] at returned
  simp only [initial_three (program := program) rfl, initial_budget, Std.bind_ok] at returned
  rw [run_next.answer.observed_next] at returned
  simp only [leftStep, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch] at returned
  rw [run_next.answer.observed_next] at returned
  simp only [rightStep, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch] at returned
  have callAt : At program 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index program.calls 0#u32 = .ok ⟨.Builtin fn, 2#u32, none⟩ := index_vector _ _ rfl rfl
  have stepCall := step_builtin (polls := polls) rangeClone asRef s ⟨afterRight⟩
    0#u32 1#u32 0#u32 2#u32 fn (builtinName fn) twoWindow
    (twoArguments (.Number a) (.Number b)) callAt entry rfl (double_window 2#u32 .Null (.Number a) (.Number b))
  rw [guarded_admitted (pc := 3#u32) guard₃ rfl] at stepCall
  rw [run_next.answer.observed_next, stepCall] at returned
  obtain ⟨_, stepped, _⟩ := bind_returned returned
  unfold callOutcome at stepped
  simp only [numeric_pair_kind] at stepped
  obtain ⟨out, computed, _⟩ := bind_returned stepped
  exact ⟨out, (Std.bind_ok (4#u8) _).symm.trans computed⟩

private theorem host_of_returned (take : ProgramTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (polls : Polls)
    (limits : EvaluationLimits) (budget : limitsOf p.environment = .ok limits)
    {reply} (returned : Program.evaluate_with_context.observed polls p none ctx = .ok reply) :
    ∃ result, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok result := by
  have viewed := i.borrowed
  unfold ProgramProof.Viewed at viewed
  simp only [Program.evaluate_with_context.observed, ProgramProof.initial_evaluator, Std.bind_ok,
    Program.run.observed, core.option.Option.map, viewed, Std.bind_assoc] at returned
  obtain ⟨⟨inner, registers, slots⟩, host, _⟩ := bind_returned returned
  have projected := ProgramProof.host take polls p.program none p.environment ctx limits none i.callbacks
    budget rfl i.environment
  simp only [host, bind_tc_ok] at projected
  obtain ⟨answer, computed, _⟩ := bind_returned projected.symm
  unfold OutcomeCall.eval.evaluate_host_aware_from_state.observed at computed
  obtain ⟨result, evaluation, _⟩ := bind_returned computed
  exact ⟨result, evaluation⟩

private theorem product_of_returned (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (c : ProgramSum.Contracts)
    (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (limits : EvaluationLimits)
    (cost : limitsOf p.environment = .ok limits) (paid : AggregateRun.TwoSteps limits.steps)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : e.kind = .Builtin (builtin .Product) (binaryArgs l r))
    (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (first : polls 0#u32 ctx = .ok false) (second : polls 1#u32 ctx = .ok false)
    (third : polls 2#u32 ctx = .ok false)
    (ha : IsNarrow a ∨ WideReads) (hb : IsNarrow b ∨ WideReads)
    {reply} (returned : Program.evaluate_with_context.observed polls p none ctx = .ok reply) :
    ∃ computed, ProductDispatch.compute emptyWideSlots (SumCost.pair a b) (scaleOf p.environment)
      p.program.origin.span (builtinName (builtin .Product)) = .ok computed := by
  let op := builtinName (builtin .Product)
  let s := start i ctx limits
  obtain ⟨_, inside⟩ := host_of_returned take p i ctx polls limits cost returned
  obtain ⟨out, call⟩ :=
    call_of_returned borrowed cloned rangeClone asRef c.library p e l r (builtin .Product) a b
      compiled shape lhs rhs polls s limits.steps paid first second third inside
  have routed := ProductDispatch.dispatch c.text c.backing c.transpose s e.span op ⟨SumCost.pair a b, 4#u8, none⟩
  have accepted := SumCost.bound e.span op a b
  have charge := SumCost.charge c.projection c.fold a b ha hb
  rw [accepted] at routed
  simp only [charge, PowerAccountSpend.zero, Std.bind_ok, Std.uncurry_apply_pair,
    show (SumCost.pair a b).val.length = 2 by rfl, Nat.reduceEqDiff, ↓reduceIte] at routed
  change StackExtract.eval.eval_builtin_values s e.span
    (.Regular (.Aggregate (.Numeric .Product))) op ⟨SumCost.pair a b, 4#u8, none⟩ = _ at call
  rw [routed] at call
  obtain ⟨ans, answer, _⟩ := bind_returned call
  have span := (AggregateSum.pair_origin borrowed cloned c.library p e l r (builtin .Product) a b
    compiled shape lhs rhs).1
  rw [span]
  exact ⟨ans, answer⟩

private theorem empty_store (w : WideNumber) :
    feelite.number.WideSlots.store emptyWideSlots w = (do
      let p ← newWide w
      let q ← cloneWide p
      .ok (p, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩)) := by
  unfold feelite.number.WideSlots.store
  simp only [Std.lift, Std.bind_ok]
  have length : (Slice.len emptyWideSlots.slots.to_slice) = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, emptyWideSlots]
  rw [length, feelite.number.WideSlots.store_loop, Std.loop.eq_1]
  have empty : Array.index_mut_usize emptyWideSlots.slots 0#usize =
      .ok (none, emptyWideSlots.slots.set 0#usize) := by
    simp [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, emptyWideSlots]
  have same : emptyWideSlots.slots.set 0#usize none = emptyWideSlots.slots := by
    apply Aeneas.Std.Array.ext
    rfl
  obtain ⟨added, add, addVal⟩ :=
    DivisionProof.checked (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have add_eq : added = 1#usize := UScalar.eq_of_val_eq (by simpa using addVal)
  obtain ⟨reduced, rem, remVal⟩ :=
    DivisionProof.checked (Usize.rem_spec (x := 1#usize) (y := 8#usize) (by decide))
  have rem_eq : reduced = 1#usize := UScalar.eq_of_val_eq (by simpa using remVal)
  have initial : emptyWideSlots.next = 0#usize := rfl
  rw [initial]
  simp only [feelite.number.WideSlots.store_loop.body, empty, Std.bind_ok, Std.uncurry_apply_pair, same,
    add, add_eq, rem, rem_eq, newWide, cloneWide,
    Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext p
  apply congrArg (Std.bind _)
  funext q
  have update : Array.update emptyWideSlots.slots 0#usize (some q) =
      .ok (emptyWideSlots.slots.set 0#usize (some q)) := by
    simp [Array.update, emptyWideSlots]
    apply Aeneas.Std.Array.ext
    rfl
  simp [massert, update]

private theorem place_expected (storage : feelite.number.NumberStorage)
    (content : ∀ w, storage = .Wide w → WideNewValue) :
    Run (∀ w, storage = .Wide w → StoreReturnsAt emptyWideSlots w)
      (feelite.number.NumberStorage.place storage emptyWideSlots)
      (fun (n, _) => n = NumberStorageSpec.placeResult storage) := by
  cases storage with
  | Narrow n =>
    exact ⟨fun _ h => congrArg Prod.fst (Result.ok_injective h).symm,
      fun _ => ⟨(.Narrow n, emptyWideSlots), rfl⟩⟩
  | Wide w =>
    have newValue := content w rfl
    have noneReusable : ¬ Reusable emptyWideSlots := by
      rintro ⟨i, p, v, back, cell, _, _⟩
      change (List.replicate 8 (none : Option Pointer))[i]? = some (some p) at cell
      rw [List.getElem?_replicate] at cell
      split at cell <;> cases cell
    simp only [feelite.number.NumberStorage.place, empty_store, Std.bind_assoc]
    constructor
    · intro out run
      obtain ⟨p, hp, next⟩ := NumberStorageProof.bind_returned run
      obtain ⟨q, hq, result⟩ := NumberStorageProof.bind_returned next
      simp only [Std.bind_ok, Std.uncurry_apply_pair] at result
      cases Result.ok_injective result
      exact congrArg feelite.number.Repr.Wide (newValue w p hp)
    · intro returns
      obtain ⟨p, hp⟩ := (returns w rfl).2 noneReusable
      have canonical := newValue w p hp
      subst p
      obtain ⟨q, hq⟩ := (returns w rfl).1
      refine ⟨(.Wide ⟨w⟩, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩), ?_⟩
      simp only [hp, hq, Std.bind_ok, Std.uncurry_apply_pair]

open private rational_eq_value from BoundaryCommon in
open private valueEq from ProgramSum in
private theorem expected_product (search : BoundaryFinalStatementTypes.OperandSearch)
    (lib : ProductBoundary.Contracts) (p : Program) (a b : Number) (op : Str)
    (fitA : Fits 38 (toRational (stored a))) (fitB : Fits 38 (toRational (stored b)))
    (ha : IsNarrow a ∨ WideReads) (hb : IsNarrow b ∨ WideReads)
    (content : ProgramSum.EmptyKernelContent (AggregatePairProgram.productKernel p a b))
    (reads : ProgramSum.KernelPublicationReads (AggregatePairProgram.productKernel p a b)) :
    let q := toRational (stored a) * toRational (stored b)
    let run := ProductDispatch.compute emptyWideSlots (SumCost.pair a b) (scaleOf p.environment)
      p.program.origin.span op
    ∃ n, Holds (stored n) q ∧ (WideReads ∨ IsNarrow n) ∧
      Run (ProgramSum.KernelReturnsAt emptyWideSlots (AggregatePairProgram.productKernel p a b))
        run (fun (out, _) => out = .Ok (.Number n)) := by
  let xs := SumCost.pair a b
  let span := p.program.origin.span
  let q := toRational (stored a) * toRational (stored b)
  have fit := DecimalStorage.mul fitA fitB
  have read : WideReads ∨ IsNarrow a ∧ IsNarrow b := by
    rcases ha with narrowA | wide
    · exact hb.elim (fun narrowB => .inr ⟨narrowA, narrowB⟩) Or.inl
    · exact .inl wide
  obtain ⟨src, d, made, returned, kernel, storedView⟩ :=
    pair_kernel search lib p a b fitA fitB read
  let f := toFixed d
  have observed : DivisionSpec.exactValue (SumLink.decimal f) = q ∧
      DivisionNormalizeCanonical.Canonical (SumLink.decimal f) := storedView
  have value : RestatementView.value f = q := (SumLink.decimal_value f).symm.trans observed.1
  have fits : Fits 76 (RestatementView.value f) := value ▸ fit
  let calls := (content d kernel).1.1
  have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (DecimalStoredNumber.rational f)) := by
    rw [rational_eq_value]
    exact ⟨calls.classification.contracts, calls.exponent, calls.branch, calls.fromResidual⟩
  have domain : Fits 76 (DecimalStoredNumber.rational f) := by rwa [rational_eq_value]
  obtain ⟨classification, classified, _, selected, _⟩ := DecimalStoredNumber.storage_selected f contracts
  obtain ⟨choice, storedAt, fields, _⟩ := selected domain
  have selectedAt : SumBoundary.storageChoice d = .ok (some choice) :=
    (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans storedAt
  let n := NumberStorageSpec.placeResult choice
  have held : Holds (stored n) q := by
    have fields' : stored n = (f, classification) := by
      rw [← fields]
      cases choice <;> rfl
    exact ⟨(valueEq _).trans (show toRational (stored n) = q by rw [fields', toRational]; exact value),
      fields'.symm ▸ classified⟩
  have reading : WideReads ∨ IsNarrow n := by
    cases eq : choice with
    | Narrow _ =>
      exact Or.inr (by change IsNarrow (NumberStorageSpec.placeResult choice); rw [eq]; trivial)
    | Wide w => exact Or.inl (reads d w kernel (eq ▸ selectedAt))
  refine ⟨n, held, reading, ?_⟩
  have place := place_expected choice (fun w h => (content d kernel).2 w (h ▸ selectedAt) |>.1)
  change Run _ (ProductBoundary.ProductRun emptyWideSlots xs span op) _
  rw [ProductBoundary.run_of_kernel emptyWideSlots xs span op src (.Ok d) made returned]
  have store :
      feelite.eval.numeric.store_exact emptyWideSlots span op d =
        Std.bind (feelite.number.NumberStorage.place choice emptyWideSlots)
          (fun (n, slots) => .ok (.Ok n, slots)) := by
    unfold feelite.eval.numeric.store_exact
    change Std.bind (SumBoundary.storageChoice d) _ = _
    rw [selectedAt, Std.bind_ok]
    erw [(content d kernel).1.2]
    simp only [BoundaryCallerPremises.okOrElseModel, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    rfl
  simp only [SumBoundary.publishSum, store, Std.bind_assoc]
  refine ⟨?_, ?_⟩
  · intro out done
    obtain ⟨⟨num, slots⟩, step, finish⟩ := bind_returned done
    simp only [Std.bind_ok, Std.uncurry_apply_pair] at finish
    cases Result.ok_injective finish
    change core.result.Result.Ok (Value.Number num) = .Ok (.Number n)
    rw [place.1 _ step]
  · intro returns
    obtain ⟨⟨num, slots⟩, step⟩ := place.2 (fun w eq => returns d kernel w (eq ▸ selectedAt))
    exact ⟨(.Ok (.Number num), slots), by simp only [step, Std.bind_ok, Std.uncurry_apply_pair]⟩

private theorem run_of_eq {α : Type} {condition : Prop} {run : Result α} {reply : α}
    (returned : run = .ok reply) : Run condition run (· = reply) :=
  ⟨fun _ h => Result.ok_injective (h.symm.trans returned), fun _ => ⟨reply, returned⟩⟩

def Checks.observed : Prop :=
  ProgramSum.Contracts → BoundaryFinalStatementTypes.OperandSearch → ProductBoundary.Contracts →
  SumResult.PairObserved .Product (· * ·) AggregatePairProgram.productKernel

theorem observed (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c search lib take p i ctx e l r a b polls x y z
    compiled shape lhs rhs fitA fitB first second third inputs
  let op := CallLowering.builtinName (SumCost.builtin .Product)
  obtain ⟨limits, cost, route⟩ := AggregateSum.numeric_pair_observed borrowed cloned rangeClone asRef c.library
    take ProductDispatch.dispatch c.dispatch c.fold p i ctx e l r a b polls x y z compiled shape lhs rhs
    first second third (fun hx hy hz lim configured paid => by
      obtain ⟨ha, hb, _, _⟩ := inputs hx hy hz lim configured paid
      exact ⟨ha.imp id And.right, hb.imp id And.right⟩)
  refine ⟨limits, cost, ?_⟩
  rcases route with stopped | limited | ⟨_, _, _, _, full⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  refine pairChecked borrowed cloned .Product take p i ctx e l r a b polls x y z limits cost c
    compiled shape lhs rhs first second third (fun hx hy hz paid => ?_)
  obtain ⟨ha, hb, content, reads⟩ := inputs hx hy hz limits cost paid
  have accessA := ha.imp id And.right
  have accessB := hb.imp id And.right
  obtain ⟨n, held, allowed, computed⟩ :=
    expected_product search lib p a b op fitA fitB accessA accessB content reads
  have publication (out : BoundarySpec.Outcome Value × WideSlots)
      (h : ProductDispatch.compute emptyWideSlots (SumCost.pair a b) (ProgramProof.scaleOf p.environment)
        p.program.origin.span op = .ok out) := by
    obtain ⟨reply, slots⟩ := out
    have eq := computed.1 (reply, slots) h
    change reply = .Ok (.Number n) at eq
    subst reply
    exact full.2 n _ slots h held allowed
  refine ⟨hx, hy, hz, ?_, ?_⟩
  · intro answer returned
    obtain ⟨out, executed⟩ :=
      product_of_returned borrowed cloned rangeClone asRef c take p i ctx e l r a b polls limits cost paid
        compiled shape lhs rhs (hx ▸ first) (hy ▸ second hx) (hz ▸ third hx hy) accessA accessB returned
    have published := publication out executed
    refine ⟨?_, ?_⟩
    · intro fit
      obtain ⟨m, holds, classified, done⟩ := published.1 fit
      exact ⟨m, holds, classified, Result.ok_injective (returned.symm.trans done)⟩
    · intro outside
      obtain ⟨d, report, done⟩ := published.2 outside
      exact ⟨d, report, Result.ok_injective (returned.symm.trans done)⟩
  · intro returns
    obtain ⟨out, executed⟩ := computed.2 returns.2.2
    have published := publication out executed
    by_cases fit : Fits 38 (toRational (stored a) * toRational (stored b))
    · obtain ⟨n, _, _, done⟩ := published.1 fit
      exact ⟨_, done⟩
    · obtain ⟨d, _, done⟩ := published.2 fit
      exact ⟨_, done⟩

def Checks.context : Prop :=
  ProgramSum.Contracts → BoundaryFinalStatementTypes.OperandSearch → ProductBoundary.Contracts →
  SumResult.PairContextResult .Product (· * ·) AggregatePairProgram.productKernel

theorem context (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  intro c search lib take p i ctx reply e l r a b
    compiled shape lhs rhs fitA fitB checked inputs
  obtain ⟨limits, cost, run⟩ := observed borrowed cloned rangeClone asRef c search lib take p i ctx e l r a b
    Polls.fixed reply reply reply compiled shape lhs rhs fitA fitB checked (fun _ => checked) (fun _ _ => checked)
    (fun h _ _ => inputs h)
  rw [ProgramProof.fixed_program] at run
  exact ⟨limits, cost, run.map (fun _ ⟨h, _, _, v⟩ => ⟨h, v⟩)⟩

def Checks.basic : Prop :=
  ProgramSum.Contracts → BoundaryFinalStatementTypes.OperandSearch → ProductBoundary.Contracts →
  SumResult.PairBasic .Product (· * ·) AggregatePairProgram.productKernel

theorem basic (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic := by
  intro c search lib take unset viewed heap p i e l r a b
    compiled shape lhs rhs fitA fitB inputs
  let op := CallLowering.builtinName (SumCost.builtin .Product)
  let returns := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
    ProgramSum.KernelReturnsAt emptyWideSlots (AggregatePairProgram.productKernel p a b)
  obtain ⟨ctx, created, _, poll⟩ := ProgramProof.fresh unset viewed heap
  obtain ⟨limits, cost, evaluated⟩ := context borrowed cloned rangeClone asRef c search lib take p i ctx false e l r a b
    compiled shape lhs rhs fitA fitB poll (fun _ => inputs)
  have evaluate : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  rw [← evaluate] at evaluated
  refine ⟨ctx, limits, created, cost, ProgramProof.value_only p, ?_⟩
  rcases evaluated with stopped | limited | ⟨entered, _, run⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  refine .inr (.inr ⟨entered, ?_⟩)
  classical
  by_cases returned : ∃ reply, Program.evaluate p = .ok reply
  · obtain ⟨reply, h⟩ := returned
    have published := run.1 reply h
    refine ⟨?_, ?_⟩
    · intro fit
      obtain ⟨n, held, classified, rfl⟩ := published.1 fit
      exact ⟨n, held, classified, run_of_eq h, run_of_eq ((ProgramProof.value_only p).1 _ h)⟩
    · intro outside
      obtain ⟨d, report, rfl⟩ := published.2 outside
      exact ⟨d, report, run_of_eq h, run_of_eq ((ProgramProof.value_only p).2.1 _ h)⟩
  · have noShort : ¬ ∃ reply, Program.evaluate_value p = .ok reply := by
      rintro ⟨reply, eq⟩
      unfold Program.evaluate_value at eq
      obtain ⟨answer, computed, _⟩ := NumberStorageProof.bind_returned eq
      exact returned ⟨answer, computed⟩
    have noReturns : ¬ returns := fun premise => returned (run.2 premise)
    have cannotReturn {α : Type} {action : Result α} {post : α → Prop}
        (none : ¬ ∃ value, action = .ok value) : Run returns action post :=
      ⟨fun value eq => (none ⟨value, eq⟩).elim, fun supplied => (noReturns supplied).elim⟩
    obtain ⟨ha, hb, content, reads⟩ := inputs limits cost entered.2.2.2
    obtain ⟨n, held, readable, _⟩ :=
      expected_product search lib p a b op fitA fitB (ha.imp id And.right) (hb.imp id And.right) content reads
    refine ⟨?_, ?_⟩
    · intro fit
      exact ⟨n, held, (ExactStack.classifies held).mpr fit, cannotReturn returned, cannotReturn noShort⟩
    · intro outside
      obtain ⟨why, _, allowed, _⟩ := ExactStack.explanation c.projection c.text p.program.origin.span op n
        (toRational (stored a) * toRational (stored b)) held outside readable
      let d : feelite.diagnostic.Diagnostic :=
        ⟨p.program.origin.span, .Borrowed (toStr "NUMBER_OVERFLOW"), op, ExactStack.reason why,
          i.source.source_id, toStr "DMN-1.6/numeric-semantics"⟩
      exact ⟨d, ⟨why, allowed, (ProgramProof.Reports.of_borrowed rfl).range rfl⟩,
        cannotReturn returned, cannotReturn noShort⟩

def Checks.observedFromWords : Prop :=
  ProgramSum.Contracts → BoundaryFinalStatementTypes.OperandSearch →
  ProductBoundary.FromWords (SumResult.PairObserved .Product (· * ·) AggregatePairProgram.productKernel)

theorem observedFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  fun c search =>
    ProductBoundary.viaWords (observed borrowed cloned rangeClone asRef c search)

def Checks.contextFromWords : Prop :=
  ProgramSum.Contracts → BoundaryFinalStatementTypes.OperandSearch →
  ProductBoundary.FromWords (SumResult.PairContextResult .Product (· * ·) AggregatePairProgram.productKernel)

theorem contextFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  fun c search =>
    ProductBoundary.viaWords (context borrowed cloned rangeClone asRef c search)

def Checks.basicFromWords : Prop :=
  ProgramSum.Contracts → BoundaryFinalStatementTypes.OperandSearch →
  ProductBoundary.FromWords (SumResult.PairBasic .Product (· * ·) AggregatePairProgram.productKernel)

theorem basicFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  fun c search =>
    ProductBoundary.viaWords (basic borrowed cloned rangeClone asRef c search)

end

end
end Feelite.ProductResult

#print axioms Feelite.ProductResult.pair
#print axioms Feelite.ProductResult.observed
#print axioms Feelite.ProductResult.context
#print axioms Feelite.ProductResult.basic
#print axioms Feelite.ProductResult.pairFromWords
#print axioms Feelite.ProductResult.observedFromWords
#print axioms Feelite.ProductResult.contextFromWords
#print axioms Feelite.ProductResult.basicFromWords
