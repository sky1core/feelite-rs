import CProgramEntry
import PublicClassificationPremises
import SingleComputation
import ScalarPairPublic
import DivisionDelivery
import ScalarCallBindings
import ScalarSingle

namespace Feelite.ProgramSingle

open ProgramExtract.environment (EvaluationLimits)

open Aeneas Aeneas.Std
open BoundarySpec
open ProgramExtract
open program (Program)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerDiagnostics (Text)
open CallLowering (Library unaryArgs)
open ScalarEvaluation (firstReply oneLimit)
open LinearScalarExtract.eval.linear (LinearProgram Operation)
open ExactOperators (Projection)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open ScalarFrames (Prepared)
open ScalarSingle (builtin Parity)
open ScalarArguments (single)
open LinearScalarExtract.eval.source_eval (evaluate step step_refusal)
open ProgramDivision (Published fault)

noncomputable section

open RestatementView (stored IsNarrow SelectsNarrow WideReads WideCopyValue WideNewValue StoreReturnsFor Run)

def ResultFor (op : Str) (id : Label) (span : Span) (f : ScalarSingle.Function) (q : ℚ)
    (accept : Value → Prop) (reject : Diagnostic → Prop) : Prop :=
  match f with
  | .parity test =>
    Parity test q (fun b => accept (.Boolean b))
      (∃ d, Reports d op id span (toStr "INVALID_ARGUMENT") ∧ reject d)
  | .absolute => Published op id span |q| (fun n => accept (.Number n)) reject

def FullAt (op : Str) (p : Program) (i : Inputs p) (f : ScalarSingle.Function)
    (a : Number) (out : Returned) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span f (BoundarySpec.value (stored a))
    (fun v => out = .ok (.Ok (.Value v)))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (op : Str) (p : Program) (i : Inputs p) (f : ScalarSingle.Function)
    (a : Number) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span f (BoundarySpec.value (stored a))
    (fun v => Program.evaluate p = .ok (.Ok (.Value v)) ∧ Program.evaluate_value p = .ok (.Ok v))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

theorem publish (text : Text)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (polls : Polls)
    (op : Str) (site : p.program.origin.operation.text p.program = .ok op)
    (f : ScalarSingle.Function) (a : Number) (publication : f = .absolute → Projection)
    (limits : EvaluationLimits) (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    (calculated : Calculated f (value (stored a)) p.program.origin.span op
      (Prepared (start i ctx limits).wide_slots (scaleOf p.environment) p.program.origin.span
        (builtin f) op (single (.Number a))))
    (reads : ∀ x, Prepared (start i ctx limits).wide_slots (scaleOf p.environment) p.program.origin.span
      (builtin f) op (single (.Number a)) (.Ok (.Number x)) → WideReads ∨ IsNarrow x)
    (deliver : ∀ result, Prepared (start i ctx limits).wide_slots (scaleOf p.environment)
      p.program.origin.span (builtin f) op (single (.Number a)) result →
      ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
        .ok (result, { start i ctx limits with wide_slots := next })) :
    FullAt op p i f a (Program.evaluate_with_context.observed polls p none ctx) := by
  cases f with
  | parity test =>
    simp only [FullAt, ResultFor]
    simp only [Calculated] at calculated
    have link := returned take polls p i ctx limits cost
    refine calculated.map ?_ ?_
    · intro b ok
      obtain ⟨next, evaluated⟩ := deliver _ ok
      have valid : OutcomeCall.eval.publication.validate (.Boolean b) p.program.origin.span op = .ok (.Ok ()) := by
        simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
          PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
      exact link.1 _ (StackDelivery.accepted site evaluated valid).1
    · intro bad
      obtain ⟨next, evaluated⟩ := deliver _ bad
      let d := fault op none p.program.origin.span (toStr "INVALID_ARGUMENT")
        (toStr "parity is defined only for exact integers")
      refine ⟨mark i.source.source_id d, ⟨rfl, rfl, rfl, rfl⟩, link.2.1 d ?_⟩
      simpa only [OutcomeDelivery.withError, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
        List.length_nil, ↓reduceIte, d, fault] using (StackDelivery.failed evaluated).1
  | absolute =>
    obtain ⟨b, run, held⟩ := calculated
    exact (ScalarEvaluation.deliverNumeric text (publication rfl) p i ctx limits take cost polls op site _ deliver).2
      run held (reads b run)

noncomputable def absoluteFields (a : Number) := do
  let n ← (stored a).1.without_padding
  feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
    n.coefficient n.exponent false

def Stores (f : ScalarSingle.Function) (a : Number) : Prop :=
  f = .absolute → ∀ d, absoluteFields a = .ok d →
    SelectsNarrow d ∨ ∀ w, feelite.number.NumberStorage.select d (stored a).2 = .ok (.Wide w) →
      StoreReturnsFor w

def StoreContent (f : ScalarSingle.Function) (a : Number) : Prop :=
  f = .absolute → ∀ d, absoluteFields a = .ok d → ¬ SelectsNarrow d → WideNewValue ∧ WideCopyValue ∧ WideReads

def BothReturning (returns : Prop) (op : Str) (p : Program) (i : Inputs p) (f : ScalarSingle.Function)
    (a : Number) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span f (BoundarySpec.value (stored a))
    (fun v => Run returns (Program.evaluate p) (· = .Ok (.Value v)) ∧ Run returns (Program.evaluate_value p) (· = .Ok v))
    (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
      Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

private def AbsoluteFromEmpty : Prop :=
  NumberPadding.Contracts → ∀ (a : Number),
    (WideReads ∨ IsNarrow a) → ScalarSingle.SignClassified a →
    Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    StoreContent .absolute a →
    ∃ n, Holds (stored n) |value (stored a)| ∧ (WideReads ∨ IsNarrow n) ∧
      Run (Stores .absolute a) (feelite.number.Number.absolute a emptyWideSlots) (fun result => result.1 = n)

section

open NumberConstructionFinalStatementTypes (SignFields)
open NumberConstructionSpec (UnaryResult)
open PublicClassificationSpecIndependent (Decimal signedValue exactValue valueOf)
open RestatementView (coefficientValue narrowDomain narrowFlags encode ValidSlots)
open feelite.number (NumberStorage WideNumber WideSlots NarrowNumber NarrowFlags)
open private from_parts_fields narrow_magnitude scalar_padding_fields coefficient_observation signed_magnitude
  signed_modified sign_parts_value unary_of_fields from NumberConstructionProof
open private empty_place from ScalarPairPublic
open ScalarSingle (signPayload SignClassified)
open DivisionProof (checked)

private theorem placeSignFromEmpty (exponent : PublicClassificationSpec.I64ToI32Contract) (a : Number) (d : Decimal)
    (payload : signPayload a false = .ok d)
    (content : StoreContent .absolute a) :
    ∃ n, stored n = (d, (stored a).2) ∧ (WideReads ∨ IsNarrow n) ∧
      Run (Stores .absolute a)
        (Std.bind (NumberStorage.select d (stored a).2) (fun s => NumberStorage.place s emptyWideSlots))
        (fun result => result.1 = n) := by
  obtain ⟨s, selected, encoded, fields, width⟩ := NumberStorageProof.selected exponent d (stored a).2
  rw [selected, Std.bind_ok]
  cases s with
  | Narrow n =>
    rw [NumberStorageProof.place.1]
    refine ⟨.Narrow n, fields, Or.inr trivial, ?_, fun _ => ⟨_, rfl⟩⟩
    intro r returned
    cases Result.ok_injective returned
    rfl
  | Wide w =>
    have wide : ¬ SelectsNarrow d := by
      intro fit
      obtain ⟨_, n⟩ := width.1 fit
      cases n
    have contract := content rfl d payload wide
    have placed := empty_place w contract.1
    exact ⟨.Wide ⟨w⟩, fields, Or.inl contract.2.2, placed.1,
      fun returns => placed.2 ((returns rfl d payload).resolve_left wide w selected)⟩

private theorem signHolds {a n : Number} {d : Decimal}
    (meaning : signedValue d = |signedValue (stored a).1|)
    (fields : stored n = (d, (stored a).2)) (classification : SignClassified a) :
    Holds (stored n) |value (stored a)| := by
  have h : UnaryResult (fun q => |q|) (stored a) n :=
    unary_of_fields (n := a) (m := n) (negative := false) fields
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using meaning)
  have c := ScalarSingle.sign_observation h h.1.symm classification
  refine ⟨?_, c⟩
  change PublicClassificationSpec.valueOf (stored n).1 = |PublicClassificationSpec.valueOf (stored a).1|
  simpa only [BoundaryRoundProof.stored_eq] using h.1

private theorem wideAbsoluteFromEmpty (padding : NumberPadding.Contracts)
    (ptr : RestatementView.Pointer) (reads : WideReads) (classed : SignClassified (.Wide ptr))
    (exponent : PublicClassificationSpec.I64ToI32Contract) (content : StoreContent .absolute (.Wide ptr)) :
    ∃ n, Holds (stored n) |value (stored (.Wide ptr))| ∧ (WideReads ∨ IsNarrow n) ∧
      Run (Stores .absolute (.Wide ptr)) (feelite.number.Number.absolute (.Wide ptr) emptyWideSlots)
        (fun result => result.1 = n) := by
  let source := ptr.val.numeric
  obtain ⟨stripped, strip, same⟩ := NumberPadding.withoutPadding padding source
  let parts : Decimal := { stripped with negative := false }
  let d := NumberStorageSpec.fromPartsFields parts
  have payload : signPayload (.Wide ptr) false = .ok d := by
    unfold signPayload
    change Std.bind source.without_padding _ = _
    rw [strip, Std.bind_ok]
    exact from_parts_fields parts
  have read := reads ptr
  have domain : feelite.number.Number.public_domain (.Wide ptr) = .ok ptr.val.public_domain := by
    unfold feelite.number.Number.public_domain
    change Std.bind (RestatementView.deref ptr) _ = _
    rw [read, Std.bind_ok]
  have routed : feelite.number.Number.absolute (.Wide ptr) emptyWideSlots =
      Std.bind (NumberStorage.select d ptr.val.public_domain) (fun s => NumberStorage.place s emptyWideSlots) := by
    unfold feelite.number.Number.absolute feelite.number.Number.with_sign
    change Std.bind (RestatementView.deref ptr) _ = _
    rw [read, Std.bind_ok, strip, Std.bind_ok, from_parts_fields parts, Std.bind_ok, domain, Std.bind_ok]
  have meaning : signedValue d = |signedValue source| := by
    exact (sign_parts_value parts).trans ((signed_modified stripped false).trans (by rw [same]; rfl))
  obtain ⟨n, fields, readNumber, placed⟩ := placeSignFromEmpty exponent (.Wide ptr) d payload content
  exact ⟨n, signHolds meaning fields classed, readNumber, routed.symm ▸ placed⟩

private theorem narrowNonzeroAbsoluteFromEmpty (c : NumberPadding.Contracts)
    (n : NarrowNumber) (nonempty : coefficientValue (stored (.Narrow n)).1 ≠ 0)
    (classed : SignClassified (.Narrow n)) (exponent : PublicClassificationSpec.I64ToI32Contract)
    (content : StoreContent .absolute (.Narrow n)) :
    ∃ m, Holds (stored m) |value (stored (.Narrow n))| ∧ (WideReads ∨ IsNarrow m) ∧
      Run (Stores .absolute (.Narrow n)) (feelite.number.Number.absolute (.Narrow n) emptyWideSlots)
        (fun result => result.1 = m) := by
  let negative := false
  let slots := emptyWideSlots
  let src := (stored (.Narrow n)).1
  let classification := narrowDomain n.flags
  have flag : n.flags.public_domain = .ok classification := by cases h : n.flags <;> simp [classification, h, NarrowFlags.public_domain, narrowDomain]
  obtain ⟨x, magnitude, hx⟩ := narrow_magnitude n
  change x.val = RestatementView.coefficientValue src at hx
  let norm := PublicClassificationSpecIndependent.stripTens x.val x.val
  let raw : Decimal :=
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 norm.1⟩, ⟨BitVec.ofNat 64 (norm.1 / 2^64)⟩, 0#u64, 0#u64]
      exponent := ⟨BitVec.ofInt 64 (src.exponent.val + (norm.2 : Int))⟩
      negative }
  let d := NumberStorageSpec.fromPartsFields raw
  have goalFields : SignFields (.Narrow n) negative d := by
    change d = _
    unfold d raw norm
    rw [hx]
  have nonzero : x.val ≠ 0 := hx ▸ nonempty
  have zero : x ≠ 0#u128 := fun h => nonzero (congrArg UScalar.val h)
  obtain ⟨given, payload, fields⟩ := ScalarSingle.payload_fields c (.Narrow n) negative
  have same : given = d := fields.trans goalFields.symm
  rw [same] at payload
  obtain ⟨q, k, strip, normal, qne, count⟩ := scalar_padding_fields c x nonzero
  obtain ⟨delta, widen, deltaValue⟩ := c.fromU32Holds k (by omega)
  let i := core.convert.num.FromI64I32.from n.exponent
  have ieq : i.val = src.exponent.val := by
    rw [core.convert.num.FromI64I32.from_val_eq]
    change n.exponent.val = (⟨BitVec.ofInt 64 n.exponent.val⟩ : I64).val
    symm
    exact I64.ofInt_val_eq (by scalar_tac)
  obtain ⟨e, add, sum⟩ := checked (I64.add_spec (x := i) (y := delta) (by
    have bounds := n.exponent.hBounds
    rw [core.convert.num.FromI64I32.from_val_eq, deltaValue]
    scalar_tac) (by
    have bounds := n.exponent.hBounds
    rw [core.convert.num.FromI64I32.from_val_eq, deltaValue]
    scalar_tac))
  obtain ⟨high, shift, highValue, _⟩ :=
    checked (U128.ShiftRight_IScalar_spec q 64#i32 (by decide) (by decide))
  change high.val = q.val >>> 64 at highValue
  rw [Nat.shiftRight_eq_div_pow] at highValue
  let lo : U64 := UScalar.cast .U64 q
  let hi : U64 := UScalar.cast .U64 high
  have qValue : q.val = norm.1 := congrArg Prod.fst normal
  have kValue : k.val = norm.2 := congrArg Prod.snd normal
  have eValue : e.val = src.exponent.val + (norm.2 : Int) := by rw [sum, ieq, deltaValue, kValue]
  have packed : raw = ⟨Array.make 4#usize [lo, hi, 0#u64, 0#u64], e, negative⟩ := by
    have lowEq : (⟨BitVec.ofNat 64 norm.1⟩ : U64) = lo := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      change norm.1 % 2^64 = q.val % 2^64
      rw [qValue]
    have highEq : (⟨BitVec.ofNat 64 (norm.1 / 2^64)⟩ : U64) = hi := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      change (norm.1 / 2^64) % 2^64 = high.val % 2^64
      rw [highValue, qValue]
    have eqExp : (⟨BitVec.ofInt 64 (src.exponent.val + (norm.2 : Int))⟩ : I64) = e := by
      rw [← eValue]
      apply IScalar.eq_of_val_eq
      exact I64.ofInt_val_eq e.hBounds
    simp only [raw, lowEq, highEq, eqExp]
  have rawValue : PublicClassificationSpecIndependent.coefficientValue raw.coefficient = norm.1 := by
    rw [packed]
    have bound : high.val < 2 ^ 64 := by
      rw [highValue, Nat.div_lt_iff_lt_mul (by decide)]
      exact q.hBounds
    change lo.val + 2 ^ 64 * hi.val = norm.1
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 high bound, UScalar.cast_val_eq]
    change q.val % 2 ^ 64 + 2 ^ 64 * high.val = norm.1
    rw [highValue, Nat.mod_add_div, qValue]
  have rawNonzero : RestatementView.coefficientValue raw ≠ 0 := by
    rwa [← coefficient_observation, rawValue, ← qValue]
  have dRaw : d = raw := ite_eq_right rawNonzero
  have fitI32 := exponent
  have result : signedValue d = if negative then -|signedValue src| else |signedValue src| := by
    rw [dRaw, signed_magnitude]
    have exactEq : exactValue raw.coefficient raw.exponent = exactValue src.coefficient src.exponent := by
      have expEq : raw.exponent.val = src.exponent.val + (norm.2 : Int) := by rw [packed]; exact eValue
      have srcMag : PublicClassificationSpecIndependent.coefficientValue src.coefficient = x.val := by rw [coefficient_observation, ← hx]
      have factor : x.val = norm.1 * 10 ^ norm.2 := PublicClassificationSpecIndependent.stripTens_eq x.val x.val
      simp only [exactValue, valueOf, rawValue, expEq, srcMag]
      conv_rhs => rw [factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
      ring
    have rawSign : raw.negative = negative := rfl
    simp only [signedValue, rawSign, exactEq]
    cases negative <;> simp
  have routed : feelite.number.Number.with_sign (.Narrow n) negative slots = Std.bind
      (NumberStorage.select d classification) (fun s => NumberStorage.place s slots) := by
    have fromParts :
        feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
          (Array.make 4#usize [lo, hi, 0#u64, 0#u64]) e negative = .ok d := by
      have run := from_parts_fields raw
      change _ = Result.ok d at run
      rw [packed] at run
      exact run
    rw [dRaw, packed]
    unfold feelite.number.Number.with_sign
    simp only [magnitude, Std.bind_ok, ite_eq_right zero, strip, Std.uncurry_apply_pair, Std.lift,
      widen, feelite.number.Number.public_domain]
    have add' : (core.convert.num.FromI64I32.from n.exponent + delta : Result I64) = .ok e := add
    rw [add', Std.bind_ok]
    by_cases fits : -(2^31 : Int) ≤ e.val ∧ e.val < 2^31
    · obtain ⟨out, run, _⟩ := (fitI32 e).1 fits
      simp only [run, Std.bind_ok, shift, flag, NumberStorage.select, NumberStorage.place,
        Array.index_usize, Array.getElem?_Usize_eq, Array.make_val,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      change _ = Std.bind (Std.bind (NarrowNumber.new (Array.make 2#usize [lo, hi])
        out negative classification) (fun n => .ok (.Narrow n : NumberStorage))) _
      rw [Std.bind_assoc]
      congr 1
      funext n
      rw [Std.bind_ok]
    · obtain ⟨err, run⟩ := (fitI32 e).2 fits
      simp only [run, Std.bind_ok, shift, flag]
      change Std.bind (feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
        (Array.make 4#usize [lo, hi, 0#u64, 0#u64]) e negative) _ = _
      rw [fromParts, Std.bind_ok, dRaw, packed]
  obtain ⟨m, fields, readNumber, placed⟩ := placeSignFromEmpty exponent (.Narrow n) d payload content
  have meaning : signedValue d = |signedValue src| := by simpa only [negative, Bool.false_eq_true, ↓reduceIte] using result
  refine ⟨m, signHolds meaning fields classed, readNumber, ?_⟩
  change Run (Stores .absolute (.Narrow n))
    (feelite.number.Number.with_sign (.Narrow n) negative slots) _
  rw [routed]
  exact placed

private theorem narrowZeroAbsoluteFromEmpty (n : NarrowNumber)
    (empty : coefficientValue (stored (.Narrow n)).1 = 0) (classed : SignClassified (.Narrow n)) :
    ∃ m, Holds (stored m) |value (stored (.Narrow n))| ∧ (WideReads ∨ IsNarrow m) ∧
      Run (Stores .absolute (.Narrow n)) (feelite.number.Number.absolute (.Narrow n) emptyWideSlots)
        (fun result => result.1 = m) := by
  obtain ⟨m, executed, valueM, valueN, classified⟩ := ScalarSingle.narrow_zero n emptyWideSlots false empty
  obtain ⟨c, read, magnitude⟩ := narrow_magnitude n
  have zero : c = 0#u128 := UScalar.eq_of_val_eq (magnitude.trans empty)
  let domain := narrowDomain n.flags
  let z : NarrowNumber := ⟨narrowFlags false domain, 0#i32, Array.repeat 2#usize 0#u64⟩
  have flag : n.flags.public_domain = .ok domain := by
    cases h : n.flags <;> simp [domain, h, narrowDomain, NarrowFlags.public_domain]
  have flagEq : NarrowFlags.new false domain = .ok z.flags := by
    cases h : n.flags <;> simp [z, domain, h, narrowDomain, NarrowFlags.new, narrowFlags]
  have narrow : feelite.number.Number.with_sign (.Narrow n) false emptyWideSlots =
      .ok (.Narrow z, emptyWideSlots) := by
    simp only [feelite.number.Number.with_sign, read, Std.bind_ok, zero, ite_true, flag,
      NarrowNumber.new, flagEq, z]
  have eq := congrArg Prod.fst (Result.ok_injective (executed.symm.trans narrow))
  change m = feelite.number.Repr.Narrow z at eq
  subst m
  refine ⟨.Narrow z, ⟨?_, classified classed⟩, Or.inr trivial, ?_⟩
  · change PublicClassificationSpec.valueOf (stored (.Narrow z)).1 = |PublicClassificationSpec.valueOf (stored (.Narrow n)).1|
    rw [← BoundaryFinalStatementTypes.storage_value_eq, ← BoundaryFinalStatementTypes.storage_value_eq,
      valueM, valueN, abs_zero]
  · rw [feelite.number.Number.absolute, narrow]
    exact ⟨fun _ h => Result.ok_injective h ▸ rfl, fun _ => ⟨_, rfl⟩⟩

private theorem absoluteFromEmpty : AbsoluteFromEmpty := by
  intro padding a reads classed storage content
  cases a with
  | Wide ptr =>
    exact wideAbsoluteFromEmpty padding ptr (reads.resolve_right (fun h => h)) classed
      (storage.exponent trivial) content
  | Narrow n =>
    by_cases zero : coefficientValue (stored (.Narrow n)).1 = 0
    · exact narrowZeroAbsoluteFromEmpty n zero classed
    · exact narrowNonzeroAbsoluteFromEmpty padding n zero classed (storage.exponent trivial) content

end

private theorem ResultFor.map {op : Str} {id : Label} {span : Span} {f : ScalarSingle.Function} {q : ℚ}
    {accept accept' : Value → Prop} {reject reject' : Diagnostic → Prop}
    (outcome : ResultFor op id span f q accept reject)
    (success : ∀ v, accept v → accept' v) (failure : ∀ d, reject d → reject' d) :
    ResultFor op id span f q accept' reject' := by
  cases f <;> simp only [ResultFor] at outcome ⊢
  case parity test =>
    exact ScalarSingle.Parity.map outcome (fun b h => success (.Boolean b) h) (fun ⟨d, info, h⟩ => ⟨d, info, failure d h⟩)
  case absolute =>
    refine ⟨?_, ?_⟩
    · intro fit
      obtain ⟨n, held, classified, h⟩ := outcome.1 fit
      exact ⟨n, held, classified, success (.Number n) h⟩
    · intro large
      obtain ⟨d, info, h⟩ := outcome.2 large
      exact ⟨d, info, failure d h⟩

private theorem completed (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (text : Text) (binding : NumericBinding.Library) (lib : Library) (pos : ScalarFrames.Positional)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarSingle.Function) (op : Str)
    (e l : Expr) (a : Number) (polls : Polls) (x y : Bool)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l))
    (word : CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op) (lhs : l.kind = .Number a)
    (kernel : Kernel f) (input : Input f a) (projection : f = .absolute → Projection)
    (c₁ : polls 0#u32 ctx = .ok x) (c₂ : x = false → polls 1#u32 ctx = .ok y)
    (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits)
    (admitted : oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps x y = none)
    (running : firstReply x y false = false) (reads : WideReads ∨ IsNarrow a)
    (storage : f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (content : StoreContent f a) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    ResultFor op i.source.source_id p.program.origin.span f (value (stored a))
      (fun v => Run (Stores f a) out (· = .Ok (.Value v)))
      (fun d => Run (Stores f a) out (· = .Ok (.NullWithError d))) := by
  let out := Program.evaluate_with_context.observed polls p none ctx
  let raw := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment)
    (builtin f) op (single (.Number a)) p.program.origin.span
  have delivery := ScalarEvaluation.deliverOne take borrowed cloned rangeClone asRef lib p i ctx
    (builtin f) e l a polls x y compiled shape lhs c₁ c₂ limits cost text
  dsimp only at delivery
  rw [admitted, running, word] at delivery
  obtain ⟨span, origin, ready⟩ := delivery
  rw [← span] at ready
  have deliver (v next) (h : raw = .ok (v, next)) :
      ∃ final, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
        .ok (v, { start i ctx limits with wide_slots := final }) :=
    ready v ⟨_, ScalarFrames.slots pos p.program.origin.span (builtin f) op (single (.Number a)), next, h⟩
  have reflect := ScalarEvaluation.scalarOneReturned take borrowed cloned rangeClone asRef lib pos p i ctx
    (builtin f) e l op a polls x y compiled shape word lhs c₁ c₂ limits cost admitted running
  have check := NumericBinding.single binding p.program.origin.span op (some a)
  change ScalarExtract.eval.builtin_binding.check_numeric_arguments p.program.origin.span op .One
    (single (.Number a)) = .ok (.Ok ()) at check
  have link := returned take polls p i ctx limits cost
  have resultRun {v} (h : out = .ok v) : Run (Stores f a) out (· = v) :=
    ⟨fun _ eq => Result.ok_injective (eq.symm.trans h), fun _ => ⟨v, h⟩⟩
  cases f with
  | parity test =>
    have computed := ScalarSingle.parity_result text kernel.1 kernel.2 emptyWideSlots test (scaleOf p.environment)
      op a p.program.origin.span check (reads.elim Or.inr Or.inl)
    rw [BoundaryFinalStatementTypes.storage_value_eq] at computed
    simp only [ResultFor]
    refine ScalarSingle.Parity.map computed ?_ ?_
    · intro b called
      obtain ⟨next, evaluated⟩ := deliver _ emptyWideSlots called
      have valid : OutcomeCall.eval.publication.validate (.Boolean b) p.program.origin.span op = .ok (.Ok ()) := by
        simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
          PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
      exact resultRun (link.1 _ (StackDelivery.accepted origin evaluated valid).1)
    · intro bad
      obtain ⟨next, evaluated⟩ := deliver _ emptyWideSlots bad
      let d := fault op none p.program.origin.span (toStr "INVALID_ARGUMENT")
        (toStr "parity is defined only for exact integers")
      have diagnosed : OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps =
          .ok (.Ok (.NullWithError d)) := by
        simpa only [OutcomeDelivery.withError, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
          List.length_nil, ↓reduceIte, d, fault] using (StackDelivery.failed evaluated).1
      exact ⟨mark i.source.source_id d, ⟨rfl, rfl, rfl, rfl⟩, resultRun (link.2.1 d diagnosed)⟩
  | absolute =>
    obtain ⟨number, held, readNumber, signed⟩ := absoluteFromEmpty kernel a reads input (storage rfl) content
    have dispatch := ScalarSingle.dispatch emptyWideSlots .absolute (scaleOf p.environment)
      op (some a) p.program.origin.span
    simp only [OperatorOperands.inject, check, Std.bind_ok, ScalarSingle.applyCall] at dispatch
    have forward : Run (Stores .absolute a) raw (fun (v, _) => v = .Ok (.Number number)) := by
      change Run (Stores .absolute a)
        (ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment) (builtin .absolute)
          op (single (.Number a)) p.program.origin.span) _
      rw [dispatch]
      let wrap (x : Number × feelite.number.WideSlots) := ((.Ok (.Number x.1) : Outcome Value), x.2)
      have eq : (do
          let (n, next) ← feelite.number.Number.absolute a emptyWideSlots
          .ok ((.Ok (.Number n) : Outcome Value), next)) =
          Std.bind (feelite.number.Number.absolute a emptyWideSlots) (fun x => .ok (wrap x)) := by
        apply congrArg (Std.bind _)
        funext x
        cases x
        rfl
      rw [eq]
      refine NumberStorageProof.run_map signed (f := wrap) ?_
      rintro ⟨n, next⟩ equal
      change n = number at equal
      rw [equal]
    have outcome := ScalarEvaluation.publishKnownNumber text (projection rfl) p i ctx limits take cost polls
      op origin number held readNumber
    have send {response} (finish : (∃ final, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
        .ok (.Ok (.Number number), { start i ctx limits with wide_slots := final })) → out = .ok response) :
        Run (Stores .absolute a) out (· = response) := by
      apply ScalarEvaluation.runThroughPublication forward reflect
      rintro ⟨v, next⟩ called eq
      cases eq
      exact ⟨response, finish (deliver _ _ called), rfl⟩
    constructor
    · intro small
      obtain ⟨classified, publish⟩ := outcome.1 small
      exact ⟨number, held, classified, send publish⟩
    · intro large
      obtain ⟨diagnostic, fields, publish⟩ := outcome.2 large
      exact ⟨diagnostic, fields, send publish⟩


def Checks.observedFromWords : Prop :=
  ProgramProof.SlotsTake →
  Text → NumericBinding.Library → Library → ScalarFrames.Positional →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarSingle.Function)
    (op : Str) (e l : Expr) (a : Number) (polls : Polls) (x y : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op → l.kind = .Number a → KernelCalls f → Input f a →
    (f = .absolute → Projection) →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps x y with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else (WideReads ∨ IsNarrow a) → (¬ (IsNarrow a) → WideCopyValue) →
        (f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
        StoreContent f a →
        Run (ConstantReturns p 0 ∧ Stores f a) out (fun result => FullAt op p i f a (.ok result))

def Checks.observed : Prop :=
  ProgramProof.SlotsTake →
  Text → NumericBinding.Library → Library → ScalarFrames.Positional →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarSingle.Function)
    (op : Str) (e l : Expr) (a : Number) (polls : Polls) (x y : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op → l.kind = .Number a → Kernel f → Input f a →
    (f = .absolute → Projection) →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps x y with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else (WideReads ∨ IsNarrow a) → (¬ (IsNarrow a) → WideCopyValue) →
        (f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
        StoreContent f a →
        Run (ConstantReturns p 0 ∧ Stores f a) out (fun result => FullAt op p i f a (.ok result))

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.observed := by
  intro take text binding lib pos p i ctx f op e l a polls x y
    compiled shape word lhs kernel input projection c₁ c₂ limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  have delivery := ScalarEvaluation.deliverOne take' borrowed cloned rangeClone asRef lib p i ctx (builtin f)
    e l a polls x y compiled shape lhs c₁ c₂ limits cost text
  cases admitted : oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps x y with
  | some d => simpa only [admitted] using delivery
  | none =>
    have cancelled (stopped : firstReply x y false = true) :
        Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
      simpa only [admitted, stopped] using delivery
    cases x
    case true => exact cancelled rfl
    case false =>
      cases y
      case true =>
        have run := cancelled rfl
        exact ⟨fun _ got => Result.ok_injective (got.symm.trans run), fun _ => ⟨_, run⟩⟩
      case false =>
        dsimp only
        intro reads _ storage content
        have result := completed take' borrowed cloned rangeClone asRef text binding lib pos
          p i ctx f op e l a polls false false compiled shape word lhs kernel
          input projection c₁ c₂ limits cost admitted rfl reads storage content
        refine ⟨fun r h => result.map (fun _ v => congrArg Result.ok (v.1 r h))
          (fun _ d => congrArg Result.ok (d.1 r h)), ?_⟩
        intro returns
        cases f with
        | parity test =>
          by_cases integral : ∃ k : ℤ, value (stored a) = k
          · obtain ⟨k, isInt⟩ := integral
            rcases Int.even_or_odd k with even | odd
            · exact (result.1 k isInt even).2 returns.2
            · exact (result.2.1 k isInt odd).2 returns.2
          · obtain ⟨_, _, failure⟩ := result.2.2 (fun k equal => integral ⟨k, equal⟩)
            exact failure.2 returns.2
        | absolute =>
          by_cases small : DecimalStorage.Fits 38 |value (stored a)|
          · obtain ⟨n, _, _, accepted⟩ := result.1 small
            exact accepted.2 returns.2
          · obtain ⟨_, _, failure⟩ := result.2 small
            exact failure.2 returns.2

theorem observedFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.observedFromWords := by
  intro take text binding lib pos p i ctx f op e l a polls x y compiled shape word lhs kernel
  exact observed borrowed cloned rangeClone asRef take text binding lib pos p i ctx f op e l a polls x y
    compiled shape word lhs (KernelCalls.contracts kernel)

def Checks.contextFromWords : Prop :=
  ProgramProof.SlotsTake →
  Text → NumericBinding.Library → Library → ScalarFrames.Positional →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarSingle.Function)
    (op : Str) (e l : Expr) (a : Number) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op → l.kind = .Number a → KernelCalls f → Input f a →
    (f = .absolute → Projection) →
    EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (WideReads ∨ IsNarrow a) → (¬ (IsNarrow a) → WideCopyValue) →
        (f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
        StoreContent f a →
        Run (ConstantReturns p 0 ∧ Stores f a) out (fun result => FullAt op p i f a (.ok result))

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  Text → NumericBinding.Library → Library → ScalarFrames.Positional →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarSingle.Function)
    (op : Str) (e l : Expr) (a : Number) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op → l.kind = .Number a → Kernel f → Input f a →
    (f = .absolute → Projection) →
    EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (WideReads ∨ IsNarrow a) → (¬ (IsNarrow a) → WideCopyValue) →
        (f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
        StoreContent f a →
        Run (ConstantReturns p 0 ∧ Stores f a) out (fun result => FullAt op p i f a (.ok result))

private theorem contextFromObservation (observed : Checks.observed) :
    Checks.context := by
  intro take text binding lib pos p i ctx f op e l a reply
    compiled shape word lhs kernel input projection poll limits cost
  have run := observed take text binding lib pos p i ctx f op e l a Polls.fixed reply reply
    compiled shape word lhs kernel input projection poll (fun _ => poll) limits cost
  cases reply <;> simpa only [fixed_program, Bool.false_eq_true, ↓reduceIte] using run

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.context := by
  exact contextFromObservation (observed borrowed cloned rangeClone asRef)

theorem contextFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.contextFromWords := by
  intro take text binding lib pos p i ctx f op e l a reply compiled shape word lhs kernel
  exact context borrowed cloned rangeClone asRef take text binding lib pos p i ctx f op e l a reply
    compiled shape word lhs (KernelCalls.contracts kernel)

def Checks.basicFromWords : Prop :=
  ProgramProof.SlotsTake →
  Text → NumericBinding.Library → Library → ScalarFrames.Positional →
  Unset → Viewed (none : Option CancellationSignal) → (∃ storage, DefaultStorage = .ok storage) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarSingle.Function)
    (op : Str) (e l : Expr) (a : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op → l.kind = .Number a → KernelCalls f → Input f a →
    (f = .absolute → Projection) →
    ∀ limits, limitsOf p.environment = .ok limits →
    match oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (WideReads ∨ IsNarrow a) →
        (f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
        StoreContent f a →
        BothReturning (ConstantReturns p 0 ∧ Stores f a) op p i f a

def Checks.basic : Prop :=
  ProgramProof.SlotsTake →
  Text → NumericBinding.Library → Library → ScalarFrames.Positional →
  Unset → Viewed (none : Option CancellationSignal) → (∃ storage, DefaultStorage = .ok storage) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarSingle.Function)
    (op : Str) (e l : Expr) (a : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin f))) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Scalar (builtin f))) = op → l.kind = .Number a → Kernel f → Input f a →
    (f = .absolute → Projection) →
    ∀ limits, limitsOf p.environment = .ok limits →
    match oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (WideReads ∨ IsNarrow a) →
        (f = .absolute → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
        StoreContent f a →
        BothReturning (ConstantReturns p 0 ∧ Stores f a) op p i f a

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.basic := by
  intro take text binding lib pos unset view heap p i f op e l a
    compiled shape word lhs kernel input projection limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  obtain ⟨ctx, created, _, poll⟩ := fresh unset view heap
  have eq : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  cases admitted : oneLimit e l (.Regular (.Scalar (builtin f))) limits.steps false false with
  | some d =>
    have run := context borrowed cloned rangeClone asRef take text binding lib pos p i ctx f op e l a false
      compiled shape word lhs kernel input projection poll limits cost
    have full : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      rw [eq]
      simpa only [admitted] using run
    exact ⟨full, (value_only p).2.2 _ full⟩
  | none =>
    intro reads storage content
    have result := completed take' borrowed cloned rangeClone asRef text binding lib pos
      p i ctx f op e l a Polls.fixed false false compiled shape word lhs kernel
      input projection poll (fun _ => poll) limits cost admitted rfl reads storage content
    dsimp only at result
    rw [fixed_program] at result
    rw [← eq] at result
    exact result.map (fun v => ScalarEvaluation.projectPublishedRun And.right ((value_only p).1 v))
      (fun d => ScalarEvaluation.projectPublishedRun And.right ((value_only p).2.1 d))

theorem basicFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.basicFromWords := by
  intro take text binding lib pos unset view heap p i f op e l a compiled shape word lhs kernel
  exact basic borrowed cloned rangeClone asRef take text binding lib pos unset view heap p i f op e l a
    compiled shape word lhs (KernelCalls.contracts kernel)

end
end Feelite.ProgramSingle

#print axioms Feelite.ProgramSingle.observed
#print axioms Feelite.ProgramSingle.context
#print axioms Feelite.ProgramSingle.basic
#print axioms Feelite.ProgramSingle.observedFromWords
#print axioms Feelite.ProgramSingle.contextFromWords
#print axioms Feelite.ProgramSingle.basicFromWords
