import ScalarRound
import BoundaryParityProof
import NumberConstructionProof
import IntegerBoundary
import Batteries.Tactic.OpenPrivate
import CoreWorld.DivisionWordProofs
import DivisionWordProofs

namespace Feelite.ScalarSingle

open Aeneas Aeneas.Std
open BoundarySpec
open RestatementView (stored Run WideReads IsNarrow ValidSlots StoreValue SelectsNarrow StoreReturnsAt
  coefficientValue narrowDomain narrowFlags)
open feelite.number (WideSlots NarrowNumber NarrowFlags)
open NumberConstructionFinalStatementTypes (SignFields SignedResult)
open NumberConstructionSpec (UnaryResult)
open private narrow_magnitude from_parts_fields coefficient_observation packed_words_value
  negative_run from NumberConstructionProof
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (ScalarBuiltin)
open feelite.feelite_decnum (DecimalScale)
open feelite.eval.builtin_scalar (ParityTest issue parity)
open ScalarExtract.eval.builtin_scalar (evaluate operation)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open ScalarArguments (single)
open OperatorOperands (inject)
open PowerDiagnostics (Text numeric)

noncomputable section

inductive Function where
  | parity (test : ParityTest)
  | absolute

def builtin : Function → ScalarBuiltin
  | .parity .Odd => .Odd
  | .parity .Even => .Even
  | .absolute => .Abs

def applyCall (slots : WideSlots) (f : Function) (span : Span) (op : Str) (a : Number) :
    SlotOutcome Value := do
  match f with
  | .parity test =>
    let r ← parity span test op a
    match r with
    | .Ok b => .ok (.Ok (.Boolean b), slots)
    | .Err why => .ok (.Err why, slots)
  | .absolute =>
    let (n, next) ← feelite.number.Number.absolute a slots
    .ok (.Ok (.Number n), next)

private theorem mapped (v : Outcome Bool) :
    core.result.Result.map ScalarExtract.P.Insts.CoreOpsFunctionFnOnceTupleBoolValue v
      ScalarExtract.value.Value.Boolean.constructor =
      (match v with | .Ok b => .ok (.Ok (.Boolean b)) | .Err f => .ok (.Err f)) := by
  cases v <;>
    simp only [core.result.Result.map,
      ScalarExtract.P.Insts.CoreOpsFunctionFnOnceTupleBoolValue.call_once,
      ScalarExtract.value.Value.Boolean.constructor, bind_tc_ok]

def Checks.rejected : Prop :=
  ∀ (slots : WideSlots) (f : Function) (s : DecimalScale) (op : Str) (xs : Slice Value) (span : Span) (failure : Failure),
    check_numeric_arguments span op .One xs = .ok (.Err failure) →
    evaluate slots s (builtin f) op xs span = .ok (.Err failure, slots)

theorem rejected : Checks.rejected := by
  intro slots f s op xs span failure h
  cases f
  case' parity t => cases t
  all_goals
    simp only [builtin, evaluate, operation, Std.bind_ok, Std.uncurry_apply_pair, h,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

def Checks.dispatch : Prop :=
  ∀ (slots : WideSlots) (f : Function) (s : DecimalScale) (op : Str) (x : Option Number) (span : Span),
    let xs := single (inject x)
    evaluate slots s (builtin f) op xs span = (do
      let checked ← check_numeric_arguments span op .One xs
      match checked with
      | .Err failure => .ok (.Err failure, slots)
      | .Ok _ =>
        match x with
        | some a => applyCall slots f span op a
        | none => failedWithSlots slots (issue span op (toStr "INVALID_ARGUMENT")
            (toStr "this numeric argument does not accept null")))

theorem dispatch : Checks.dispatch := by
  intro slots f s op x span
  dsimp only
  cases f
  case' parity t => cases t
  all_goals
    simp only [builtin, evaluate, operation, Std.bind_ok, Std.uncurry_apply_pair,
      ScalarArguments.size, ↓reduceIte, ScalarArguments.first]
    congr 1
    funext checked
    cases checked with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]
    | Ok accepted =>
      cases x <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, inject, mapped, applyCall]
      all_goals first | rfl | (
        congr 1
        funext raw
        cases raw <;> simp only [Std.bind_ok])

def Checks.null_argument : Prop :=
  Text → ∀ (slots : WideSlots) (f : Function) (s : DecimalScale) (op : Str) (span : Span),
    check_numeric_arguments span op .One (single .Null) = .ok (.Ok ()) →
    evaluate slots s (builtin f) op (single .Null) span =
      .ok (.Err (numeric span op (toStr "INVALID_ARGUMENT")
        (toStr "this numeric argument does not accept null")), slots)

theorem null_argument : Checks.null_argument := by
  intro text slots f s op span ok
  have call := dispatch slots f s op none span
  simp only [inject, ok, Std.bind_ok, failedWithSlots, ScalarPair.issue text] at call
  exact call

open feelite.Feelite

def oddResult : ParityTest → Bool
  | .Odd => true
  | .Even => false

def Parity (test : ParityTest) (q : ℚ) (accept : Bool → Prop) (reject : Prop) : Prop :=
  (∀ k : ℤ, q = k → Even k → accept (!(oddResult test))) ∧
  (∀ k : ℤ, q = k → Odd k → accept (oddResult test)) ∧
  ((∀ k : ℤ, q ≠ k) → reject)

theorem Parity.map {test : ParityTest} {q : ℚ} {a b : Bool → Prop} {r s : Prop}
    (h : Parity test q a r) (ok : ∀ x, a x → b x) (err : r → s) : Parity test q b s :=
  ⟨fun k eq even => ok _ (h.1 k eq even), fun k eq odd => ok _ (h.2.1 k eq odd),
    fun negative => err (h.2.2 negative)⟩

def fraction (span : Span) (op : Str) :=
  numeric span op (toStr "INVALID_ARGUMENT") (toStr "parity is defined only for exact integers")

def Checks.parity_result : Prop :=
  Text → feelite.Feelite.IntegerProjectionPremises.Contracts →
  feelite.Feelite.IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first →
  ∀ (slots : feelite.number.WideSlots) (test : ParityTest) (s : DecimalScale) (op : Str)
    (a : Number) (span : Span),
    check_numeric_arguments span op .One (single (.Number a)) = .ok (.Ok ()) →
    (IsNarrow a ∨ WideReads) →
    let run := evaluate slots s (builtin (.parity test)) op (single (.Number a)) span
    Parity test (RestatementView.value (stored a).1) (fun b => run = .ok (.Ok (.Boolean b), slots))
      (run = .ok (.Err (fraction span op), slots))

theorem parity_result : Checks.parity_result := by
  intro text lib first slots test s op a span check reads
  have boundary := BoundaryParityProof.holds lib first span test op a reads
  have called := dispatch slots (.parity test) s op (some a) span
  simp only [inject, check, Std.bind_ok, applyCall] at called
  dsimp only
  rw [called]
  have eq : RestatementView.value (stored a).1 = BoundarySpec.value (stored a) :=
    BoundaryFinalStatementTypes.storage_value_eq _
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · intro k integer even
    rw [boundary.1 k integer even, Std.bind_ok]
    cases test <;> rfl
  · intro k integer odd
    rw [boundary.2.1 k integer odd, Std.bind_ok]
    cases test <;> rfl
  · intro nonInteger
    let d := (stored a).1
    have numeric := BoundaryFinalStatementTypes.operand_of_search lib.rPositionHolds a
      (fun wide => reads.resolve_left wide)
    obtain ⟨ref, refRun⟩ := BoundaryFinalStatementTypes.operand_returns lib.rPositionHolds d
    have frac : feelite.Feelite.IntegerProjectionSpec.requiredIntegerParity d = .Fractional :=
      ((feelite.Feelite.IntegerProjectionSpecEquivalence.integerParity_allowed_iff d .Fractional).2 (by
        rintro ⟨k, equal⟩
        apply nonInteger k
        rw [BoundaryParityProof.value_eq] at equal
        exact equal)).symm
    have result := IntegerProjectionProofs.integerParity_holds lib first d
    rw [frac] at result
    have refRun' : feelite.Feelite.IntegerProjectionSpec.operand d = .ok ref := refRun
    have kernel : feelite.feelite_decnum.fixed_index.integer_parity ref = .ok .Fractional := by
      simpa only [refRun', Std.bind_ok] using result
    cases test <;>
      simp only [parity, numeric.trans refRun, kernel, Std.bind_ok, ScalarPair.issue text, fraction]

def Checks.parityFromWords : Prop :=
  Text → IntegerBoundary.Calls →
    feelite.Feelite.IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first →
    ∀ (slots : WideSlots) (test : ParityTest) (s : DecimalScale) (op : Str) (a : Number) (span : Span),
      check_numeric_arguments span op .One (single (.Number a)) = .ok (.Ok ()) →
      (IsNarrow a ∨ WideReads) →
      let run := evaluate slots s (builtin (.parity test)) op (single (.Number a)) span
      Parity test (RestatementView.value (stored a).1) (fun b => run = .ok (.Ok (.Boolean b), slots))
        (run = .ok (.Err (fraction span op), slots))

theorem parityFromWords : Checks.parityFromWords :=
  fun text kernel => parity_result text (IntegerBoundary.contracts kernel)

open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.number (WideNumber WideSlots)

def signPayload (a : Number) (negative : Bool) : Result FixedExactDecimal := do
  let numeric ← FixedExactDecimal.without_padding (stored a).1
  FixedExactDecimal.from_parts numeric.coefficient numeric.exponent negative

def SignClassified (a : Number) : Prop :=
  PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue (stored a).1.coefficient)
    (stored a).1.exponent.val (stored a).2

def SignStoreReturns (slots : WideSlots) (a : Number) (negative : Bool) : Prop :=
  ∀ f, signPayload a negative = .ok f →
    SelectsNarrow f ∨ StoreReturnsAt slots ⟨f, (stored a).2⟩

def SignStoreValue (a : Number) (negative : Bool) : Prop :=
  ∀ f, signPayload a negative = .ok f → ¬ SelectsNarrow f → StoreValue

private theorem padding_pair (c q k : Nat) (nonzero : c ≠ 0)
    (magnitude : c = q * 10 ^ k) (normal : q % 10 ≠ 0) :
    (q, k) = PublicClassificationSpecIndependent.stripTens c c := by
  have h : k = PublicClassificationPremises.decimalValuation c := by
    apply Nat.le_antisymm
    · exact (PublicClassificationPremises.pow_dvd_iff_le_valuation nonzero _).mp
        ⟨q, magnitude.trans (Nat.mul_comm _ _)⟩
    · by_contra! greater
      obtain ⟨m, hm⟩ := (PublicClassificationPremises.pow_dvd_iff_le_valuation nonzero _).mpr
        (show k + 1 ≤ PublicClassificationPremises.decimalValuation c by omega)
      have cancel : q = 10 * m := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10 ^ k)
        calc
          10 ^ k * q = c := (Nat.mul_comm _ _).trans magnitude.symm
          _ = 10 ^ (k + 1) * m := hm
          _ = 10 ^ k * (10 * m) := by rw [pow_succ, Nat.mul_assoc]
      exact normal (Nat.mod_eq_zero_of_dvd ⟨m, cancel⟩)
  have e := PublicClassificationSpecIndependent.stripTens_eq c c
  apply Prod.ext
  · apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10 ^ k)
    rw [← magnitude, h]
    exact e
  · exact h

theorem payload_fields (padding : NumberPadding.Contracts) (a : Number) (negative : Bool) :
    ∃ d, signPayload a negative = .ok d ∧ SignFields a negative d := by
  cases a with
  | Wide ptr =>
    obtain ⟨stripped, run, _⟩ := NumberPadding.withoutPadding padding (stored (.Wide ptr)).1
    let raw := { stripped with negative := negative }
    refine ⟨NumberStorageSpec.fromPartsFields raw, ?_, stripped, run, rfl⟩
    rw [signPayload, run, Std.bind_ok]
    exact from_parts_fields raw
  | Narrow n =>
    let src := (stored (.Narrow n)).1
    obtain ⟨c, _, source⟩ := narrow_magnitude n
    obtain ⟨gap, gapRun, distance⟩ := padding.absDiffHolds src.exponent
    obtain ⟨words, removed, strip, within, small, magnitude, zero, stop⟩ :=
      padding.padding src.coefficient gap
    let normalized := PublicClassificationSpecIndependent.stripTens c.val c.val
    have narrowExp : src.exponent.val = n.exponent.val := by
      change (⟨BitVec.ofInt 64 n.exponent.val⟩ : I64).val = n.exponent.val
      exact I64.ofInt_val_eq (by scalar_tac)
    have gapLarge : 77 < gap.val := by
      rw [distance, narrowExp, show core.num.I64.MAX.val = 9223372036854775807 from by decide]
      have range := n.exponent.hBounds
      change -2147483648 ≤ n.exponent.val ∧ n.exponent.val < 2147483648 at range
      omega
    rw [coefficient_observation, ← source] at magnitude
    have equal : (PublicClassificationSpecIndependent.coefficientValue words, removed.val) = normalized := by
      by_cases empty : c.val = 0
      · have count := zero ((coefficient_observation src).trans (source.symm.trans empty))
        simp only [empty, count, Nat.pow_zero, Nat.mul_one] at magnitude
        simp [normalized, empty, ← magnitude, count, PublicClassificationSpecIndependent.stripTens]
      · have nonzero : PublicClassificationSpecIndependent.coefficientValue src.coefficient ≠ 0 := by
          rwa [coefficient_observation, ← source]
        exact padding_pair _ _ _ empty magnitude (stop nonzero (small.trans_lt gapLarge))
    obtain ⟨delta, converted, deltaValue⟩ := padding.fromU32Holds removed (by omega)
    have bounds := n.exponent.hBounds
    change -2147483648 ≤ n.exponent.val ∧ n.exponent.val < 2147483648 at bounds
    have deltaBounds : 0 ≤ delta.val ∧ delta.val ≤ 77 := by
      rw [deltaValue]
      exact ⟨by positivity, by exact_mod_cast small⟩
    have lower : I64.min ≤ src.exponent.val + delta.val := by
      rw [I64.min_eq, narrowExp]
      omega
    have upper : src.exponent.val + delta.val ≤ I64.max := by
      rw [I64.max_eq, narrowExp]
      omega
    obtain ⟨e, added, exponent⟩ := _root_.Feelite.DivisionProof.checked
      (I64.add_spec (x := src.exponent) (y := delta) lower upper)
    let encoded := Array.make 4#usize
      [⟨BitVec.ofNat 64 normalized.1⟩, ⟨BitVec.ofNat 64 (normalized.1 / 2^64)⟩, 0#u64, 0#u64]
    have coeffBound : normalized.1 < 2 ^ 128 := by
      have mul := PublicClassificationSpecIndependent.stripTens_eq c.val c.val
      change c.val = normalized.1 * 10 ^ normalized.2 at mul
      have le : normalized.1 ≤ normalized.1 * 10 ^ normalized.2 :=
        Nat.le_mul_of_pos_right _ (by positivity)
      exact (le.trans_eq mul.symm).trans_lt c.hBounds
    have coefficient : words = encoded := by
      apply Aeneas.Std.Array.ext
      apply feelite.Feelite.DivisionProof.wordsValue_injective (words.property.trans encoded.property.symm)
      have magnitude_eq : ∀ xs : List U64,
          feelite.Feelite.DivisionCorePremises.wordsValue xs = PublicClassificationSpecIndependent.limbsValue xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp only [feelite.Feelite.DivisionProof.words_cons, PublicClassificationSpecIndependent.limbsValue,
            feelite.Feelite.DivisionCorePremises.radix, ih]
      rw [magnitude_eq, magnitude_eq]
      change PublicClassificationSpecIndependent.coefficientValue words = PublicClassificationSpecIndependent.coefficientValue encoded
      rw [show PublicClassificationSpecIndependent.coefficientValue words = normalized.1 from congrArg Prod.fst equal]
      unfold encoded
      rw [packed_words_value]
      change normalized.1 = normalized.1 % 2^64 + 2^64 * ((normalized.1 / 2^64) % 2^64)
      have high : normalized.1 / 2^64 < 2^64 :=
        (Nat.div_lt_iff_lt_mul (show 0 < (2 : Nat)^64 by decide)).mpr coeffBound
      rw [Nat.mod_eq_of_lt high, Nat.mod_add_div]
    have exp : e = (⟨BitVec.ofInt 64 (src.exponent.val + (normalized.2 : Int))⟩ : I64) := by
      apply IScalar.eq_of_val_eq
      rw [exponent, deltaValue, show removed.val = normalized.2 from congrArg Prod.snd equal]
      apply (I64.ofInt_val_eq ?_).symm
      rw [← show removed.val = normalized.2 from congrArg Prod.snd equal, ← deltaValue]
      rw [I64.min_eq] at lower
      rw [I64.max_eq] at upper
      norm_num [IScalarTy.I64_numBits_eq]
      omega
    let raw : FixedExactDecimal := ⟨words, e, negative⟩
    refine ⟨NumberStorageSpec.fromPartsFields raw, ?_, ?_⟩
    · have inner : src.without_padding = .ok ⟨words, e, src.negative⟩ := by
        unfold FixedExactDecimal.without_padding
        simp only [gapRun, strip, converted, added, Std.bind_ok, Std.uncurry_apply_pair]
      unfold signPayload
      change Std.bind src.without_padding _ = _
      rw [inner, Std.bind_ok]
      exact from_parts_fields raw
    · change NumberStorageSpec.fromPartsFields raw = _
      simp only [raw, coefficient, exp, src, normalized, source, encoded]

theorem sign_observation {a b : Number} {f : ℚ → ℚ}
    (converted : UnaryResult f (stored a) b)
    (commutes : f (PublicClassificationSpecIndependent.signedValue (stored a).1) =
      PublicClassificationSpecIndependent.signedValue (stored b).1) :
    SignClassified a → SignClassified b := by
  intro known
  unfold SignClassified at known ⊢
  rw [allowedResult_iff_signedValue] at known ⊢
  rw [← commutes]
  exact converted.2 known

theorem narrow_zero (n : NarrowNumber) (slots : WideSlots) (negative : Bool)
    (empty : coefficientValue (stored (.Narrow n)).1 = 0) :
    ∃ b : Number, feelite.number.Number.with_sign (.Narrow n) negative slots = .ok (b, slots) ∧
      RestatementView.value (stored b).1 = 0 ∧
      RestatementView.value (stored (.Narrow n)).1 = 0 ∧
      (SignClassified (.Narrow n) → SignClassified b) := by
  obtain ⟨c, run, magnitude⟩ := narrow_magnitude n
  have zero : c = 0#u128 := UScalar.eq_of_val_eq (magnitude.trans empty)
  let domain := narrowDomain n.flags
  let z : NarrowNumber := ⟨narrowFlags false domain, 0#i32, Array.repeat 2#usize 0#u64⟩
  have flag : n.flags.public_domain = .ok domain := by
    cases h : n.flags <;> simp [domain, h, narrowDomain, NarrowFlags.public_domain]
  have flagEq : NarrowFlags.new false domain = .ok z.flags := by
    cases h : n.flags <;> simp [z, domain, h, narrowDomain, NarrowFlags.new, narrowFlags]
  have returned : feelite.number.Number.with_sign (.Narrow n) negative slots = .ok (.Narrow z, slots) := by
    simp only [feelite.number.Number.with_sign, run, Std.bind_ok, zero, ite_true, flag,
      NarrowNumber.new, flagEq, z]
  have preserved : (stored (.Narrow z)).2 = (stored (.Narrow n)).2 := by
    cases h : n.flags <;> simp [stored, RestatementView.narrowFields, z, domain, h, narrowFlags, narrowDomain]
  have newZero : coefficientValue (stored (.Narrow z)).1 = 0 := rfl
  have valueOfZero (d : FixedExactDecimal) (h : coefficientValue d = 0) :
      RestatementView.value d = 0 := by
    unfold RestatementView.value RestatementView.coefficientValue at *
    rw [h]
    simp
  refine ⟨.Narrow z, returned, valueOfZero _ newZero, valueOfZero _ empty, ?_⟩
  have signedZero (d : FixedExactDecimal) (h : coefficientValue d = 0) :
      PublicClassificationSpecIndependent.signedValue d = 0 := by
    have mag := (coefficient_observation d).trans h
    simp [PublicClassificationSpecIndependent.signedValue, PublicClassificationSpecIndependent.exactValue,
      PublicClassificationSpecIndependent.valueOf, mag]
  unfold SignClassified
  rw [allowedResult_iff_signedValue, allowedResult_iff_signedValue, preserved,
    signedZero _ newZero, signedZero _ empty]
  exact id


def Checks.absolute : Prop :=
  NumberPadding.Contracts →
  ∀ (slots : WideSlots) (s : DecimalScale) (op : Str) (a : Number) (span : Span),
    (IsNarrow a ∨ WideReads) →
    check_numeric_arguments span op .One (single (.Number a)) = .ok (.Ok ()) →
    let run := evaluate slots s (builtin .absolute) op (single (.Number a)) span
    ((IsNarrow a ∧ coefficientValue (stored a).1 = 0) →
      ∃ b, run = .ok (.Ok (.Number b), slots) ∧
        RestatementView.value (stored b).1 = |RestatementView.value (stored a).1| ∧
        (SignClassified a → SignClassified b)) ∧
    (ValidSlots slots → PublicClassificationPremises.StorageContracts True True → SignStoreValue a false →
      Run (SignStoreReturns slots a false) run (fun (out, next) =>
        ValidSlots next ∧ ∃ b, out = .Ok (.Number b) ∧
          RestatementView.value (stored b).1 = |RestatementView.value (stored a).1| ∧
          (SignClassified a → SignClassified b)))

theorem absolute : Checks.absolute := by
  intro padding slots s op a span reads accepted
  have called := dispatch slots .absolute s op (some a) span
  simp only [inject, accepted, Std.bind_ok, applyCall] at called
  dsimp only
  rw [called]
  constructor
  · rintro ⟨narrow, zero⟩
    cases a with
    | Wide ptr => cases narrow
    | Narrow n =>
      obtain ⟨b, returned, result, source, classified⟩ := narrow_zero n slots false zero
      exact ⟨b, by simp only [feelite.number.Number.absolute, returned, Std.bind_ok,
        Std.uncurry_apply_pair], by rw [result, source, abs_zero], classified⟩
  · intro valid library content
    obtain ⟨d, payload, fields⟩ := payload_fields padding a false
    have signed := (NumberConstructionProof.signs_holds padding slots a valid).2.2.2
      (fun _ => library.exponent trivial) (fun wide => reads.resolve_left wide) d fields (content d payload)
    constructor
    · rintro pair returned
      cases computed : feelite.number.Number.absolute a slots using Result.cases with
      | ret result =>
        obtain ⟨b, next⟩ := result
        obtain ⟨validNext, _, observed⟩ := signed.1 (b, next) computed
        simp only [computed, Std.bind_ok, Std.uncurry_apply_pair] at returned
        rw [← Result.ok_injective returned]
        refine ⟨validNext, b, rfl, ?_, sign_observation observed observed.1.symm⟩
        rw [BoundaryFinalStatementTypes.storage_value_eq, BoundaryFinalStatementTypes.storage_value_eq,
          ← BoundaryRoundProof.stored_eq, ← BoundaryRoundProof.stored_eq]
        exact observed.1
      | vis _ _ => simp [computed] at returned
      | div => simp [computed] at returned
    · intro returns
      obtain ⟨⟨b, next⟩, run⟩ := signed.2 (returns d payload)
      exact ⟨(.Ok (.Number b), next), by simp only [run, Std.bind_ok, Std.uncurry_apply_pair]⟩

def Checks.absoluteFromWords : Prop :=
  CoreDivision.PaddingCalls →
    ∀ (slots : WideSlots) (s : DecimalScale) (op : Str) (a : Number) (span : Span),
      (IsNarrow a ∨ WideReads) →
      check_numeric_arguments span op .One (single (.Number a)) = .ok (.Ok ()) →
      let run := evaluate slots s (builtin .absolute) op (single (.Number a)) span
      ((IsNarrow a ∧ coefficientValue (stored a).1 = 0) →
        ∃ b, run = .ok (.Ok (.Number b), slots) ∧
          RestatementView.value (stored b).1 = |RestatementView.value (stored a).1| ∧
          (SignClassified a → SignClassified b)) ∧
      (ValidSlots slots → PublicClassificationPremises.StorageContracts True True → SignStoreValue a false →
        Run (SignStoreReturns slots a false) run (fun (out, next) =>
          ValidSlots next ∧ ∃ b, out = .Ok (.Number b) ∧
            RestatementView.value (stored b).1 = |RestatementView.value (stored a).1| ∧
            (SignClassified a → SignClassified b)))

theorem absoluteFromWords : Checks.absoluteFromWords :=
  fun calls => absolute calls.contracts


end
end Feelite.ScalarSingle

#print axioms Feelite.ScalarSingle.rejected
#print axioms Feelite.ScalarSingle.dispatch
#print axioms Feelite.ScalarSingle.null_argument
#print axioms Feelite.ScalarSingle.parity_result
#print axioms Feelite.ScalarSingle.parityFromWords
#print axioms Feelite.ScalarSingle.absolute
#print axioms Feelite.ScalarSingle.absoluteFromWords
