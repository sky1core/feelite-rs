import CapturedWriter
import LoopEmbedding
import CoreWriter
import PowerDigitWrite
import CoefficientWriterAgreement
import PowerDigitsByteSearch
import PowerPreparation

namespace Feelite.WriterCapture
open Aeneas Aeneas.Std Result ControlFlow
open PowerWriter.feelite_decnum
open decimal_limb.Uint256
open fixed_decimal_coefficient.coefficient_into_decimal.closure.Insts.CoreOpsFunctionFnMutTupleU64Tuple
open Captured (Next)
open Captured.fixed_decimal_coefficient.coefficient_into_decimal.closure.Insts.CoreOpsFunctionFnMutTupleU64Tuple
  renaming call_mut → capturedCall, call_mut_loop → capturedLoop
open Captured.fixed_decimal_coefficient.coefficient_into_decimal.closure.Insts.CoreOpsFunctionFnMutTupleU64Tuple.call_mut_loop renaming body → capturedStep

abbrev Contract (next : Next) : Prop := ∀ it, next it = do
  let (x, tail, update) ← core.slice.iter.IteratorIterMut.next (ReverseWrite.flip it)
  ok (x, ReverseWrite.flip tail,
    fun final v => ReverseWrite.flip (update (ReverseWrite.flip final) v))

private abbrev Buffer := Array U8 78#usize
private abbrev Block := Usize × Buffer
private abbrev State := Block × Uint256 × Usize
private abbrev Extended := (Usize → Usize) × (Buffer → Buffer) × Usize × Buffer × Uint256 × Usize

private noncomputable def save : State → Result (ControlFlow State (Block × Uint256)) :=
  fun (c,w,u) => decimal_limb.Uint256.split_decimal_blocks_loop.body block_callback c w u

private noncomputable def actual : Extended → Result (ControlFlow Extended (Uint256 × Block)) :=
  fun (back,restore,i,a,w,u) => Captured.decimal_limb.Uint256.split_decimal_blocks_loop.body
    ReverseWrite.next back restore i a w u

private def keep : State → Extended := fun ((i,a),w,u) => (id,id,i,a,w,u)

private theorem visit_step :
    capturedStep ReverseWrite.next = call_mut_loop.body := by
  funext it back word
  unfold capturedStep call_mut_loop.body
  apply congrArg
  funext ⟨o, tail, update⟩
  cases o <;> simp only [Std.uncurry_apply_pair]

private theorem callback :
    capturedCall ReverseWrite.next = call_mut := by
  have step : capturedLoop ReverseWrite.next = call_mut_loop := by
    funext it back word
    unfold capturedLoop call_mut_loop
    rw [visit_step]
  funext state arg
  unfold capturedCall call_mut
  rw [step]
  rfl

private theorem same_step (s : State) :
    actual (keep s) = Std.bind (save s) (mapStep keep Prod.swap) := by
  rcases s with ⟨⟨i,a⟩,w,u⟩
  dsimp only [keep, actual, save]
  simp only [Captured.decimal_limb.Uint256.split_decimal_blocks_loop.body,
    decimal_limb.Uint256.split_decimal_blocks_loop.body, callback, block_callback, write_block,
    bindBranch, Std.bind_assoc, Std.bind_ok, mapStep, id_eq]
  split
  case' isFalse =>
    apply congrArg
    funext word
    split
    case isFalse => rfl
  all_goals
    apply congrArg
    funext ⟨s, back⟩
    simp only [Std.bind_assoc, Std.uncurry_apply_pair]
    apply congrArg
    funext ⟨r, q⟩
    dsimp only [fixed_decimal_coefficient.coefficient_into_decimal.closure]
    simp only [call_mut, fixed_decimal_coefficient.coefficient_into_decimal.closure,
      Std.bind_assoc, Std.uncurry_apply_pair]
    apply congrArg
    funext j
    apply congrArg
    funext ⟨bytes, b⟩
    simp only [Std.bind_assoc, Std.uncurry_apply_pair]
    apply congrArg
    funext ⟨it, restore⟩
    simp only [Std.bind_assoc, Std.uncurry_apply_pair, Std.bind_ok, mapStep]
    rfl

theorem restore (i : Usize) (a : Buffer) (w : Uint256) (u : Usize) :
    Captured.decimal_limb.Uint256.split_decimal_blocks_loop ReverseWrite.next (fun x => x) (fun x => x) i a w u =
    Std.bind (split_decimal_blocks_loop block_callback (i,a) w u) (fun p => ok p.swap) := by
  unfold Captured.decimal_limb.Uint256.split_decimal_blocks_loop split_decimal_blocks_loop
  exact loopMap save actual keep (Equiv.prodComm _ _)
    same_step ((i,a),w,u)

theorem split (w : Uint256) (i : Usize) (a : Buffer) :
    Captured.decimal_limb.Uint256.split_decimal_blocks ReverseWrite.next w (i,a) = (do
      let (top,i',a') ← split_decimal_blocks block_callback w (i,a)
      ok (top,(i',a),(i,a'))) := by
  unfold Captured.decimal_limb.Uint256.split_decimal_blocks split_decimal_blocks
  dsimp only [fixed_decimal_coefficient.coefficient_into_decimal.closure]
  simp only [restore, fixed_decimal_coefficient.coefficient_into_decimal.closure,
    Std.bind_assoc, Std.uncurry_apply_pair]
  refine congrArg (Std.bind (lift (Array.to_slice w))) ?_
  funext s
  refine congrArg (Std.bind (payload.integer_words s)) ?_
  funext u
  apply congrArg
  funext ⟨⟨_,_⟩,_⟩
  simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
  rfl

theorem agrees {next : Next} (h : Contract next) :
    Captured.fixed_decimal_coefficient.coefficient_into_decimal next =
      fixed_decimal_coefficient.coefficient_into_decimal := by
  rw [show next = ReverseWrite.next from funext h]
  funext w a
  unfold Captured.fixed_decimal_coefficient.coefficient_into_decimal
    fixed_decimal_coefficient.coefficient_into_decimal
  dsimp only [fixed_decimal_coefficient.coefficient_into_decimal.closure]
  simp only [split, fixed_decimal_coefficient.coefficient_into_decimal.closure, Std.bind_assoc]
  apply congrArg
  funext s
  apply congrArg
  funext ⟨_,_,_⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

open Captured.fixed_decimal_coefficient (coefficient_into_decimal)
open PublicClassificationSpec
open RoundedPowerExtracted (limbs)
open PowerStage.feelite_decnum.rounded_power (Bound)

variable {next : Next} (rev : Contract next) (search : CoreWriter.Search)
include rev search

open PublicClassificationPremises (asciiDigits)

theorem bytes (w : Uint256) (b : Buffer) :
    ∃ i out, coefficient_into_decimal next w b = .ok (i, out) ∧
      PowerWriter.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal w b = .ok (i, out) ∧
      PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal w b = .ok (i, out) ∧
      i.val = 78 - (asciiDigits (coefficientValue w)).length ∧
      out.val = b.val.take i.val ++ asciiDigits (coefficientValue w) := by
  obtain ⟨i, out, run, first, buffer⟩ := PublicClassificationWriter.writer_digits (CoreWriter.writer search) w b
  rw [agrees rev]
  exact ⟨i, out, run, run, run, first, buffer⟩

private theorem digits :
    PublicClassificationPremises.CoefficientDigitsPremise
      PowerWriter.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal := by
  intro w b
  obtain ⟨i, out, _, run, _, exactStart, full⟩ := bytes rev search w b
  exact ⟨i, out, run, exactStart, full⟩

open DecimalStorage (Fits)
open DecimalStoredNumber (rational)

open RestatementView (StoredValue encode)
open feelite.number (NumberStorage)

noncomputable def shape (v : StoredValue) : NumberStorage :=
  match encode v with
  | .Narrow n => .Narrow n
  | .Wide p => .Wide p.val

omit rev search in
theorem storage :
  ∀ (n : FixedExactDecimal),
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls (Fits 76 (rational n)) →
    ∃ r, allowedResult (coefficientValue n.coefficient) n.exponent.val r ∧
      feelite.number.decimal_text.classify_number n.coefficient n.exponent = .ok r ∧
      (Fits 76 (rational n) →
        feelite.number.decimal_text.stored_number n = .ok (some (shape (n, r)))) ∧
      (¬ Fits 76 (rational n) → feelite.number.decimal_text.stored_number n = .ok none) := by
  intro n contracts
  obtain ⟨r, allowed, classification, stored, rejected⟩ := DecimalStoredNumber.storage_selected n
    ⟨PowerPreparation.classification_contracts contracts.classification,
      contracts.exponent, contracts.branch, contracts.fromResidual⟩
  refine ⟨r, allowed, classification, ?_, rejected⟩
  intro fits
  obtain ⟨storage, call, _, select⟩ := stored fits
  obtain ⟨selected, exactSelect, encoded, _, _⟩ :=
    NumberStorageProof.selected (contracts.exponent fits) n r
  have same := Result.ok_injective (select.symm.trans exactSelect)
  subst selected
  have fields : storage = shape (n, r) := by
    unfold shape
    rw [← encoded]
    cases storage <;> rfl
  exact fields ▸ call

omit rev in
theorem power (digitsRPosition : SliceSearch.LastIndex PowerDigitsByteSearch.find)
    (digitsMapOr : PowerDigitsByteSearch.MapOr)
    (length : RoundedPowerStageBoundProof.RangeLenFor RoundedPowerStageBoundProof.extractedLen)
    (storage : Slice U8) (words : Uint256) (exp : I64)
    (pos : 0 < limbs words.val) (cap : 78 ≤ storage.val.length) :
    ∃ out back e, Bound.from_nonzero_words storage words exp = .ok (out, back) ∧
      RoundedPowerExtracted.Denotes out e ∧ out.digits.val.length = storage.val.length ∧
      out.len.val ≤ 78 ∧ e.value = RoundedPowerArithmetic.endpointValue (limbs words.val) exp.val ∧
      e.coefficient ≤ limbs words.val ∧ exp.val ≤ e.exponent ∧ e.exponent ≤ exp.val + 78 ∧
      ¬ 10 ∣ e.coefficient :=
  PowerDigitWrite.fromWords (PowerDigitsByteSearch.standard digitsRPosition digitsMapOr) length
    ((CoefficientWriterAgreement.writer_iff _).mpr
    (digits (next := ReverseWrite.next) (fun _ => rfl) search)) storage words exp pos cap

end Feelite.WriterCapture

#print axioms Feelite.WriterCapture.restore
#print axioms Feelite.WriterCapture.split
#print axioms Feelite.WriterCapture.agrees
#print axioms Feelite.WriterCapture.bytes
#print axioms Feelite.WriterCapture.storage
#print axioms Feelite.WriterCapture.power
