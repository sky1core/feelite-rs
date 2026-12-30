import DecimalTextRenderingDigits
import BlockWriterProbe
import DecimalTextRenderingHost

namespace Feelite.DecimalTextRenderingPremises

open Aeneas.Std
open PublicClassificationSpec (coefficientValue)
open PublicClassificationSpecIndependent (Decimal)
open PublicClassificationPremises (DigitCountFn TrailingZerosFn WideningFn CoefficientDigitsFn)
open DecimalTextRenderingPlacement DecimalTextRenderingDigits DecimalTextRenderingHost

abbrev RenderFn := Decimal → Result feelite.number.decimal_text.PlainDecimal

def Writes (r : RenderFn) (d : Decimal) (codes : List Nat) : Prop :=
  ∃ out, r d = .ok out ∧ HasCodes out codes

structure RenderPremise (writer : CoefficientDigitsFn) (r : RenderFn) : Prop where
  zero : ∀ d : Decimal, coefficientValue d.coefficient = 0 → Writes r d [48]
  nonzero : ∀ (d : Decimal) raw, coefficientValue d.coefficient ≠ 0 → Frame writer d.coefficient raw →
    DigitShape raw d.exponent.val → Writes r d (placed d.negative raw d.exponent.val)

structure ContractsFor (digits : DigitCountFn) (trailingZeros : TrailingZerosFn)
    (widening : WideningFn) (writer : CoefficientDigitsFn) (render : RenderFn)
    {E : Type} (utf : Utf8Fn E) (own : OwnedFn) : Prop where
  domain : PublicClassificationPremises.ContractsFor digits trailingZeros widening
  writerHolds : PublicClassificationWriter.WriterResult writer
  renderHolds : RenderPremise writer render
  utfHolds : Utf8Premise utf
  ownedHolds : OwnedPremise own

abbrev Contracts := ContractsFor
  feelite.feelite_decnum.decimal_limb.Uint256.digits
  feelite.feelite_decnum.decimal_factors.Uint256.trailing_decimal_zeros
  feelite.I128.Insts.CoreConvertFromU32.from
  PowerWriter.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal
  feelite.number.decimal_text.render_public
  feelite.core.str.converts.from_utf8
  feelite.Str.Insts.AllocBorrowToOwnedString.to_owned

def JointlySatisfiable : Prop :=
  ∀ E : Type, ∃ (digits : DigitCountFn) (trailingZeros : TrailingZerosFn) (widening : WideningFn)
    (writer : CoefficientDigitsFn) (render : RenderFn)
    (utf : Utf8Fn E) (own : OwnedFn), ContractsFor digits trailingZeros widening writer render utf own

private def pack (codes : List Nat) : Result feelite.number.decimal_text.PlainDecimal :=
  if h : codes.length ≤ 78 ∧ ∀ c ∈ codes, c < 128 then
    let bytes := codes.pmap (fun c hc => U8.ofNatCore c (by change c < 256; omega)) h.2
    let buffer := Aeneas.Std.Array.from (bytes ++ List.replicate (78 - codes.length) 0#u8)
      (n := 78#usize) (by
        simp only [bytes, List.length_append, List.length_pmap, List.length_replicate]
        change codes.length + (78 - codes.length) = 78
        omega)
    .ok ⟨buffer, Usize.ofNat codes.length (by scalar_tac)⟩
  else .fail .integerOverflow

private theorem pack_codes {codes : List Nat} (hl : codes.length ≤ 78)
    (ha : ∀ c ∈ codes, c < 128) :
    ∃ out, pack codes = .ok out ∧ HasCodes out codes := by
  rw [pack, dite_eq_left ⟨hl, ha⟩]
  refine ⟨_, rfl, hl, ?_⟩
  simp only [Array.from_val, Usize.ofNat]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simp only [List.map_pmap, U8.ofNatCore_val_eq, List.pmap_eq_map]
  exact List.map_id codes

private def renderModel : RenderFn := fun d =>
  let c := coefficientValue d.coefficient
  if c = 0 then pack [48] else pack (placed d.negative (digits c) d.exponent.val)

private theorem renderModel_holds {writer : CoefficientDigitsFn} (hw : PublicClassificationWriter.WriterResult writer) :
    RenderPremise writer renderModel := by
  constructor
  · intro d hc
    simp only [Writes, renderModel, hc, ite_true]
    exact pack_codes (by decide) (by simp)
  · intro d raw hc hframe hs
    obtain rfl := frame_unique hframe (writer_frame hw hc)
    simp only [Writes, renderModel, ite_eq_right hc]
    exact pack_codes ((placed_length hs _).trans (by decide)) (placed_ascii hs _)

theorem premisesJointlySatisfiable : JointlySatisfiable := by
  intro E
  obtain ⟨digits, trailingZeros, widening, domain⟩ := PublicClassificationPremises.premisesJointlySatisfiable
  obtain ⟨f, hf⟩ := PublicClassificationWriter.writerPremisesJointlySatisfiable
  exact ⟨digits, trailingZeros, widening, f, renderModel, (fun s => .ok (.Ok s)),
    (fun s => .ok (String.ofList ((Slice.val s).map (fun b => Char.ofNat b.val)))),
    ⟨domain, hf, renderModel_holds hf, fun _ _ => rfl, fun _ _ => rfl⟩⟩

end Feelite.DecimalTextRenderingPremises
