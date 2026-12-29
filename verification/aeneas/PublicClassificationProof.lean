import PublicClassificationDigits
import PublicClassificationSpecEquivalence
import NumberStorageProof
import Batteries.Tactic.OpenPrivate

open Aeneas.Std
open Feelite.PublicClassificationSpec Feelite.PublicClassificationProof
open feelite.feelite_decnum (Uint256)

private noncomputable abbrev coefficientInstance :=
  Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient

private theorem four_words {words : List U64} (hlen : words.length = 4) :
    ∃ a b c d, words = [a, b, c, d] := by
  match words with
  | a :: b :: c :: d :: rest =>
    have : rest.length = 0 := by simp only [List.length_cons] at hlen; omega
    rw [List.length_eq_zero_iff.mp this]
    exact ⟨a, b, c, d, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] => simp at hlen

theorem Feelite.PublicClassificationProof.is_zero_eq_decide (coefficient : Uint256) :
    Uint256.is_zero coefficient = .ok (decide (coefficientValue coefficient = 0)) := by
  obtain ⟨a, b, c, d, hw⟩ := four_words coefficient.property
  have hindex (i : Usize) (hi : i.val < 4) :
      Array.index_usize coefficient i = .ok ([a, b, c, d][i.val]'(by simpa using hi)) := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, hw, List.getElem?_eq_getElem]
  have heq :
      a ||| b ||| c ||| d = 0#u64 ↔ coefficientValue coefficient = 0 := by
    have hv : (a ||| b ||| c ||| d).val = 0 ↔ coefficientValue coefficient = 0 := by
      rw [coefficientValue, hw]
      simp only [UScalar.val_or, Nat.or_eq_zero_iff, List.foldr_cons, List.foldr_nil]
      simp [Nat.add_eq_zero_iff, and_assoc]
    exact ⟨fun h => hv.mp (congrArg UScalar.val h),
      fun h => UScalar.eq_of_val_eq (hv.mpr h)⟩
  unfold Uint256.is_zero
  simp only [hindex 0#usize (by decide), hindex 1#usize (by decide),
    hindex 2#usize (by decide), hindex 3#usize (by decide), lift, bind_ok]
  change Result.ok (decide (a ||| b ||| c ||| d = 0#u64)) = _
  simp only [heq]

namespace Feelite.PublicClassificationProof

open Aeneas Aeneas.Std Aeneas.Data.Coinductive
open Feelite.PublicClassificationPremises
open feelite.number.decimal_text (classify_digits classify_number)
open feelite.feelite_decnum.decimal_limb.Uint256 (digits)
open feelite.feelite_decnum.decimal_factors.Uint256 (trailing_decimal_zeros)
open feelite.number.render_segments (PUBLIC_DECIMAL_PLACES)
open private decimalDigits_mul_pow from PublicClassificationSpecEquivalence

def orderedClassification (limit : Nat) (d : DecimalDigits) : Classification :=
  letI : Decidable (outside limit d) := by unfold outside; infer_instance
  if outside limit d then .Err .Overflow
  else if limit < d.fractionalDigits then .Err .FractionalPrecision
  else if limit < d.significantDigits then .Err .Precision
  else .Ok ()

theorem orderedClassification_checked (limit : Nat) (d : DecimalDigits) :
    checked limit d (orderedClassification limit d) := by
  unfold orderedClassification
  split_ifs with outsideRange fractional significant
  · exact fun h => h.1 outsideRange
  · exact fractional
  · exact significant
  · exact ⟨outsideRange, fractional, significant⟩

private theorem nonzeroDigits {c : Nat} (nonzero : c ≠ 0) (e : Int) :
    let d := Nat.log 10 c + 1
    let z := decimalValuation c
    decimalDigits c e =
      ⟨false, (d : Int) + e - 1, d - z, max 1 ((d : Int) + e).toNat,
        (- (e + (z : Int))).toNat⟩ := by
  let m := (PublicClassificationSpecIndependent.stripTens c c).1
  let z := decimalValuation c
  have factor : c = m * 10 ^ z := PublicClassificationSpecIndependent.stripTens_eq c c
  have reduced : ¬ 10 ∣ m := PublicClassificationSpecIndependent.stripTens_not_dvd c c nonzero le_rfl
  have hm : m ≠ 0 := by omega
  have len : Nat.log 10 c + 1 = (Nat.digits 10 m).length + z := by
    rw [← Nat.length_digits 10 c (by decide) nonzero]
    conv_lhs => rw [factor, Nat.mul_comm m, Nat.digits_base_pow_mul (by decide : 1 < (10 : Nat))
      (Nat.pos_of_ne_zero hm), List.length_append, List.length_replicate, Nat.add_comm]
  change decimalDigits c e = _
  rw [(congrArg (fun n => decimalDigits n e) factor).trans (decimalDigits_mul_pow m z e reduced)]
  simp only [PublicClassificationSpecIndependent.digitCount]
  rw [len, Nat.add_sub_cancel, Nat.cast_add]
  congr 1 <;> ring_nf

private theorem classifyDigits_spec (trailing : TrailingZerosPremise trailing_decimal_zeros)
    (widening : WideningPremise feelite.I128.Insts.CoreConvertFromU32.from)
    (c : Uint256) (nonzero : coefficientValue c ≠ 0) (d e places : I64)
    (hd : d.val = (Nat.log 10 (coefficientValue c) : Int) + 1)
    (limit : Nat) (pos : 0 < limit) (width : places.val = limit) :
    classify_digits coefficientInstance c d e places ⦃ r =>
      r = orderedClassification limit (decimalDigits (coefficientValue c) e.val) ⦄ := by
  have bound : d.val ≤ 78 := by have := digitCount_le c; omega
  have digitPos : 0 < d.val := by omega
  have erange : -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63 := e.hBounds
  have prange : -(2 ^ 63 : Int) ≤ places.val ∧ places.val < 2 ^ 63 := places.hBounds
  let wide := core.convert.num.FromI128I64.from
  have wideVal (x : I64) : (wide x).val = x.val := core.convert.num.FromI128I64.from_val_eq x
  let z := decimalValuation (coefficientValue c)
  let dec := decimalDigits (coefficientValue c) e.val
  have shape : dec = ⟨false, d.val + e.val - 1,
      (Nat.log 10 (coefficientValue c) + 1) - z,
      max 1 (d.val + e.val).toNat, (-(e.val + (z : Int))).toNat⟩ := by
    simpa only [dec, z, hd, Nat.cast_add, Nat.cast_one] using nonzeroDigits nonzero e.val
  have range : outside limit dec ↔ d.val + e.val ≤ -(limit : Int) ∨ (limit : Int) < d.val + e.val := by
    simp only [outside, shape, true_and]
    omega
  have frac : limit < dec.fractionalDigits ↔ (z : Int) < -(limit : Int) - e.val := by
    rw [shape]
    change limit < (-(e.val + (z : Int))).toNat ↔ _
    omega
  have sig : limit < dec.significantDigits ↔ (z : Int) < d.val - (limit : Int) := by
    rw [shape]
    change limit < Nat.log 10 (coefficientValue c) + 1 - z ↔ _
    omega
  change classify_digits coefficientInstance c d e places ⦃ r => r = orderedClassification limit dec ⦄
  unfold classify_digits
  simp only [lift, bind_ok,
    Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient.trailing_decimal_zeros]
  have sumMin : I128.min ≤ (wide d).val + (wide e).val := by
    rw [wideVal, wideVal, I128.min_eq]
    omega
  have sumMax : (wide d).val + (wide e).val ≤ I128.max := by
    rw [wideVal, wideVal, I128.max_eq]
    omega
  step with I128.add_spec sumMin sumMax as ⟨point, pointVal⟩
  rw [wideVal, wideVal] at pointVal
  by_cases upper : point > wide places
  · rw [ite_eq_left upper]
    have h : (wide places).val < point.val := (IScalar.lt_equiv _ _).mp upper
    rw [wideVal, width] at h
    simp only [WP.spec_ok, orderedClassification, ite_eq_left (range.mpr (Or.inr (by omega)))]
  · rw [ite_eq_right upper]
    have below : point.val ≤ (limit : Int) := by
      have := not_lt.mp (fun h => upper ((IScalar.lt_equiv _ _).mpr h))
      rw [wideVal, width] at this
      exact this
    have nmin : (wide places).val ≠ IScalar.min .I128 := by
      rw [wideVal, width, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
      omega
    step with IScalar.neg_step (wide places) nmin as ⟨lower, lowerVal⟩
    change lower.val = -(wide places).val at lowerVal
    rw [wideVal, width] at lowerVal
    by_cases under : point ≤ lower
    · rw [ite_eq_left under]
      have h := (IScalar.le_equiv _ _).mp under
      simp only [WP.spec_ok, orderedClassification, ite_eq_left (range.mpr (Or.inl (by omega)))]
    · rw [ite_eq_right under]
      have above : -(limit : Int) < point.val := by
        rw [← lowerVal]
        exact lt_of_not_ge (fun h => under ((IScalar.le_equiv _ _).mpr h))
      have inRange : ¬ outside limit dec := by
        rw [range]
        omega
      have fracMin : I128.min ≤ lower.val - (wide e).val := by
        rw [lowerVal, wideVal, I128.min_eq]
        omega
      have fracMax : lower.val - (wide e).val ≤ I128.max := by
        rw [lowerVal, wideVal, I128.max_eq]
        omega
      step with I128.sub_spec fracMin fracMax as ⟨fractional, fractionalVal⟩
      rw [lowerVal, wideVal] at fractionalVal
      have sigMin : I128.min ≤ (wide d).val - (wide places).val := by
        rw [wideVal, wideVal, width, I128.min_eq]
        omega
      have sigMax : (wide d).val - (wide places).val ≤ I128.max := by
        rw [wideVal, wideVal, width, I128.max_eq]
        omega
      step with I128.sub_spec sigMin sigMax as ⟨significant, significantVal⟩
      rw [wideVal, wideVal, width] at significantVal
      let needed := core.cmp.impls.OrdI128.max fractional significant
      have neededVal : needed.val = max fractional.val significant.val :=
        core.cmp.impls.OrdI128.max_val _ _
      by_cases positive : needed > 0#i128
      · rw [ite_eq_left positive]
        have positiveVal : 0 < needed.val := by scalar_tac
        have small : needed.val ≤ 77 := by
          rw [neededVal, max_le_iff]
          omega
        let cut := IScalar.hcast .U64 needed
        have cutVal : (cut.val : Int) = needed.val := by
          rw [IScalar.hcast_val_eq]
          change Int.ofNat ((needed.val % (2 ^ 64)).toNat) = needed.val
          rw [Int.emod_eq_of_lt positiveVal.le (by omega)]
          exact Int.toNat_of_nonneg positiveVal.le
        obtain ⟨zeros, call, zerosVal⟩ := trailing c cut
        rw [trailingZerosCount, ite_eq_right nonzero] at zerosVal
        obtain ⟨w, widenCall, wVal⟩ := widening zeros
        rw [call, bind_ok, widenCall, bind_ok]
        have lessFrac : w < fractional ↔ limit < dec.fractionalDigits := by
          rw [IScalar.lt_equiv, frac, ← fractionalVal, wVal, zerosVal]
          omega
        have lessSig : w < significant ↔ limit < dec.significantDigits := by
          rw [IScalar.lt_equiv, sig, ← significantVal, wVal, zerosVal]
          omega
        simp only [orderedClassification, ite_eq_right inRange, lessFrac, lessSig]
        split_ifs <;> exact (WP.spec_ok _).mpr rfl
      · rw [ite_eq_right positive]
        have nonpos : needed.val ≤ 0 := by scalar_tac
        have noFrac : ¬ limit < dec.fractionalDigits := by
          rw [frac, ← fractionalVal]
          omega
        have noSig : ¬ limit < dec.significantDigits := by
          rw [sig, ← significantVal]
          omega
        simp only [orderedClassification, ite_eq_right inRange, ite_eq_right noFrac, ite_eq_right noSig, WP.spec_ok]

section

unseal Result

theorem classifyDigits_exact (trailing : TrailingZerosPremise trailing_decimal_zeros)
    (widening : WideningPremise feelite.I128.Insts.CoreConvertFromU32.from)
    (c : Uint256) (nonzero : coefficientValue c ≠ 0) (d e places : I64)
    (hd : d.val = (Nat.log 10 (coefficientValue c) : Int) + 1)
    (limit : Nat) (pos : 0 < limit) (width : places.val = limit) :
    classify_digits coefficientInstance c d e places =
      .ok (orderedClassification limit (decimalDigits (coefficientValue c) e.val)) := by
  have spec := classifyDigits_spec trailing widening c nonzero d e places hd limit pos width
  generalize classify_digits coefficientInstance c d e places = result at spec ⊢
  cases result using ITree.cases with
  | ret r => exact congrArg Result.ok ((WP.spec_ok r).mp spec)
  | div => exact (WP.spec_div.mp spec).elim
  | vis effect continuation => exact ((WP.spec_vis effect continuation).mp spec).elim

end

theorem classifyNumber_exact (contracts : Contracts) (c : Uint256) (e : I64) :
    classify_number c e = .ok (orderedClassification 38 (decimalDigits (coefficientValue c) e.val)) := by
  unfold classify_number
  rw [is_zero_eq_decide, bind_ok]
  by_cases hz : coefficientValue c = 0
  · simp [hz, orderedClassification, outside, decimalDigits]
  · obtain ⟨d, count, hd⟩ := contracts.digitCountHolds c
    simp only [decide_eq_false hz, Bool.false_eq_true, ite_false, count, bind_ok]
    exact classifyDigits_exact contracts.trailingZerosHolds contracts.wideningHolds c hz d e PUBLIC_DECIMAL_PLACES hd 38
      (by decide) (by rw [PUBLIC_DECIMAL_PLACES]; rfl)

theorem fromExact_fields :
  Contracts → PublicClassificationSpec.I64ToI32Contract →
  ∀ slots (input : FixedExactDecimal), RestatementView.ValidSlots slots →
    let classification := orderedClassification 38 (decimalDigits (coefficientValue input.coefficient) input.exponent.val)
    (¬ RestatementView.SelectsNarrow input → RestatementView.StoreValue) →
    RestatementView.Run
      (RestatementView.SelectsNarrow input ∨ RestatementView.StoreReturnsAt slots ⟨input, classification⟩)
      (feelite.number.Number.from_exact slots input)
      (fun (n, out) => n = RestatementView.encode (input, classification) ∧ RestatementView.ValidSlots out) := by
  intro contracts exponent slots input valid expected content
  have classified := classifyNumber_exact contracts input.coefficient input.exponent
  have classifier : NumberStorageSpec.Classifier := by
    intro c e
    exact ⟨_, checked_public (orderedClassification_checked _ _), classifyNumber_exact contracts c e⟩
  obtain ⟨post, returns⟩ := NumberStorageProof.from_exact classifier exponent slots input valid content
  refine ⟨?_, ?_⟩
  · intro pair run
    obtain ⟨classification, fields, validOut, classifiedOut, _⟩ := post pair run
    have same : classification = expected := Result.ok_injective (classifiedOut.symm.trans classified)
    exact ⟨same ▸ fields, validOut⟩
  · rintro (narrow | wide)
    · exact returns (Or.inl narrow)
    · exact returns (Or.inr ⟨_, classified, wide⟩)

end Feelite.PublicClassificationProof

theorem classifyNumber_holds : Feelite.PublicClassificationFinalStatementTypes.classifyNumber := by
  intro contracts coefficient exponent
  exact ⟨_, checked_public (orderedClassification_checked _ _), classifyNumber_exact contracts _ _⟩

theorem fromExact_holds : Feelite.PublicClassificationFinalStatementTypes.fromExact := by
  intro contracts exponent slots input valid content
  obtain ⟨post, returns⟩ :=
    Feelite.NumberStorageProof.from_exact (classifyNumber_holds contracts) exponent slots input valid content
  refine ⟨?_, returns⟩
  intro pair run
  obtain ⟨classification, same, outValid, _, allowed⟩ := post pair run
  refine ⟨outValid, classification, same, ?_, allowed⟩
  rw [same, Feelite.NumberStorageProof.encoded_fields exponent]

theorem Feelite.PublicClassificationProof.from_exact_independent : Feelite.PublicClassificationSpecIndependent.FromExactStatement := by
  intro classifier exponent slots d valid content
  obtain ⟨post, returns⟩ :=
    Feelite.NumberStorageProof.from_exact ((classifyNumber_targets_equiv _).mpr classifier)
      exponent slots d valid content
  refine ⟨?_, returns⟩
  intro pair run
  obtain ⟨classification, same, outValid, _, allowed⟩ := post pair run
  exact ⟨outValid, classification, same, (allowedResult_iff_signedValue d classification).mp allowed⟩

#check classifyNumber_holds
#check fromExact_holds
#print axioms classifyNumber_holds
#print axioms fromExact_holds
