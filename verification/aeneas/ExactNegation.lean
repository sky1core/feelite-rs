import CoreDivision
import PublicClassificationPremises
import DecimalStorage
import RestatementView
import NumberConstructionProof
import BoundaryArithmeticProof
import CoreWorld.DivisionNormalizeCanonical
import Batteries.Tactic.OpenPrivate

namespace Feelite.ExactNegation

open Aeneas Aeneas.Std
open DecimalStorage
open RestatementView
open PublicClassificationSpecIndependent (signedValue coefficientValue coefficientValue_eq allowed_neg)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

noncomputable section

open feelite.Feelite.DivisionNormalizeCanonical (Canonical)
open BoundarySpec (Classified)
open feelite.number (NarrowNumber WideSlots Number)
open NumberConstructionFinalStatementTypes (SignFields SignedResult)
open private narrow_magnitude scalar_padding_fields coefficient_observation packed_words_value from_parts_fields sign_parts_value from NumberConstructionProof
open private checked from NumberPadding

structure Conversions : Prop extends CoreDivision.PaddingCalls

def signKernel (a : feelite.number.Number) :=
  let expected := (stored a).1
  do
    let d ← expected.without_padding
    FixedExactDecimal.from_parts d.coefficient d.exponent (!expected.negative)

def Checks.negated : Prop :=
  Conversions →
  PublicClassificationPremises.StorageContracts True True →
  ∀ (a : feelite.number.Number) (slots : feelite.number.WideSlots),
    ValidSlots slots → (WideReads ∨ IsNarrow a) →
    let expected := (stored a).1
    let normalized := signKernel a
    let post := fun (b, next) =>
      RestatementView.value (stored b).1 = -RestatementView.value expected ∧
      (stored b).2 = (stored a).2 ∧
      Canonical (stored b).1 ∧ (Classified (stored a) ↔ Classified (stored b)) ∧ ValidSlots next
    (∀ f, normalized = .ok f → ¬ SelectsNarrow f → StoreValue) →
    Run (∀ f, normalized = .ok f → SelectsNarrow f ∨ StoreReturnsAt slots ⟨f, (stored a).2⟩)
      (feelite.number.Number.negated a slots) post

theorem padding (std : Conversions) : NumberPadding.Contracts :=
  std.toPaddingCalls.contracts

private theorem coefficient_same (d : FixedExactDecimal) :
    feelite.Feelite.DivisionSpec.coefficientValue d.coefficient =
      PublicClassificationSpecIndependent.coefficientValue d.coefficient := by
  unfold feelite.Feelite.DivisionSpec.coefficientValue PublicClassificationSpecIndependent.coefficientValue
  induction d.coefficient.val with
  | nil => rfl
  | cons w ws ih =>
    simp only [PublicClassificationSpecIndependent.limbsValue, List.foldr_cons, ih]

private theorem coefficient_injective {a b : feelite.feelite_decnum.Uint256}
    (values : PublicClassificationSpecIndependent.coefficientValue a = PublicClassificationSpecIndependent.coefficientValue b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply feelite.Feelite.DivisionProof.wordsValue_injective (a.property.trans b.property.symm)
  unfold PublicClassificationSpecIndependent.coefficientValue at values
  have bridge (ws : List U64) : feelite.Feelite.DivisionCorePremises.wordsValue ws = PublicClassificationSpecIndependent.limbsValue ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      change w.val + 2^64 * feelite.Feelite.DivisionCorePremises.wordsValue ws = w.val + 2^64 * PublicClassificationSpecIndependent.limbsValue ws
      rw [ih]
  rw [bridge, bridge, values]

private theorem normalized_count (n q k limit : ℕ)
    (factor : n = q * 10^k) (small : k < limit)
    (zero : n = 0 → k = 0) (last : n ≠ 0 → k < limit → q % 10 ≠ 0) :
    (q,k) = PublicClassificationSpecIndependent.stripTens n n := by
  by_cases hz : n = 0
  · have hk := zero hz
    have hq : q = 0 := by simpa [hz, hk] using factor.symm
    simp [hq, hk, hz, PublicClassificationSpecIndependent.stripTens]
  · have hk : k = PublicClassificationPremises.decimalValuation n := by
      apply Nat.le_antisymm
      · exact (PublicClassificationPremises.pow_dvd_iff_le_valuation hz _).mp ⟨q, factor.trans (Nat.mul_comm _ _)⟩
      · by_contra! greater
        obtain ⟨m, hm⟩ := (PublicClassificationPremises.pow_dvd_iff_le_valuation hz (k+1)).mpr (by omega)
        have cancel : q = 10 * m := by
          apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^k)
          calc
            10^k*q = n := (Nat.mul_comm _ _).trans factor.symm
            _ = 10^(k+1)*m := hm
            _ = 10^k*(10*m) := by rw [pow_succ, Nat.mul_assoc]
        exact last hz small (Nat.mod_eq_zero_of_dvd ⟨m, cancel⟩)
    have hn : (PublicClassificationSpecIndependent.stripTens n n).1 ≠ 0 := by
      intro h
      have eq := PublicClassificationSpecIndependent.stripTens_eq n n
      simp [h] at eq
      exact hz eq
    have hs : (PublicClassificationSpecIndependent.stripTens n n).2 = PublicClassificationPremises.decimalValuation n := by
      apply Nat.le_antisymm
      · exact (PublicClassificationPremises.pow_dvd_iff_le_valuation hz _).mp ⟨_, (PublicClassificationSpecIndependent.stripTens_eq n n).trans (Nat.mul_comm _ _)⟩
      · by_contra! greater
        obtain ⟨m, hm⟩ := (PublicClassificationPremises.pow_dvd_iff_le_valuation hz ((PublicClassificationSpecIndependent.stripTens n n).2+1)).mpr (by omega)
        have cancel : (PublicClassificationSpecIndependent.stripTens n n).1 = 10 * m := by
          apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^(PublicClassificationSpecIndependent.stripTens n n).2)
          calc
            10^(PublicClassificationSpecIndependent.stripTens n n).2*(PublicClassificationSpecIndependent.stripTens n n).1 = n :=
              (Nat.mul_comm _ _).trans (PublicClassificationSpecIndependent.stripTens_eq n n).symm
            _ = 10^((PublicClassificationSpecIndependent.stripTens n n).2+1)*m := hm
            _ = 10^(PublicClassificationSpecIndependent.stripTens n n).2*(10*m) := by rw [pow_succ, Nat.mul_assoc]
        exact PublicClassificationSpecIndependent.stripTens_not_dvd n n hz le_rfl ⟨m,cancel⟩
    refine Prod.ext ?_ (hk.trans hs.symm)
    dsimp only
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^k)
    rw [← factor, hk, ← hs]
    exact PublicClassificationSpecIndependent.stripTens_eq n n


private theorem kernel_fields (c : NumberPadding.Contracts) (a : Number) :
    ∃ f, signKernel a = .ok f ∧ SignFields a (!(stored a).1.negative) f := by
  cases a with
  | Wide p =>
    let expected := (stored (.Wide p)).1
    obtain ⟨d, read, _⟩ := NumberPadding.withoutPadding c expected
    let parts : FixedExactDecimal := { d with negative := !expected.negative }
    refine ⟨NumberStorageSpec.fromPartsFields parts, ?_, ⟨d,read,rfl⟩⟩
    unfold signKernel
    change Std.bind expected.without_padding _ = _
    rw [read, Std.bind_ok]
    exact from_parts_fields parts
  | Narrow n =>
    let expected := (stored (.Narrow n)).1
    let norm := PublicClassificationSpecIndependent.stripTens (RestatementView.coefficientValue expected)
      (RestatementView.coefficientValue expected)
    obtain ⟨x, _, hx⟩ := narrow_magnitude n
    have srcCoef : PublicClassificationSpecIndependent.coefficientValue expected.coefficient = x.val := by
      rw [coefficient_observation, ← hx]
    have srcExp : expected.exponent.val = n.exponent.val :=
      I64.ofInt_val_eq (by scalar_tac)
    obtain ⟨gap, hg, hgap⟩ := c.absDiffHolds expected.exponent
    obtain ⟨q,k,removed,bound,count,factor,zero,last⟩ := c.padding expected.coefficient gap
    have small : k.val < gap.val := by
      rw [hgap, srcExp]
      have ex := n.exponent.hBounds
      have hm : core.num.I64.MAX.val = 9223372036854775807 := by decide
      rw [hm]
      have nonneg : 0 ≤ 9223372036854775807 - n.exponent.val := by scalar_tac
      have ha := Int.natAbs_of_nonneg nonneg
      scalar_tac
    rw [srcCoef] at factor zero last
    have pair := normalized_count x.val (PublicClassificationSpecIndependent.coefficientValue q) k.val gap.val factor small zero last
    have pair' : (PublicClassificationSpecIndependent.coefficientValue q,k.val) = norm := by
      rw [hx] at pair
      exact pair
    have qValue : PublicClassificationSpecIndependent.coefficientValue q = norm.1 := congrArg Prod.fst pair'
    have kValue : k.val = norm.2 := congrArg Prod.snd pair'
    have qBound : norm.1 < 2^128 := by
      rw [← qValue]
      have h : PublicClassificationSpecIndependent.coefficientValue q ≤ x.val := by
        conv_rhs => rw [factor]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      exact lt_of_le_of_lt h x.hBounds
    let words : feelite.feelite_decnum.Uint256 := Array.make 4#usize
      [⟨BitVec.ofNat 64 norm.1⟩, ⟨BitVec.ofNat 64 (norm.1 / 2^64)⟩, 0#u64, 0#u64]
    have wordsValue : PublicClassificationSpecIndependent.coefficientValue words = norm.1 := by
      unfold words
      rw [packed_words_value]
      change norm.1 % 2^64 + 2^64 * ((norm.1/2^64) % 2^64) = norm.1
      have hi : norm.1 / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa using qBound)
      rw [Nat.mod_eq_of_lt hi, Nat.mod_add_div]
    have wordsEq : words = q := coefficient_injective (wordsValue.trans qValue.symm)
    obtain ⟨delta, widen, dv⟩ := c.fromU32Holds k (by omega)
    obtain ⟨e, add, sum⟩ := checked (I64.add_spec (x := expected.exponent) (y := delta)
      (by rw [srcExp,dv]; have hh := n.exponent.hBounds; scalar_tac)
      (by rw [srcExp,dv]; have hh := n.exponent.hBounds; scalar_tac))
    have expValue : e.val = expected.exponent.val + (norm.2 : Int) := by rw [sum,dv,kValue]
    have expEq : (⟨BitVec.ofInt 64 (expected.exponent.val +(norm.2 : Int))⟩ : I64) = e := by
      rw [← expValue]
      apply IScalar.eq_of_val_eq
      exact I64.ofInt_val_eq e.hBounds
    let stripped : FixedExactDecimal := { expected with coefficient := q, exponent := e }
    have read : expected.without_padding = .ok stripped := by
      unfold FixedExactDecimal.without_padding
      rw [hg, Std.bind_ok, removed, Std.bind_ok]
      change Std.bind (feelite.I64.Insts.CoreConvertFromU32.from k) _ = _
      rw [widen, Std.bind_ok, add, Std.bind_ok]
    let parts : FixedExactDecimal := { stripped with negative := !expected.negative }
    refine ⟨NumberStorageSpec.fromPartsFields parts, ?_, ?_⟩
    · unfold signKernel
      change Std.bind expected.without_padding _ = _
      rw [read, Std.bind_ok]
      exact from_parts_fields parts
    · change NumberStorageSpec.fromPartsFields parts = NumberStorageSpec.fromPartsFields _
      congr 1
      exact (by
        unfold parts stripped
        simp only [← wordsEq, ← expEq, words, norm, expected])

private theorem kernel_canonical (c : NumberPadding.Contracts) (a : Number) {f : FixedExactDecimal}
    (run : signKernel a = .ok f) : Canonical f := by
  let expected := (stored a).1
  obtain ⟨d, read, _, reduced⟩ := NumberPadding.withoutPaddingReduced c expected
  let parts : FixedExactDecimal := { d with negative := !expected.negative }
  unfold signKernel at run
  change Std.bind expected.without_padding _ = _ at run
  rw [read, Std.bind_ok] at run
  have same := Result.ok_injective ((from_parts_fields parts).symm.trans run)
  rw [← same]
  by_cases zero : RestatementView.coefficientValue parts = 0
  · simp only [NumberStorageSpec.fromPartsFields, zero, ite_true]
    constructor
    · intro _
      exact ⟨rfl,rfl⟩
    · intro nonzero _
      exfalso
      apply nonzero
      change feelite.Feelite.DivisionSpec.coefficientValue parts.coefficient = 0
      rw [coefficient_same, coefficient_observation, zero]
  · simp only [NumberStorageSpec.fromPartsFields, zero, ite_false]
    constructor
    · intro h
      exfalso
      apply zero
      rw [coefficient_same, coefficient_observation] at h
      exact h
    · intro nz room divides
      have nonzero : PublicClassificationSpecIndependent.coefficientValue d.coefficient ≠ 0 := by
        intro h
        apply nz
        rwa [coefficient_same]
      have absent := reduced nonzero room
      rw [coefficient_same] at divides
      unfold feelite.Feelite.DivisionProof.signedCoefficient at divides
      cases h : parts.negative <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at divides
      · exact absent (by exact_mod_cast divides)
      · rw [dvd_neg] at divides
        exact absent (by exact_mod_cast divides)

private theorem rat (d : FixedExactDecimal) : RestatementView.value d = signedValue d := by
  rw [BoundaryFinalStatementTypes.storage_value_eq, BoundaryCommon.valueOf_eq]
  unfold signedValue PublicClassificationSpecIndependent.exactValue PublicClassificationSpecIndependent.valueOf
  rw [← coefficientValue_eq]
  cases d.negative <;> simp

theorem negated : Checks.negated := by
  intro std storage a slots valid reads expected normalized post content
  have i32 := storage.exponent trivial
  obtain ⟨f,kernel,fields⟩ := kernel_fields (padding std) a
  have specification := NumberConstructionProof.signs_holds (padding std) slots a valid
  have selected := specification.2.2.1 (fun _ => i32)
    (fun wide => reads.resolve_right wide) f fields (fun narrow => content f kernel narrow)
  refine ⟨?_,?_⟩
  · intro out run
    obtain ⟨validNext, encoded, held⟩ := selected.1 out run
    obtain ⟨b,next⟩ := out
    change b = encode (f, (stored a).2) at encoded
    have final : stored b = (f, (stored a).2) := by
      rw [encoded, NumberStorageProof.encoded_fields i32]
    have classification : (stored b).2 = (stored a).2 := by rw [final]
    have value_same : signedValue (stored b).1 = -signedValue (stored a).1 := held.1
    refine ⟨?_,?_,?_,?_,validNext⟩
    · rw [rat, rat]
      exact value_same
    · exact classification
    · rw [final]
      exact kernel_canonical (padding std) a kernel
    · unfold Classified
      rw [allowedResult_iff_signedValue, allowedResult_iff_signedValue]
      rw [value_same, classification, allowed_neg]
  · intro returns
    exact selected.2 (returns f kernel)


end
end Feelite.ExactNegation

#print axioms Feelite.ExactNegation.padding
#print axioms Feelite.ExactNegation.negated
