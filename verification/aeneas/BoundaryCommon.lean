import DecimalStoredNumber
import PublicClassificationPremises
import BoundarySpec

namespace Feelite.BoundaryCommon

open Aeneas Aeneas.Std DecimalStorage NumberStorageSpec
open RestatementView (StoreValue Run ValidSlots SelectsNarrow value toFixed)
open PublicClassificationSpec (FixedExactDecimal coefficientValue valueOf)
open feelite.number (Number WideSlots)

abbrev Classifier := PublicClassificationSpec.ClassifyNumberTarget feelite.number.decimal_text.classify_number

def BuildExact : Prop := FromExact

theorem built_of_classifier : BuildExact := NumberStorageProof.from_exact

theorem built :
  PublicClassificationPremises.Contracts → PublicClassificationSpec.I64ToI32Contract → ∀ slots d, ValidSlots slots →
    (¬ SelectsNarrow d → StoreValue) →
    Run (ReturnsAt slots d) (Number.from_exact slots d) (ExactFields d) := by
  intro contracts
  exact built_of_classifier (classifyNumber_holds contracts)

private theorem rational_eq_value (d : FixedExactDecimal) :
    DecimalStoredNumber.rational d = value d := by
  unfold DecimalStoredNumber.rational value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
  cases d.negative <;> simp

theorem store_exact : StoreExact := by
  intro okOrElse slots span operation d f contracts
  let callback := feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure
  have choose (selected : Option feelite.number.NumberStorage) :
      feelite.core.option.Option.ok_or_else callback selected (span, operation) =
        BoundaryCallerPremises.okOrElseModel callback selected (span, operation) :=
    okOrElse callback selected (span, operation)
  have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (DecimalStoredNumber.rational f)) := by
    rwa [rational_eq_value]
  obtain ⟨_, _, classified, someCase, noneCase⟩ := DecimalStoredNumber.storage_selected f library
  have run : feelite.eval.numeric.store_exact slots span operation d =
      Std.bind (feelite.number.decimal_text.stored_number f) (fun selected => do
        let result ← feelite.core.option.Option.ok_or_else callback selected (span, operation)
        let flow ← core.result.Result.Insts.CoreOpsTry.branch result
        match flow with
        | .Continue storage =>
          let (n, out) ← feelite.number.NumberStorage.place storage slots
          .ok (core.result.Result.Ok n, out)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Number (core.convert.FromSame feelite.eval.failure.EvaluationFailure) residual
          .ok (err, slots)) := by
    dsimp only [f]
    cases d with
    | Narrow n =>
      exact congrArg (fun choice => Std.bind choice _)
        (DecimalStoredNumber.stored_narrow_eq n contracts.classification)
    | Wide n => rfl
  rw [run]
  constructor
  · intro fit valid content
    obtain ⟨selected, stored, _, select⟩ := someCase (by rwa [rational_eq_value])
    have exactRun : Number.from_exact slots f = feelite.number.NumberStorage.place selected slots := by
      simp only [Number.from_exact, classified, select, Std.bind_ok]
    have checked := NumberStorageProof.from_exact (classifyNumber_holds contracts.classification)
      (contracts.exponent fit) slots f valid content
    rw [exactRun] at checked
    erw [stored, Std.bind_ok, choose]
    simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact NumberStorageProof.run_map checked (fun value h => ⟨value.1, rfl, h⟩)
  · intro outside
    erw [noneCase (by rwa [rational_eq_value]), Std.bind_ok, choose]
    simp only [BoundaryCallerPremises.okOrElseModel, callback,
      feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure.call_once,
      Std.bind_assoc, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.uncurry_apply_pair, bind_tc_eq]

theorem store_exact_of_classification {P : Prop}
    (contracts : P → PublicClassificationPremises.Contracts) : StoreExactFor P := by
  intro okOrElse slots span operation d f library
  exact store_exact okOrElse slots span operation d
    ⟨contracts library.classification, library.exponent, library.branch, library.fromResidual⟩

abbrev Failure := feelite.eval.failure.EvaluationFailure

theorem mapped_failure :
  ∀ (β : Type) (failure : Result Failure)
    (continuation : core.result.Result FixedExactDecimal Failure → Result β),
    (do
      let mapped ← (do
        let built ← failure
        Result.ok (core.result.Result.Err built : core.result.Result FixedExactDecimal Failure))
      continuation mapped) = (do
      let built ← failure
      continuation (.Err built)) := by
  intro β failure continuation
  rw [bind_assoc_eq]
  congr 1
  funext err
  exact bind_tc_ok _ _

theorem scaled (s : ℚ) (e : Int) :
    s * (10 : ℚ) ^ e.toNat / (10 : ℚ) ^ (-e).toNat = s * (10 : ℚ) ^ e := by
  rcases le_total 0 e with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
    have he : e = -(n : Int) := by omega
    subst he
    simp [zpow_neg, div_eq_mul_inv]

theorem valueOf_eq (x : FixedExactDecimal) :
    valueOf x =
      ((if x.negative then -(coefficientValue x.coefficient : Int)
        else (coefficientValue x.coefficient : Int) : Int) : ℚ) * (10 : ℚ) ^ x.exponent.val := by
  unfold PublicClassificationSpec.valueOf PublicClassificationSpec.exactValue
  rw [scaled]

theorem coefficient_lt (x : FixedExactDecimal) : coefficientValue x.coefficient < 2 ^ 256 := by
  have bound : ∀ words : List U64,
      words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 < (2 ^ 64) ^ words.length := by
    intro words
    induction words with
    | nil => simp
    | cons word words ih =>
      have small : word.val < 2 ^ 64 := by scalar_tac
      calc
        (word :: words).foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 =
            word.val + 2 ^ 64 * words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 := rfl
        _ < 2 ^ 64 + 2 ^ 64 * words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 :=
          Nat.add_lt_add_right small _
        _ = 2 ^ 64 * (words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 + 1) := by
          rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ 2 ^ 64 * (2 ^ 64) ^ words.length := Nat.mul_le_mul_left _ ih
        _ = (2 ^ 64) ^ (word :: words).length := by
          exact (pow_succ' (2 ^ 64 : Nat) words.length).symm
  have h := bound x.coefficient.val
  rw [x.coefficient.property] at h
  exact h

open BoundarySpec (Storable)

theorem storable_stored (x : FixedExactDecimal) : Storable (valueOf x) := by
  have bound := coefficient_lt x
  have range := x.exponent.hBounds
  refine ⟨if x.negative then -(coefficientValue x.coefficient : Int)
    else (coefficientValue x.coefficient : Int), x.exponent.val, ?_, ?_, ?_, (valueOf_eq x).symm⟩
  · cases x.negative <;> simpa using bound
  · scalar_tac
  · scalar_tac

open BoundarySpec (OtherFailure)

/-- `ByteArray.toList` lists the stored bytes in order. -/
theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have loop_eq : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r h ih =>
      have here : bs.get! i = bs.data.toList[i] := by
        simp only [ByteArray.get!, Array.getElem_toList]
        exact getElem!_pos bs.data i h
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append, here,
        List.getElem_cons_drop]
    | case2 i r h =>
      have outside : bs.data.toList.length ≤ i := by simpa using h
      rw [List.drop_eq_nil_of_le outside, List.append_nil]
  unfold ByteArray.toList
  simpa using loop_eq 0 []

/-- Two string literals whose first bytes differ give different `Str` values. -/
theorem toStr_ne {a b : String} (ha : a.toByteArray.size ≤ U32.max)
    (hb : b.toByteArray.size ≤ U32.max)
    (differ : a.toByteArray.data.toList.head?.map UInt8.toNat ≠
      b.toByteArray.data.toList.head?.map UInt8.toNat) :
    toStr a ha ≠ toStr b hb := by
  intro same
  apply differ
  have first := congrArg (fun s : Str => s.val.head?.map (fun x : U8 => x.val)) same
  simp only [toStr, toList_eq, UScalarTy.U8_numBits_eq, Nat.reducePow, Fin.mk_uInt8ToNat,
    BitVec.ofFin_uInt8ToFin, Slice.from_val, List.head?_map, Option.map_map] at first
  exact first

/-- A code whose first byte differs from those of `RESOURCE_LIMIT` and `SUBSET_UNSUPPORTED` is
not the code of another failure. -/
theorem not_other {code : String} (h : code.toByteArray.size ≤ U32.max)
    (limit : code.toByteArray.data.toList.head?.map UInt8.toNat ≠
      "RESOURCE_LIMIT".toByteArray.data.toList.head?.map UInt8.toNat)
    (subset : code.toByteArray.data.toList.head?.map UInt8.toNat ≠
      "SUBSET_UNSUPPORTED".toByteArray.data.toList.head?.map UInt8.toNat) :
    ¬ OtherFailure (toStr code h) :=
  fun other => other.elim (toStr_ne _ _ limit) (toStr_ne _ _ subset)

end Feelite.BoundaryCommon
