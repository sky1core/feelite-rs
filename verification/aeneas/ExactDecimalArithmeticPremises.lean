import ExactDecimalArithmeticCanonical
import SliceSearch
import DecimalPadding

namespace Feelite.ExactDecimalArithmeticPremises

open Aeneas Aeneas.Std
open ExactDecimalArithmeticSpec ExactDecimalArithmeticCanonical

export ExactDecimalArithmeticCanonical.Words (radix wordsValue wordsValue_lt)
open ExactDecimalArithmeticCanonical.Words (radix_pos encodeWords encodeWords_length wordsValue_encode)

section Product

abbrev CombineFn := Slice U64 → Slice U64 → Bool → Result (Bool × Slice U64)
abbrev MulActiveFn := Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)

def combined (a b : Nat) (subtract : Bool) : Int :=
  if subtract then (a : Int) - b else (a : Int) + b

def CombinePremise (f : CombineFn) : Prop :=
  ∀ left right subtract, left.val.length = 8 → right.val.length = 8 →
    let n := combined (wordsValue left.val) (wordsValue right.val) subtract
    ∃ propagated low, f left right subtract = .ok (propagated, low) ∧ low.val.length = 8 ∧
      wordsValue low.val = (n % (radix ^ 8 : Nat)).toNat ∧
      (propagated = false ↔ 0 ≤ n ∧ n < (radix ^ 8 : Nat))

def ActivePrefix (words : Slice U64) : Prop :=
  words.val.length ≤ 4 ∧ ∀ last, words.val.getLast? = some last → last.val ≠ 0

def MulActivePremise (f : MulActiveFn) : Prop :=
  ∀ left right out, ActivePrefix left → ActivePrefix right →
    out.val = List.replicate 8 0#u64 →
    ∃ product, f left right out = .ok product ∧ product.val.length = 8 ∧
      wordsValue product.val = wordsValue left.val * wordsValue right.val

private def combineModel : CombineFn := fun left right subtract =>
  let n := combined (wordsValue left.val) (wordsValue right.val) subtract
  let modulus := radix ^ left.val.length
  let low := encodeWords left.val.length (n % (modulus : Int)).toNat
  .ok (decide (¬ (0 ≤ n ∧ n < (modulus : Int))),
    Slice.from low (by rw [encodeWords_length]; exact left.property))

private theorem combineModel_satisfies : CombinePremise combineModel := by
  intro left right subtract hl _
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · rw [Slice.from_val, encodeWords_length, hl]
  · have pos : (0 : Int) < (radix ^ 8 : Nat) := by decide
    have h := Int.emod_lt_of_pos
      (combined (wordsValue left.val) (wordsValue right.val) subtract) pos
    rw [Slice.from_val, hl, wordsValue_encode]
    omega
  · simp [hl]

private def mulActiveModel : MulActiveFn := fun left right out =>
  let n := wordsValue left.val * wordsValue right.val
  let product := encodeWords out.val.length n
  .ok (Slice.from product (by rw [encodeWords_length]; exact out.property))

private theorem mulActiveModel_satisfies : MulActivePremise mulActiveModel := by
  intro left right out hl hr hout
  have width : out.val.length = 8 := by rw [hout, List.length_replicate]
  have hL := lt_of_lt_of_le (wordsValue_lt left.val) (Nat.pow_le_pow_right radix_pos hl.1)
  have hR := lt_of_lt_of_le (wordsValue_lt right.val) (Nat.pow_le_pow_right radix_pos hr.1)
  have bound : wordsValue left.val * wordsValue right.val < radix ^ 8 := by
    rw [show 8 = 4 + 4 from rfl, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hL hR
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Slice.from_val, encodeWords_length, width]
  · rw [Slice.from_val, width, wordsValue_encode _ _ bound]

abbrev NormalizeFn (C : Type) := C → I128 → Bool → Result RawResult
abbrev Scratch := Array U64 8#usize
abbrev WideNormalization := feelite_decnum.fixed_exact.normalized.WideNormalization Scratch

def signed (n : Nat) (negative : Bool) : Int :=
  if negative then -(n : Int) else n

def Correct (q : ℚ) (r : ArithmeticResult) : Prop :=
  AllowedResult q r ∧ match r with
    | .Ok stored => Canonical stored
    | .Err _ => True

def normalizationValue {C : Type} (magnitude : C → Nat)
    (c : C) (e : I128) (negative : Bool) : ℚ :=
  decimalValue (signed (magnitude c) negative) e.val

/-- A stored result uses the wide constructor only for coefficients at least 2^128. -/
def WidthCanonical : RawResult → Prop
  | .Ok (.Wide f) => 2 ^ 128 ≤ coefficientValue f.coefficient
  | _ => True

private theorem narrowValue (n : feelite_decnum.fixed_exact.normalized.NarrowDecimal) :
    coefficientValue (toFixed (.Narrow n)).coefficient = n.coefficient.val := by
  have hn : n.coefficient.val < 2 ^ 128 := U128.lt_succ_max _
  have hdiv : n.coefficient.val / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 hn
  change (BitVec.ofNat 64 (n.coefficient.val % 2^64)).toNat +
    2^64 * ((BitVec.ofNat 64 (n.coefficient.val / 2^64)).toNat + 2^64 * (0 + 2^64 * (0 + 2^64 * 0))) = _
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hdiv]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_add_div]

theorem resultView_injective {r r' : RawResult}
    (left : WidthCanonical r) (right : WidthCanonical r')
    (same : resultView r = resultView r') : r = r' := by
  cases r with
  | Err e =>
    cases r' <;> cases same
    rfl
  | Ok x =>
    cases r' with
    | Err e => cases same
    | Ok y =>
      have fixed : toFixed x = toFixed y := by injection same
      have mag := congrArg (fun d => coefficientValue d.coefficient) fixed
      cases x with
      | Narrow a =>
        cases y with
        | Narrow b =>
          rw [narrowValue, narrowValue] at mag
          have exp := congrArg (fun d => d.exponent) fixed
          have neg := congrArg (fun d => d.negative) fixed
          cases a
          cases b
          simp only [toFixed] at exp neg
          have coeff := (UScalar.eq_equiv _ _).2 mag
          subst_vars
          rfl
        | Wide b =>
          rw [narrowValue] at mag
          have bound : a.coefficient.val < 2 ^ 128 := U128.lt_succ_max _
          exact False.elim (Nat.not_lt_of_ge right (mag ▸ bound))
      | Wide a =>
        cases y with
        | Wide b =>
          change a = b at fixed
          subst b
          rfl
        | Narrow b =>
          rw [narrowValue] at mag
          have bound : b.coefficient.val < 2 ^ 128 := U128.lt_succ_max _
          exact False.elim (Nat.not_lt_of_ge left (mag.symm ▸ bound))

theorem correct_result_unique {q : ℚ} {r r' : RawResult}
    (left : Correct q (resultView r)) (right : Correct q (resultView r'))
    (wl : WidthCanonical r) (wr : WidthCanonical r') : r = r' := by
  apply resultView_injective wl wr
  generalize resultView r = x at left ⊢
  generalize resultView r' = y at right ⊢
  cases x with
  | Ok a =>
    have ha : exactValue a = q := left.1
    cases y with
    | Ok b =>
      have hb : exactValue b = q := right.1
      exact congrArg _ (canonical_unique left.2 right.2 (ha.trans hb.symm))
    | Err error => cases error; exact False.elim (right.1 (ha ▸ stored_fits a))
  | Err error =>
    cases error
    cases y with
    | Ok b =>
      have hb : exactValue b = q := right.1
      exact False.elim (left.1 (hb ▸ stored_fits b))
    | Err error => cases error; rfl

def NormalizePremise {C : Type} (f : NormalizeFn C)
    (magnitude : C → Nat) (input : C → Prop) : Prop :=
  (∀ c e negative, input c → -(2 ^ 64 : Int) ≤ e.val → e.val ≤ 2 ^ 64 →
    ∃ r, f c e negative = .ok r ∧ Correct (normalizationValue magnitude c e negative) (resultView r)) ∧
  (∀ c e negative r, input c → -(2 ^ 64 : Int) ≤ e.val → e.val ≤ 2 ^ 64 →
    f c e negative = .ok r → WidthCanonical r)

theorem NormalizePremise.observed {f : NormalizeFn C} {magnitude input}
    (h : NormalizePremise f magnitude input) {c e negative r}
    (hc : input c) (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64)
    (run : f c e negative = .ok r) :
    Correct (normalizationValue magnitude c e negative) (resultView r) ∧ WidthCanonical r := by
  obtain ⟨other, eq, correct⟩ := h.1 c e negative hc lo hi
  have same := Result.ok_injective (eq.symm.trans run)
  exact ⟨same ▸ correct, h.2 c e negative r hc lo hi run⟩

theorem NormalizePremise.agree {f : NormalizeFn C} {g : NormalizeFn D} {mf mg pf pg}
    (hf : NormalizePremise f mf pf) (hg : NormalizePremise g mg pg)
    {a b e e' neg neg' r r'} (ha : pf a) (hb : pg b)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64)
    (lo' : -(2 ^ 64 : Int) ≤ e'.val) (hi' : e'.val ≤ 2 ^ 64)
    (equal : normalizationValue mf a e neg = normalizationValue mg b e' neg')
    (left : f a e neg = .ok r) (right : g b e' neg' = .ok r') : r = r' := by
  obtain ⟨lc, lw⟩ := hf.observed ha lo hi left
  obtain ⟨rc, rw⟩ := hg.observed hb lo' hi' right
  exact correct_result_unique (equal ▸ lc) rc lw rw

def workspaceMagnitude (input : WideNormalization) : Nat :=
  wordsValue (input.words.val.take input.used.val)

def WorkspaceDomain (input : WideNormalization) : Prop :=
  input.used.val ≤ 8 ∧
    (∀ last, (input.words.val.take input.used.val).getLast? = some last → last.val ≠ 0)

noncomputable abbrev normalizeWorkspace : NormalizeFn WideNormalization :=
  feelite_decnum.fixed_exact.normalized.normalize
    (feelite_decnum.fixed_exact.normalized.WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization
      feelite_decnum.ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer)

end Product

section StandardLibrary

abbrev FromU32Fn := U32 → Result I128
abbrev UnsignedAbsFn := I128 → Result U128
abbrev CarryingMulAddFn := U64 → U64 → U64 → U64 → Result (U64 × U64)
abbrev FirstMutFn := Slice U64 → Result (Option U64 × (Option U64 → Slice U64))
abbrev WordIter := core.slice.iter.Iter U64
abbrev RevWordIter := core.iter.adapters.rev.Rev WordIter
abbrev IterCmpFn := RevWordIter → RevWordIter → Result Ordering
abbrev MapOrFn := Option Usize → Result Usize
abbrev RPositionFn := WordIter → Result (Option Usize × WordIter)

def FromU32Premise (f : FromU32Fn) : Prop :=
  ∀ x, ∃ y, f x = .ok y ∧ y.val = (x.val : Int)

def UnsignedAbsPremise (f : UnsignedAbsFn) : Prop :=
  ∀ a, ∃ d, f a = .ok d ∧ d.val = a.val.natAbs

def CarryingMulAddPremise (f : CarryingMulAddFn) : Prop :=
  ∀ x factor carry, ∃ low high, f x factor carry 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = x.val * factor.val + carry.val

def firstMutModel : FirstMutFn := fun s =>
  .ok (s.val.head?, fun change => match change with
    | none => s
    | some x => s.setAtNat 0 x)

private def FirstMutAt (f : FirstMutFn) (s : Slice U64) : Prop :=
  ∃ write, f s = .ok (s.val.head?, write) ∧
    match s.val.head? with
    | none => write none = s
    | some _ => ∀ v, write (some v) = s.setAtNat 0 v

def FirstMutPremise (f : FirstMutFn) : Prop :=
  ∀ s, s.val.length ≤ 4 → FirstMutAt f s

def WorkspaceFirstMutPremise (f : FirstMutFn) : Prop :=
  ∀ s, FirstMutAt f s

def iterCmpModel : IterCmpFn := fun ⟨left⟩ ⟨right⟩ =>
  .ok (compare (wordsValue left.slice.val) (wordsValue right.slice.val))

def IterCmpPremise (f : IterCmpFn) : Prop :=
  ∀ (left right : WordIter), left.i = 0 → right.i = 0 →
    left.slice.val.length = 8 → right.slice.val.length = 8 →
    f ⟨left⟩ ⟨right⟩ = iterCmpModel ⟨left⟩ ⟨right⟩

def mapOrModel : MapOrFn
  | none => .ok 0#usize
  | some index => index + 1#usize

def MapOrPremise (f : MapOrFn) : Prop :=
  f none = .ok 0#usize ∧
    ∀ index, index.val < 8 → f (some index) = index + 1#usize

def rPositionModel : RPositionFn := fun it =>
  Feelite.SliceSearch.nonzeroFromBack it.slice.val.length it

def RPositionPremise (f : RPositionFn) : Prop :=
  ∀ it, it.i = 0 → (it.slice.val.length = 4 ∨ it.slice.val.length = 8) →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, f it = .ok (i, rest)

private def fromU32Model : FromU32Fn := fun x =>
  .ok (I128.ofIntCore x.val (by
    have hx := U32.lt_succ_max x
    change x.val < 4294967296 at hx
    change -(2 ^ 127 : Int) ≤ (x.val : Int) ∧ (x.val : Int) < 2 ^ 127
    omega))

private def unsignedAbsModel : UnsignedAbsFn := fun a =>
  .ok (U128.ofNatCore a.val.natAbs (by
    have ha := a.hBounds
    change -(2 ^ 127 : Int) ≤ a.val ∧ a.val < 2 ^ 127 at ha
    change a.val.natAbs < 2 ^ 128
    omega))

private theorem mulAddBound (x factor carry : U64) :
    x.val * factor.val + carry.val < radix * radix := by
  have hx := U64.lt_succ_max x
  have hf := U64.lt_succ_max factor
  have hc := U64.lt_succ_max carry
  change x.val < 18446744073709551616 at hx
  change factor.val < 18446744073709551616 at hf
  change carry.val < 18446744073709551616 at hc
  have hmul : x.val * factor.val ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  change x.val * factor.val + carry.val < 18446744073709551616 * 18446744073709551616
  omega

private def carryingMulAddModel : CarryingMulAddFn := fun x factor carry _ =>
  let n := x.val * factor.val + carry.val
  .ok (U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos),
    U64.ofNatCore (n / radix) ((Nat.div_lt_iff_lt_mul radix_pos).2 (mulAddBound x factor carry)))

private theorem carryingMulAddModel_satisfies : CarryingMulAddPremise carryingMulAddModel := by
  intro x factor carry
  refine ⟨_, _, rfl, ?_⟩
  let n := x.val * factor.val + carry.val
  change n % radix + n / radix * radix = n
  rw [Nat.mul_comm (_ / radix) radix, Nat.mod_add_div]

noncomputable def extractedIterCmp : IterCmpFn :=
  let revInst := feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
  feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default revInst
    (core.iter.traits.collect.IntoIterator.Blanket revInst)
    (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)

noncomputable def extractedMapOr : MapOrFn := fun index =>
  feelite_decnum.core.option.Option.map_or
    feelite_decnum.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
    index 0#usize ()

noncomputable def extractedRPosition : RPositionFn := fun it =>
  feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it ()

end StandardLibrary

private def encode256 (n : Nat) : feelite_decnum.Uint256 :=
  Array.make 4#usize (encodeWords 4 n) (encodeWords_length 4 n)

private theorem paddingModel_satisfies :
    DecimalPadding.RemovesZeros ExactDecimalArithmeticSpec.coefficientValue
      (DecimalPadding.model ExactDecimalArithmeticSpec.coefficientValue encode256) := by
  refine DecimalPadding.model_removesZeros _ _ ?_ (fun n fits => wordsValue_encode 4 n fits)
  intro a
  have bound := wordsValue_lt a.val
  rw [a.property] at bound
  exact bound

structure ContractsFor
    (fromU32 : FromU32Fn) (unsignedAbs : UnsignedAbsFn)
    (carryingMulAdd : CarryingMulAddFn) (firstMut : FirstMutFn)
    (iterCmp : IterCmpFn)
    (mapOr : MapOrFn) (rPosition : RPositionFn)
    (remove : DecimalPadding.RemoveFn) (combine : CombineFn) (mulActive : MulActiveFn)
    (normalizeWord : NormalizeFn U64) (normalizeDoubleWord : NormalizeFn U128)
    (normalizeWide : NormalizeFn WideNormalization) : Prop where
  fromU32Holds : FromU32Premise fromU32
  unsignedAbsHolds : UnsignedAbsPremise unsignedAbs
  carryingMulAddHolds : CarryingMulAddPremise carryingMulAdd
  firstMutHolds : WorkspaceFirstMutPremise firstMut
  iterCmpHolds : IterCmpPremise iterCmp
  mapOrHolds : MapOrPremise mapOr
  rPositionHolds : RPositionPremise rPosition
  padding : DecimalPadding.RemovesZeros ExactDecimalArithmeticSpec.coefficientValue remove
  combineHolds : CombinePremise combine
  mulActiveHolds : MulActivePremise mulActive
  normalizeWordHolds : NormalizePremise normalizeWord (fun n : U64 => n.val) (fun _ => True)
  normalizeDoubleWordHolds : NormalizePremise normalizeDoubleWord (fun n : U128 => n.val) (fun _ => True)
  normalizeWideHolds : NormalizePremise normalizeWide workspaceMagnitude WorkspaceDomain

abbrev Contracts := ContractsFor
  feelite_decnum.I128.Insts.CoreConvertFromU32.from
  feelite_decnum.core.num.I128.unsigned_abs
  feelite_decnum.core.num.U64.carrying_mul_add
  feelite_decnum.core.slice.Slice.first_mut
  extractedIterCmp
  extractedMapOr
  extractedRPosition
  feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
  feelite_decnum.radix_carry.combine_equal_width
  feelite_decnum.fixed_exact.normalized.mul_active
  feelite_decnum.U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
  feelite_decnum.U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
  normalizeWorkspace

private noncomputable def selected (q : ℚ) : ArithmeticResult := by
  classical
  exact if h : FitsStorage q then .Ok (Classical.choose (canonical_exists h))
    else .Err .Unrepresentable

private theorem selected_correct (q : ℚ) : Correct q (selected q) := by
  classical
  unfold selected
  split
  · exact Classical.choose_spec (canonical_exists ‹FitsStorage q›)
  · exact ⟨‹¬ FitsStorage q›, trivial⟩

private def chooseWidth (d : feelite_decnum.fixed_exact.normalized.FixedExactDecimal) :
    feelite_decnum.fixed_exact.normalized.ExactDecimal :=
  if h : coefficientValue d.coefficient < 2 ^ 128 then
    .Narrow ⟨U128.ofNatCore _ h, d.exponent, d.negative⟩
  else .Wide d

private theorem chooseWidth_view (d : feelite_decnum.fixed_exact.normalized.FixedExactDecimal) :
    toFixed (chooseWidth d) = d := by
  unfold chooseWidth
  split
  · have coef : (toFixed (.Narrow ⟨U128.ofNatCore _ ‹_›, d.exponent, d.negative⟩)).coefficient = d.coefficient := by
      apply ExactDecimalArithmeticCanonical.Words.coefficientValue_injective
      rw [narrowValue, U128.ofNatCore_val_eq]
    cases d
    simp only [toFixed] at coef ⊢
    congr
  · rfl

private noncomputable def normalizeModel {C : Type} (magnitude : C → Nat) : NormalizeFn C :=
  fun c e negative =>
    .ok (match selected (normalizationValue magnitude c e negative) with
      | .Ok d => .Ok (chooseWidth d)
      | .Err err => .Err err)

private theorem normalizeModel_satisfies {C : Type} (magnitude : C → Nat) (input : C → Prop) :
    NormalizePremise (normalizeModel magnitude) magnitude input := by
  constructor
  · intro c e negative _ _ _
    refine ⟨_, rfl, ?_⟩
    have h := selected_correct (normalizationValue magnitude c e negative)
    generalize selected (normalizationValue magnitude c e negative) = r at h ⊢
    cases r with
    | Ok d => simpa only [resultView, chooseWidth_view] using h
    | Err e => exact h
  · intro c e negative r _ _ _ run
    unfold normalizeModel at run
    have eq := Result.ok_injective run
    rw [← eq]
    split
    · unfold chooseWidth
      split
      · trivial
      · exact Nat.le_of_not_gt ‹_›
    · trivial

def JointSatisfiability : Prop :=
    ∃ (fromU32 : FromU32Fn) (unsignedAbs : UnsignedAbsFn)
      (carryingMulAdd : CarryingMulAddFn) (firstMut : FirstMutFn)
      (iterCmp : IterCmpFn)
      (mapOr : MapOrFn) (rPosition : RPositionFn)
      (remove : DecimalPadding.RemoveFn) (combine : CombineFn) (mulActive : MulActiveFn)
      (normalizeWord : NormalizeFn U64) (normalizeDoubleWord : NormalizeFn U128)
      (normalizeWide : NormalizeFn WideNormalization),
      ContractsFor fromU32 unsignedAbs carryingMulAdd firstMut
        iterCmp mapOr rPosition remove combine mulActive normalizeWord normalizeDoubleWord normalizeWide

theorem premisesJointlySatisfiable : JointSatisfiability :=
  ⟨fromU32Model, unsignedAbsModel, carryingMulAddModel,
    firstMutModel, iterCmpModel, mapOrModel, rPositionModel,
    DecimalPadding.model ExactDecimalArithmeticSpec.coefficientValue encode256, combineModel, mulActiveModel,
    normalizeModel (fun n : U64 => n.val), normalizeModel (fun n : U128 => n.val), normalizeModel workspaceMagnitude,
    ⟨fun _ => ⟨_, rfl, I128.ofInt_val_eq _⟩,
      fun _ => ⟨_, rfl, U128.ofNatCore_val_eq _⟩,
      carryingMulAddModel_satisfies, fun _ => ⟨_, rfl, by split <;> intros <;> rfl⟩,
      fun _ _ _ _ _ _ => rfl, ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ rest h => ⟨rest, h⟩,
      paddingModel_satisfies, combineModel_satisfies, mulActiveModel_satisfies,
      normalizeModel_satisfies _ _, normalizeModel_satisfies _ _, normalizeModel_satisfies _ _⟩⟩

#print axioms premisesJointlySatisfiable

end Feelite.ExactDecimalArithmeticPremises
