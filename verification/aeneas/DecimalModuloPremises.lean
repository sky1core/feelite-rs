import DecimalModuloSpec
import SliceSearch
import DecimalPadding
import Mathlib.Data.Finset.Max

namespace Feelite.DecimalModuloPremises

open Aeneas Aeneas.Std

open feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)

def radix : Nat := 2 ^ 64

section Product

abbrev CombineFn := Slice U64 → Slice U64 → Bool → Result (Bool × Slice U64)
abbrev MulActiveFn := Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

private theorem radix_pos : 0 < radix := by decide

private def encodeWords : Nat → Nat → List U64
  | 0, _ => []
  | length + 1, n =>
    U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos) :: encodeWords length (n / radix)

private theorem encodeWords_length (length n : Nat) : (encodeWords length n).length = length := by
  induction length generalizing n with
  | zero => rfl
  | succ length ih => simp [encodeWords, ih]

private theorem wordsValue_encode (length n : Nat) (bound : n < radix ^ length) :
    wordsValue (encodeWords length n) = n := by
  induction length generalizing n with
  | zero =>
    simp at bound
    change 0 = n
    omega
  | succ length ih =>
    have hq : n / radix < radix ^ length :=
      (Nat.div_lt_iff_lt_mul radix_pos).2 (by simpa [pow_succ] using bound)
    change n % radix + radix * wordsValue (encodeWords length (n / radix)) = n
    rw [ih _ hq, Nat.mod_add_div]

theorem wordsValue_lt (words : List U64) : wordsValue words < radix ^ words.length := by
  induction words with
  | nil => decide
  | cons word words ih =>
    rw [List.length_cons, pow_succ, Nat.mul_comm (radix ^ words.length)]
    change word.val + radix * wordsValue words < radix * radix ^ words.length
    have wordFits : word.val < radix := U64.lt_succ_max word
    calc
      _ < radix + radix * wordsValue words := Nat.add_lt_add_right wordFits _
      _ = radix * (wordsValue words + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

def CombinePremise (f : CombineFn) : Prop :=
  ∀ left right, left.val.length = 4 → right.val.length = 4 →
    let a := wordsValue left.val
    let b := wordsValue right.val
    ∃ borrow low, f left right true = .ok (borrow, low) ∧
      low.val.length = 4 ∧
      wordsValue low.val = (((a : Int) - b) % (radix ^ 4 : Nat)).toNat ∧
      borrow = decide (a < b)

def ActivePrefix (words : Slice U64) : Prop :=
  words.val.length ≤ 4 ∧ ∀ last, words.val.getLast? = some last → last.val ≠ 0

def MulActivePremise (f : MulActiveFn) : Prop :=
  ∀ left right out, ActivePrefix left → ActivePrefix right →
    out.val = List.replicate 8 0#u64 →
    ∃ product, f left right out = .ok product ∧ product.val.length = 8 ∧
      wordsValue product.val = wordsValue left.val * wordsValue right.val

private def combineModel : CombineFn := fun left right _ =>
  let a := wordsValue left.val
  let b := wordsValue right.val
  let modulus := radix ^ left.val.length
  let n := (((a : Int) - b) % modulus).toNat
  let low := encodeWords left.val.length n
  .ok (decide (a < b), Slice.from low (by rw [encodeWords_length]; exact left.property))

private theorem combineModel_satisfies : CombinePremise combineModel := by
  intro left right hl _
  refine ⟨_, _, rfl, ?_, ?_, rfl⟩
  · rw [Slice.from_val, encodeWords_length, hl]
  · have pos : (0 : Int) < (radix ^ 4 : Nat) := by decide
    have h := Int.emod_lt_of_pos ((wordsValue left.val : Int) - wordsValue right.val) pos
    rw [Slice.from_val, hl, wordsValue_encode]
    omega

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

end Product

section StandardLibrary

abbrev FromU32Fn := U32 → Result I64
abbrev AbsDiffFn := I64 → I64 → Result U64
abbrev I128ToI64Fn := I128 → Result (core.result.Result I64 Unit)
abbrev CarryingMulAddFn := U64 → U64 → U64 → U64 → Result (U64 × U64)
abbrev FirstMutFn := Slice U64 → Result (Option U64 × (Option U64 → Slice U64))
abbrev WordIter := core.slice.iter.Iter U64
abbrev RevWordIter := core.iter.adapters.rev.Rev WordIter
abbrev RefCmpFn := U64 → U64 → Result Ordering
abbrev IterCmpFn := RevWordIter → RevWordIter → Result Ordering
abbrev MapOrFn := Option Usize → Result Usize
abbrev RPositionFn := WordIter → Result (Option Usize × WordIter)

def FromU32Premise (f : FromU32Fn) : Prop :=
  ∀ x, ∃ y, f x = .ok y ∧ y.val = (x.val : Int)

def AbsDiffPremise (f : AbsDiffFn) : Prop :=
  ∀ a b, ∃ d, f a b = .ok d ∧ d.val = (a.val - b.val).natAbs

def FitsI64 (e : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ e ∧ e < 2 ^ 63

abbrev NormalizeFn (C : Type) := C → I128 → Bool → Result (core.result.Result ExactDecimal FixedExactError)

def normalizationValue (magnitude : Nat) (e : I128) (negative : Bool) : ℚ :=
  DecimalModuloSpec.decimalValue (if negative then -(magnitude : Int) else magnitude) e.val

def Storable (q : ℚ) : Prop :=
  ∃ c e : Int, c.natAbs < 2 ^ 256 ∧ FitsI64 e ∧ DecimalModuloSpec.decimalValue c e = q

def NormalizationObservation (q : ℚ) : core.result.Result ExactDecimal FixedExactError → Prop
  | .Ok d => DecimalModuloSpec.exactValue (DecimalModuloSpec.toFixed d) = q
  | .Err .Unrepresentable => ¬ Storable q

def WidthCanonical : core.result.Result ExactDecimal FixedExactError → Prop
  | .Ok (.Wide d) => 2 ^ 128 ≤ DecimalModuloSpec.coefficientValue d.coefficient
  | _ => True

def NormalizePremise (magnitude : C → Nat) (f : NormalizeFn C) : Prop :=
  ∀ c e neg, FitsI64 e.val →
    ∃ r, f c e neg = .ok r ∧
      NormalizationObservation (normalizationValue (magnitude c) e neg) r ∧ WidthCanonical r

def I128ToI64Contract (f : I128ToI64Fn) : Prop :=
  ∀ e : I128,
    (FitsI64 e.val →
      ∃ x, f e = .ok (.Ok x) ∧ x.val = e.val) ∧
    (¬ FitsI64 e.val →
      ∃ err, f e = .ok (.Err err))

private def i128ToI64Model : I128ToI64Fn := fun e =>
  if h : -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63 then
    .ok (.Ok (I64.ofIntCore e.val h))
  else .ok (.Err ())

private theorem i128ToI64Model_satisfies : I128ToI64Contract i128ToI64Model := by
  intro e
  constructor
  · intro fits
    exact ⟨_, dite_eq_left fits,
      I64.ofInt_val_eq _⟩
  · intro refuses
    exact ⟨(), dite_eq_right refuses⟩

def bitWidth (n : Nat) : Nat :=
  if n = 0 then 0 else n.log2 + 1

def CarryingMulAddPremise (f : CarryingMulAddFn) : Prop :=
  ∀ x factor carry, ∃ low high, f x factor carry 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = x.val * factor.val + carry.val

def firstMutModel : FirstMutFn := fun s =>
  .ok (s.val.head?, fun change => match change with
    | none => s
    | some x => s.setAtNat 0 x)

def FirstMutPremise (f : FirstMutFn) : Prop :=
  ∀ s, s.val.length ≤ 1 → ∃ write, f s = .ok (s.val.head?, write) ∧
    match s.val.head? with
    | none => write none = s
    | some _ => ∀ v, write (some v) = s.setAtNat 0 v

def RefCmpPremise (f : RefCmpFn) : Prop :=
  ∀ a b, f a b = core.cmp.OrdU64.cmp a b

def iterCmpModel : IterCmpFn := fun ⟨left⟩ ⟨right⟩ =>
  .ok (compare (wordsValue left.slice.val) (wordsValue right.slice.val))

def IterCmpPremise (f : IterCmpFn) : Prop :=
  ∀ (left right : WordIter), left.i = 0 → right.i = 0 →
    left.slice.val.length = 4 → right.slice.val.length = 4 →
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
  ∀ it, it.i = 0 → it.slice.val.length ≤ 8 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, f it = .ok (i, rest)

private def fromU32Model : FromU32Fn := fun x =>
  .ok (I64.ofIntCore x.val (by
    have hx := U32.lt_succ_max x
    change x.val < 4294967296 at hx
    change (-9223372036854775808 : Int) ≤ (x.val : Int) ∧ (x.val : Int) < 9223372036854775808
    omega))

private def absDiffModel : AbsDiffFn := fun a b =>
  .ok (U64.ofNatCore (a.val - b.val).natAbs (by
    have ha := a.hBounds
    have hb := b.hBounds
    change -9223372036854775808 ≤ a.val ∧ a.val < 9223372036854775808 at ha
    change -9223372036854775808 ≤ b.val ∧ b.val < 9223372036854775808 at hb
    change (a.val - b.val).natAbs < 18446744073709551616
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

theorem narrow_value (n : feelite_decnum.fixed_exact.normalized.NarrowDecimal) :
    DecimalModuloSpec.coefficientValue (DecimalModuloSpec.toFixed (.Narrow n)).coefficient = n.coefficient.val := by
  have hn : n.coefficient.val < radix ^ 2 := U128.lt_succ_max _
  have hd := (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).2
    (show n.coefficient.val < radix * radix by simpa [pow_two] using hn)
  have hm := Nat.mod_lt n.coefficient.val (by decide : 0 < radix)
  unfold DecimalModuloSpec.toFixed DecimalModuloSpec.coefficientValue
  change n.coefficient.val % radix % radix + radix * (n.coefficient.val / radix % radix) =
    n.coefficient.val
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hd, Nat.mod_add_div]

private def normalizationModel {C : Type} (coefficient : C → U128) : NormalizeFn C := fun c e negative =>
  if h : -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63 then
    .ok (.Ok (.Narrow ⟨coefficient c, I64.ofIntCore e.val h, negative⟩))
  else
    .ok (.Err .Unrepresentable)

private theorem normalizationModel_satisfies {C : Type} (coefficient : C → U128) :
    NormalizePremise (fun c => (coefficient c).val) (normalizationModel coefficient) := by
  intro c e negative fits
  refine ⟨.Ok (.Narrow ⟨coefficient c, I64.ofIntCore e.val fits, negative⟩), dite_eq_left fits, ?_, trivial⟩
  simp only [NormalizationObservation, DecimalModuloSpec.exactValue, normalizationValue, narrow_value]
  change DecimalModuloSpec.decimalValue (if negative then -((coefficient c).val : Int) else (coefficient c).val)
    (I64.ofIntCore e.val fits).val = _
  exact congrArg (DecimalModuloSpec.decimalValue _) (I64.ofInt_val_eq fits)

private theorem paddingModel_satisfies :
    DecimalPadding.RemovesZeros DecimalModuloSpec.coefficientValue
      (DecimalPadding.model DecimalModuloSpec.coefficientValue encode256) := by
  refine DecimalPadding.model_removesZeros _ _ ?_ (fun n fits => wordsValue_encode 4 n fits)
  intro a
  have bound := wordsValue_lt a.val
  rw [a.property] at bound
  exact bound

abbrev TrailingZerosFn := U64 → Result U32

def TrailingZerosContract (f : TrailingZerosFn) : Prop :=
  ∀ w : U64, ∃ n : U32, f w = .ok n ∧
    n.val ≤ 64 ∧ ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ n.val

private def powersDividing (w : U64) : Finset Nat :=
  (Finset.range 65).filter (fun k => 2 ^ k ∣ w.val)

private theorem powersNonempty (w : U64) : (powersDividing w).Nonempty :=
  ⟨0, by simp [powersDividing]⟩

private def trailingNat (w : U64) : Nat := (powersDividing w).max' (powersNonempty w)

private theorem trailing_mem (w : U64) : trailingNat w ≤ 64 ∧ 2 ^ trailingNat w ∣ w.val := by
  have h := Finset.max'_mem _ (powersNonempty w)
  simpa [powersDividing, trailingNat, Nat.lt_succ_iff] using h

private def trailingModel (w : U64) : U32 :=
  U32.ofNatCore (trailingNat w) (by have h := (trailing_mem w).1; scalar_tac)

private theorem trailing_correct (w : U64) : (trailingModel w).val ≤ 64 ∧
    ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ (trailingModel w).val := by
  simp only [trailingModel]
  refine ⟨(trailing_mem w).1, ?_⟩
  intro k hk
  constructor
  · intro hd
    have h : k ∈ powersDividing w := by simp [powersDividing, Nat.lt_succ_iff, hk, hd]
    exact Finset.le_max' _ _ h
  · intro he
    exact dvd_trans (pow_dvd_pow (2 : Nat) he) (trailing_mem w).2

structure ContractsFor
    (fromU32 : FromU32Fn) (widenU32 : U32 → Result I128) (absDiff : AbsDiffFn) (toI64 : I128ToI64Fn)
    (carryingMulAdd : CarryingMulAddFn) (firstMut : FirstMutFn)
    (refCmp : RefCmpFn) (iterCmp : IterCmpFn)
    (mapOr : MapOrFn) (rPosition : RPositionFn)
    (remove : DecimalPadding.RemoveFn) (combine : CombineFn) (mulActive : MulActiveFn)
    (normalize64 : NormalizeFn U64) (normalize128 : NormalizeFn U128)
    (trailingZeros : TrailingZerosFn) : Prop where
  fromU32Holds : FromU32Premise fromU32
  widenU32Holds : ∀ x, ∃ y, widenU32 x = .ok y ∧ y.val = (x.val : Int)
  absDiffHolds : AbsDiffPremise absDiff
  toI64Holds : I128ToI64Contract toI64
  carryingMulAddHolds : CarryingMulAddPremise carryingMulAdd
  firstMutHolds : FirstMutPremise firstMut
  refCmpHolds : RefCmpPremise refCmp
  iterCmpHolds : IterCmpPremise iterCmp
  mapOrHolds : MapOrPremise mapOr
  rPositionHolds : RPositionPremise rPosition
  padding : DecimalPadding.RemovesZeros DecimalModuloSpec.coefficientValue remove
  combineHolds : CombinePremise combine
  mulActiveHolds : MulActivePremise mulActive
  normalize64Holds : NormalizePremise (fun n => n.val) normalize64
  normalize128Holds : NormalizePremise (fun n => n.val) normalize128
  trailingZerosHolds : TrailingZerosContract trailingZeros

abbrev Contracts := ContractsFor
  feelite_decnum.I64.Insts.CoreConvertFromU32.from
  feelite_decnum.I128.Insts.CoreConvertFromU32.from
  feelite_decnum.core.num.I64.abs_diff
  feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  feelite_decnum.core.num.U64.carrying_mul_add
  feelite_decnum.core.slice.Slice.first_mut
  (feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
  extractedIterCmp
  extractedMapOr
  extractedRPosition
  feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
  feelite_decnum.radix_carry.combine_equal_width
  feelite_decnum.fixed_exact.normalized.mul_active
  (feelite_decnum.fixed_exact.normalized.normalize
    feelite_decnum.U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization)
  (feelite_decnum.fixed_exact.normalized.normalize
    feelite_decnum.U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization)
  feelite_decnum.core.num.U64.trailing_zeros

theorem premisesJointlySatisfiable :
    ∃ (fromU32 : FromU32Fn) (widenU32 : U32 → Result I128) (absDiff : AbsDiffFn) (toI64 : I128ToI64Fn)
      (carryingMulAdd : CarryingMulAddFn) (firstMut : FirstMutFn)
      (refCmp : RefCmpFn) (iterCmp : IterCmpFn)
      (mapOr : MapOrFn) (rPosition : RPositionFn)
      (remove : DecimalPadding.RemoveFn) (combine : CombineFn) (mulActive : MulActiveFn)
      (normalize64 : NormalizeFn U64) (normalize128 : NormalizeFn U128)
      (trailingZeros : TrailingZerosFn),
      ContractsFor fromU32 widenU32 absDiff toI64 carryingMulAdd firstMut
        refCmp iterCmp mapOr rPosition remove combine mulActive normalize64 normalize128 trailingZeros :=
  ⟨fromU32Model, fun x => .ok (UScalar.hcast .I128 x), absDiffModel, i128ToI64Model, carryingMulAddModel,
    firstMutModel, core.cmp.OrdU64.cmp, iterCmpModel, mapOrModel, rPositionModel,
    DecimalPadding.model DecimalModuloSpec.coefficientValue encode256, combineModel, mulActiveModel,
    normalizationModel core.convert.num.FromU128U64.from, normalizationModel id,
    (fun w => .ok (trailingModel w)),
    ⟨fun _ => ⟨_, rfl, I64.ofInt_val_eq _⟩,
      fun x => ⟨_, rfl, by
        rw [UScalar.hcast_val_eq]
        have h := U32.lt_succ_max x
        change Int.bmod (x.val : Int) (2 ^ 128) = _
        exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)⟩,
      fun _ _ => ⟨_, rfl, U64.ofNatCore_val_eq _⟩,
      i128ToI64Model_satisfies,
      carryingMulAddModel_satisfies, fun _ _ => ⟨_, rfl, by split <;> intros <;> rfl⟩, fun _ _ => rfl,
      fun _ _ _ _ _ _ => rfl, ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ rest h => ⟨rest, h⟩,
      paddingModel_satisfies, combineModel_satisfies, mulActiveModel_satisfies,
      normalizationModel_satisfies core.convert.num.FromU128U64.from,
      normalizationModel_satisfies id,
      fun w => ⟨trailingModel w, rfl, trailing_correct w⟩⟩⟩

#print axioms premisesJointlySatisfiable

end Feelite.DecimalModuloPremises
