import QuantizeProbe
import SliceSearch

namespace Feelite.DecimalQuantizationProof

def DiscardSummary (original gap lower top : Nat) (below : Bool) : Prop :=
  ∃ low, original = (lower * 10 + top) * 10 ^ (gap - 1) + low ∧ top < 10 ∧
    low < 10 ^ (gap - 1) ∧ below = decide (low ≠ 0)

end Feelite.DecimalQuantizationProof

namespace Feelite.DecimalQuantizationPremises

open Aeneas Aeneas.Std

section StandardLibrary

abbrev MapOrFn := Option Usize → Result Usize
abbrev WordIter := core.slice.iter.Iter U64
abbrev RPositionFn := WordIter → Result (Option Usize × WordIter)

def MapOrPremise (f : MapOrFn) : Prop :=
  f none = .ok 0#usize ∧
    ∀ index : Usize, index.val < 4 → f (some index) = index + 1#usize

private def mapOrModel : MapOrFn
  | none => .ok 0#usize
  | some index => index + 1#usize

def rPositionModel (it : WordIter) : Result (Option Usize × WordIter) :=
  Feelite.SliceSearch.nonzeroFromBack it.slice.val.length it

def RPositionPremise (f : RPositionFn) : Prop :=
  ∀ it, it.i = 0 → 1 ≤ it.slice.val.length → it.slice.val.length ≤ 4 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, f it = .ok (i, rest)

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

section Product

abbrev DivWordFn := Slice U64 → U64 → Result (U64 × Slice U64)

def radix : Nat := 2 ^ 64

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

def DivWordPremise (f : DivWordFn) : Prop :=
  ∀ words divisor, 1 ≤ words.val.length → words.val.length ≤ 4 →
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 19 ∧ divisor.val = 10 ^ k) → ∃ remainder quotient,
    f words divisor = .ok (remainder, quotient) ∧
    quotient.val.length = words.val.length ∧
    wordsValue words.val = wordsValue quotient.val * divisor.val + remainder.val ∧
    remainder.val < divisor.val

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

private theorem wordsValue_lt (words : List U64) : wordsValue words < radix ^ words.length := by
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

private def divWordModel : DivWordFn := fun words divisor =>
  if positive : 0 < divisor.val then
    let n := wordsValue words.val
    let quotient := encodeWords words.val.length (n / divisor.val)
    let remainder := U64.ofNatCore (n % divisor.val)
      (Nat.lt_trans (Nat.mod_lt _ positive) (U64.lt_succ_max divisor))
    .ok (remainder, Slice.from quotient (by
      rw [encodeWords_length]
      exact words.property))
  else .fail .divisionByZero

private theorem divWordModel_satisfies : DivWordPremise divWordModel := by
  intro words divisor _ _ ⟨k, _, _, power⟩
  have positive : 0 < divisor.val := power ▸ Nat.pow_pos (by decide)
  rw [divWordModel, dite_eq_left positive]
  refine ⟨_, _, rfl, ?_, ?_, Nat.mod_lt _ positive⟩
  · rw [Slice.from_val, encodeWords_length]
  · rw [Slice.from_val, wordsValue_encode]
    · let n := wordsValue words.val
      change n = n / divisor.val * divisor.val + n % divisor.val
      rw [Nat.mul_comm (_ / divisor.val), Nat.add_comm, Nat.mod_add_div]
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (wordsValue_lt words.val)

end Product

def AddOnePremise (value : C → Nat) (modulus : Nat)
    (addOne : C → Result (C × Bool)) : Prop :=
  ∀ c, value c ≤ (modulus - 1) / 10 →
    ∃ sum carry, addOne c = .ok (sum, carry) ∧
      value sum = (value c + 1) % modulus ∧ carry = decide (modulus ≤ value c + 1)

def StripPaddingPremise (value : C → Nat) (maxZeros : Nat)
    (strip : C → U64 → Result (C × U32)) : Prop :=
  ∀ c limit, ∃ reduced removed, strip c limit = .ok (reduced, removed) ∧
    removed.val ≤ limit.val ∧ removed.val ≤ maxZeros ∧
    value c = value reduced * 10 ^ removed.val ∧
    (value c = 0 → removed.val = 0) ∧
    (value c ≠ 0 → removed.val < limit.val → value reduced % 10 ≠ 0)

open Aeneas.Std feelite_decnum in
def DiscardPremise (value : C → Nat) (discard : C → U128 → Result (C × decimal_discard.Discard)) :
    Prop :=
  ∀ c places, 1 ≤ places.val → value c ≠ 0 →
    ∃ retained discarded top below, discard c places = .ok (retained, discarded) ∧
      discarded.top = .ok top ∧ discarded.below_top = .ok below ∧
      DecimalQuantizationProof.DiscardSummary (value c) places.val (value retained) top.val below

abbrev StripPaddingFn (C : Type) := C → U64 → Result (C × U32)

def FromU32Premise (f : U32 → Result I64) : Prop :=
  ∀ x, ∃ e, f x = .ok e ∧ e.val = (x.val : Int)

def U32ToI128Contract (f : U32 → Result I128) : Prop :=
  ∀ x, ∃ e, f x = .ok e ∧ e.val = (x.val : Int)

def U64ToI128Contract (f : U64 → Result I128) : Prop :=
  ∀ x, ∃ e, f x = .ok e ∧ e.val = (x.val : Int)

def TrailingZerosContract (f : U64 → Result U32) : Prop :=
  ∀ w : U64, ∃ n : U32, f w = .ok n ∧
    n.val ≤ 64 ∧ ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ n.val

open feelite_decnum in
structure Operations where
  mapOr : MapOrFn
  rPosition : RPositionFn
  divWord : DivWordFn
  fromU32 : U32 → Result I64
  discard64 : U64 → U128 → Result (U64 × decimal_discard.Discard)
  discard128 : U128 → U128 → Result (U128 × decimal_discard.Discard)
  addOne64 : U64 → Result (U64 × Bool)
  addOne128 : U128 → Result (U128 × Bool)
  addOne256 : Uint256 → Result (Uint256 × Bool)
  stripPadding64 : StripPaddingFn U64
  stripPadding128 : StripPaddingFn U128
  stripPadding256 : StripPaddingFn Uint256

structure ContractsFor (ops : Operations) : Prop where
  mapOrHolds : MapOrPremise ops.mapOr
  rPositionHolds : RPositionPremise ops.rPosition
  divWordHolds : DivWordPremise ops.divWord
  fromU32Holds : FromU32Premise ops.fromU32
  discard64 : DiscardPremise (fun c => c.val) ops.discard64
  discard128 : DiscardPremise (fun c => c.val) ops.discard128
  addOne64 : AddOnePremise (fun c => c.val) radix ops.addOne64
  addOne128 : AddOnePremise (fun c => c.val) (radix ^ 2) ops.addOne128
  addOne256 : AddOnePremise (fun c => wordsValue c.val) (radix ^ 4) ops.addOne256
  stripPadding64 : StripPaddingPremise (fun c => c.val) 19 ops.stripPadding64
  stripPadding128 : StripPaddingPremise (fun c => c.val) 38 ops.stripPadding128
  stripPadding256 : StripPaddingPremise (fun c => wordsValue c.val) 77 ops.stripPadding256

open feelite_decnum in
noncomputable abbrev extractedOperations : Operations where
  mapOr := extractedMapOr
  rPosition := extractedRPosition
  divWord := div_word.div_word_in_place
  fromU32 := I64.Insts.CoreConvertFromU32.from
  discard64 := U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
  discard128 := U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
  addOne64 := U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
  addOne128 := U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
  addOne256 := Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
  stripPadding64 := U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  stripPadding128 := U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  stripPadding256 := Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding

abbrev Contracts := ContractsFor extractedOperations

end Feelite.DecimalQuantizationPremises
