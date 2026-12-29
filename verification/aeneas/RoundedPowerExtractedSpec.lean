import PowerStageProbe
import BoundIncrementSpec
import PowerPrefixMultiplyMath
import RoundedPowerStage
import RoundedPowerReciprocal
import RoundedPowerMultiplySpec
import RoundedPowerWords

/-!
The statement that the extracted body of `rounded_power::rounded_integer_power` returns what
the exact power requires of one stage.

`PowerStageProbe` is the extraction after `link-power-stage.py`, which gives the two closure
instances and `convert_bracket` the result shapes that their callers read; no check relates
those replacements to the Rust source.

The extraction leaves eight functions of the product without a body. `Contracts` states a
premise for each of them; no theorem here establishes a premise. For four functions the premise
is what the function is required to do. For `Bound::multiply_assign`, `Bound::quantize`,
`reciprocal_endpoint` and `convert_bracket` it is agreement with a control flow written by
hand, `RoundedPowerMultiplySpec.multiplyAssign`, `quantizeModel`, `reciprocalModel` and
`convertModel`; the agreement with the Rust functions is not proved. `quantizeModel` and
`reciprocalModel` call `Bound::prefix` of this extraction, `quantizeModel` also
`Bound::overflow`, and, for the 256-bit coefficient, the comparison of digits and the rounding
decision, functions of the extraction in `DivisionProbe` and `RoundedPowerCallees`;
`WordPremises` and `CoreOrder` state the premises on those. No model satisfies `Contracts`,
`WordPremises` and `CoreOrder` together. Nothing is stated about the contents of the workspace that the function
returns.
-/

namespace Feelite.RoundedPowerExtracted

open Aeneas Aeneas.Std Result
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint RoundedPower)
open Feelite.RoundedPowerArithmetic Feelite.RoundedPowerSpec
open Feelite.RoundedPowerBracket (Endpoint multiply width)
open Feelite.RoundedPowerStage (Report stage)
open Feelite.RoundedPowerQuantize (quantized)
open Feelite.RoundedPowerReciprocal (reciprocated)

/-- The natural number of little-endian 64-bit words. -/
def limbs (words : List U64) : ℕ := words.foldr (fun word rest => word.val + 2 ^ 64 * rest) 0

/-- The value of a 256-bit coefficient with a decimal exponent. -/
def fixedValue (c : Uint256) (x : I64) : ℚ := endpointValue (limbs c.val) x.val

/-- The active digits of a bound are a positive decimal coefficient, least significant digit
first, and the bound has the coefficient and exponent of the endpoint. -/
structure Denotes (b : Bound) (e : Endpoint) : Prop where
  range : 0 < b.len.val ∧ b.len.val ≤ b.digits.val.length
  positive : PowerPrefixMultiplySpec.Positive (BoundIncrementSpec.active b.digits b.len.val)
  coefficient : PowerPrefixMultiplySpec.value (BoundIncrementSpec.active b.digits b.len.val) = e.coefficient
  exponent : b.exp.val = e.exponent

/-- A rounded endpoint holds the coefficient and exponent, or is an overflow. -/
def Image : RoundedEndpoint → Option (ℕ × ℤ) → Prop
  | .Value c x, some r => limbs c.val = r.1 ∧ x.val = r.2
  | .Overflow, none => True
  | _, _ => False

structure MultiplyInputs (self : Bound) (rhs : Option Bound) (ring : Slice U8) (a b : Endpoint) :
    Prop where
  left : Denotes self a
  right : Denotes (rhs.getD self) b
  precision : 0 < ring.val.length ∧ ring.val.length ≤ self.digits.val.length
  position : self.len.val + (rhs.getD self).len.val ≤ Usize.max
  diagonal : 90 * min self.len.val (rhs.getD self).len.val ≤ U64.max
  exponent : I128.min ≤ a.exponent + b.exponent ∧
    a.exponent + b.exponent + (self.len.val + (rhs.getD self).len.val) < I128.max

/-- `convert_bracket`: the image of the first bound, the same image again when both bounds
have equal exponents and equal active digits, the image of the second bound otherwise, and
`rounded_bracket` of the two. -/
noncomputable def convertModel {T0 : Type} (inst : core.ops.function.FnMut T0 Bound RoundedEndpoint)
    (lo hi : Bound) (image : T0) : Result (RoundedPower × T0) := do
  let (lower, image1) ← inst.call_mut image lo
  let same ←
    if lo.exp = hi.exp then do
      let p ← Bound.prefix lo
      let q ← Bound.prefix hi
      ok (decide (p.val = q.val))
    else ok false
  if same then do
    let rp ← rounded_power.rounded_bracket lower lower
    ok (rp, image1)
  else do
    let (upper, image2) ← inst.call_mut image1 hi
    let rp ← rounded_power.rounded_bracket lower upper
    ok (rp, image2)

/-- `for &digit in digits.iter().rev() { coeff = append_bounded(coeff, digit) }`, on the digits
in the order of the iteration. -/
noncomputable def appendAll (coeff : Uint256) : List U8 → Result Uint256
  | [] => ok coeff
  | digit :: rest => do
    let next ← feelite_decnum.rounded_power.append_bounded coeff digit
    appendAll next rest

/-- `Bound::quantize`, written by hand. The functions it calls are the extracted ones:
`Bound::overflow`, `Bound::prefix`, `ZERO`, `append_bounded`, `Uint256::add_with_status`,
`Uint256::cmp_mag` and `half_even_increment`. The expressions of its body are written by
hand: the control flow, the ranges `digits[dropped..]` and `digits[..dropped - 1]` as `drop`
and `take`, the reversed iteration as `appendAll` over the reversed list, the test of the
lower digits by `Iterator::any` and its closure as `List.any`, and `Uint256([1, 0, 0, 0])`
as `RoundedPowerWords.one`. -/
noncomputable def quantizeModel (b : Bound) (quantum : I64) (limit : Uint256) :
    Result RoundedEndpoint := do
  let over ← Bound.overflow b
  if over then ok RoundedEndpoint.Overflow
  else do
    let shift ← b.exp - IScalar.cast .I128 quantum
    let digits ← Bound.prefix b
    if shift ≥ 0#i128 then do
      let coeff ← appendAll feelite_decnum.rounded_power.ZERO digits.val.reverse
      ok (RoundedEndpoint.Value coeff (IScalar.cast .I64 b.exp))
    else do
      let dropped ← -. shift
      if dropped > UScalar.hcast .I128 b.len then ok (RoundedEndpoint.Value feelite_decnum.rounded_power.ZERO quantum)
      else do
        let cut := IScalar.hcast .Usize dropped
        let coeff ← appendAll feelite_decnum.rounded_power.ZERO (digits.val.drop cut.val).reverse
        let below ← cut - 1#usize
        let half ← Slice.index_usize b.digits below
        let word ← Array.index_usize coeff 0#usize
        let odd := (word &&& 1#u64) != 0#u64
        let atHalf := decide (half = 5#u8)
        let above := decide (half > 5#u8) ||
          (atHalf && !odd && (digits.val.take below.val).any fun d => d != 0#u8)
        let bump ← feelite_decnum.round.half_even_increment above atHalf odd
        let rounded ← if bump then do
            let (sum, _) ← feelite_decnum.Uint256.add_with_status coeff RoundedPowerWords.one
            ok sum
          else ok coeff
        let order ← feelite_decnum.Uint256.cmp_mag rounded limit
        if order ≥ 0#i8 then ok RoundedEndpoint.Overflow
        else ok (RoundedEndpoint.Value rounded quantum)

abbrev DigitIter := core.iter.adapters.rev.Rev (core.slice.iter.Iter U8)

/-- `Iterator::cmp` of `core` on two reversed iterators over digits, as `compare_equal_width`
calls it. -/
noncomputable def digitCmp : DigitIter → DigitIter → Result Ordering :=
  let revInst := feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
      U8)
  feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default revInst
    (core.iter.traits.collect.IntoIterator.Blanket revInst)
    (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU8)

/-- `<[u8]>::copy_within` of `core` for a range `..end`. -/
noncomputable def copyWithin (s : Slice U8) (r : core.ops.range.RangeTo Usize) (dest : Usize) :
    Result (Slice U8) :=
  feelite_decnum.core.slice.Slice.copy_within
    (feelite_decnum.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Usize)
    core.marker.CopyU8 s r dest

/-- Contracts of `core`. `Ordering::is_lt`, `is_gt` and `is_eq` test the ordering, and
`then_with` calls the function for an equal ordering and returns the ordering otherwise.
`Iterator::cmp` on the reversed iterators over two digit slices of equal length is the
lexicographic comparison of the reversed digits. `copy_within(..count, dest)` within the
slice returns the slice with its first `count` elements copied to the position `dest`. -/
structure CoreOrderFor (isLt isGt isEq : Ordering → Result Bool)
    (thenWith : ∀ {F : Type}, core.ops.function.FnOnce F Unit Ordering → Ordering → F →
      Result Ordering)
    (cmp : DigitIter → DigitIter → Result Ordering)
    (copy : Slice U8 → core.ops.range.RangeTo Usize → Usize → Result (Slice U8)) : Prop where
  isLt : ∀ o, isLt o = .ok (decide (o = .lt))
  isGt : ∀ o, isGt o = .ok (decide (o = .gt))
  isEq : ∀ o, isEq o = .ok (decide (o = .eq))
  thenWith : ∀ {F : Type} (inst : core.ops.function.FnOnce F Unit Ordering) (o : Ordering)
    (f : F), thenWith inst o f = if o = .eq then inst.call_once f () else .ok o
  cmp : ∀ a b : Slice U8, a.val.length = b.val.length →
    cmp ⟨⟨a, 0⟩⟩ ⟨⟨b, 0⟩⟩ =
      .ok (List.compareLex (fun x y => compare x.val y.val) a.val.reverse b.val.reverse)
  copy : ∀ (s : Slice U8) (count dest : Usize), dest.val + count.val ≤ s.val.length →
    ∃ out, copy s { «end» := count } dest = .ok out ∧
      out.val = s.val.take dest.val ++ s.val.take count.val ++ s.val.drop (dest.val + count.val)

/-- The contracts on the declarations of `core` that the extraction leaves without a body. -/
def CoreOrder : Prop :=
  CoreOrderFor feelite_decnum.core.cmp.Ordering.is_lt feelite_decnum.core.cmp.Ordering.is_gt
    feelite_decnum.core.cmp.Ordering.is_eq feelite_decnum.core.cmp.Ordering.then_with digitCmp
    copyWithin

/-- Functions that satisfy the contracts. `WordPremises.compare` constrains the same
`Iterator::cmp` declaration at another element type; no model is given for both. -/
theorem core_order_model :
    CoreOrderFor (fun o => .ok (decide (o = .lt))) (fun o => .ok (decide (o = .gt)))
      (fun o => .ok (decide (o = .eq)))
      (fun inst o f => if o = .eq then inst.call_once f () else .ok o)
      (fun ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩ =>
        .ok (List.compareLex (fun x y => compare x.val y.val) a.val.reverse b.val.reverse))
      (fun s r dest =>
        if h : dest.val + r.end.val ≤ s.val.length then
          .ok (Slice.from
            (s.val.take dest.val ++ s.val.take r.end.val ++ s.val.drop (dest.val + r.end.val)) (by
              have := s.property
              simp only [List.length_append, List.length_take, List.length_drop]
              omega))
        else .fail .panic) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ h => ⟨_, dite_eq_left h, Slice.from_val _ _⟩⟩

/-- The loop of `subtract_residue` over `value.iter_mut().zip(denominator)`, from the digit `i`
of the value and the remaining digits of the denominator. -/
def subtractDigits : List U8 → Usize → Slice U8 → I8 → Result (Slice U8 × I8)
  | [], _, value, borrow => ok (value, borrow)
  | y :: rest, i, value, borrow => do
    let x ← Slice.index_usize value i
    let d ← UScalar.hcast .I8 x - UScalar.hcast .I8 y
    let v ← d - borrow
    let next := core.convert.num.FromI8Bool.from (decide (v < 0#i8))
    let ten ← 10#i8 * next
    let w ← v + ten
    let value1 ← Slice.update value i (IScalar.hcast .U8 w)
    let i1 ← i + 1#usize
    subtractDigits rest i1 value1 next

/-- `subtract_residue`, written by hand without the `debug_assert!` at its head. Aeneas reports
`Unreachable` on the body of the Rust function. -/
def subtractResidue (value denominator : Slice U8) : Result (Slice U8) := do
  let (value1, borrow) ← subtractDigits denominator.val 0#usize value 0#i8
  let top ← Slice.index_usize value1 denominator.len
  let top1 ← top - IScalar.hcast .U8 borrow
  Slice.update value1 denominator.len top1

/-- The body of `while !residue_order(remainder, denominator).is_lt()`. -/
noncomputable def residueDigitBody (denominator : Slice U8) (state : Slice U8 × U8) :
    Result (ControlFlow (Slice U8 × U8) (Slice U8 × U8)) := do
  let order ← feelite_decnum.rounded_power.residue_order state.1 denominator
  let below ← feelite_decnum.core.cmp.Ordering.is_lt order
  if below then ok (.done state)
  else do
    let remainder1 ← subtractResidue state.1 denominator
    let digit1 ← state.2 + 1#u8
    ok (.cont (remainder1, digit1))

/-- The loop that counts the subtractions of the denominator, from the digit zero. -/
noncomputable def residueDigit (denominator remainder : Slice U8) : Result (Slice U8 × U8) :=
  loop (residueDigitBody denominator) (remainder, 0#u8)

/-- The iterations `j, …, j + n - 1` of `for i in 0..=power`: the count `n` and the index `j`
are natural numbers. -/
noncomputable def divideDigits (denominator : Slice U8) (digits : Usize) :
    ℕ → ℕ → Slice U8 → Uint256 → Result (Slice U8 × Uint256)
  | 0, _, remainder, q => ok (remainder, q)
  | n + 1, j, remainder, q => do
    let width ← digits - 1#usize
    let shifted ← copyWithin remainder { «end» := width } 1#usize
    let fed ← Slice.update shifted 0#usize (core.convert.num.FromU8Bool.from (decide (j = 0)))
    let (reduced, digit) ← residueDigit denominator fed
    let q1 ← feelite_decnum.rounded_power.append_bounded q digit
    divideDigits denominator digits n (j + 1) reduced q1

/-- The loop `for digit in remainder.iter_mut()` that doubles the remainder, from the digit
`i`, for `n` digits. -/
def doubleDigits : ℕ → Usize → Slice U8 → U8 → Result (Slice U8)
  | 0, _, s, _ => ok s
  | n + 1, i, s, carry => do
    let digit ← Slice.index_usize s i
    let twice ← 2#u8 * digit
    let doubled ← twice + carry
    let low ← doubled % 10#u8
    let high ← doubled / 10#u8
    let s1 ← Slice.update s i low
    let i1 ← i + 1#usize
    doubleDigits n i1 s1 high

/-- `reciprocal_endpoint`, written by hand. The functions of the product that it calls are the
extracted ones, except `subtract_residue`: `Bound::prefix`, `ZERO`, `append_bounded`,
`residue_order`, `Uint256::cmp_mag`, `Uint256::add_with_status` and `half_even_increment`.
`subtract_residue` is `subtractResidue`, written by hand. The expressions of the body are
written by hand: the control flow; the loop `for i in 0..=power` as `divideDigits` over
`power + 1` iterations counted in natural numbers, none when that sum is negative; the `while`
loop as `residueDigit`; the loop over `iter_mut` as `doubleDigits` over the length of the
window; `Uint256([1, 0, 0, 0])` as `RoundedPowerWords.one`; and the returned buffer as the back
function of the window. -/
noncomputable def reciprocalModel (endpoint : Bound) (scale : I32) (limit : Uint256)
    (remainder : Slice U8) : Result (RoundedEndpoint × Slice U8) := do
  let power ← core.convert.num.FromI128I32.from scale - endpoint.exp
  let width := UScalar.hcast .I128 endpoint.len
  let next ← power + 1#i128
  if next < width then do
    let quantum ← -. (core.convert.num.FromI64I32.from scale)
    ok (RoundedEndpoint.Value feelite_decnum.rounded_power.ZERO quantum, remainder)
  else do
    let next1 ← power + 1#i128
    let excess ← next1 - width
    let places ← 38#i32 + scale
    if excess > core.convert.num.FromI128I32.from places then
      ok (RoundedEndpoint.Overflow, remainder)
    else do
      let digits ← endpoint.len + 1#usize
      let denominator ← Bound.prefix endpoint
      let (window, back) ←
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := digits } remainder
      let cleared ← core.slice.Slice.fill core.clone.CloneU8 window 0#u8
      let (rest, q) ← divideDigits denominator digits (power.val + 1).toNat 0 cleared
        feelite_decnum.rounded_power.ZERO
      let order ← feelite_decnum.Uint256.cmp_mag q limit
      if order ≥ 0#i8 then ok (RoundedEndpoint.Overflow, back rest)
      else do
        let doubled ← doubleDigits rest.val.length 0#usize rest 0#u8
        let midpoint ← feelite_decnum.rounded_power.residue_order doubled denominator
        let above ← feelite_decnum.core.cmp.Ordering.is_gt midpoint
        let half ← feelite_decnum.core.cmp.Ordering.is_eq midpoint
        let word ← Array.index_usize q 0#usize
        let bump ← feelite_decnum.round.half_even_increment above half
          ((word &&& 1#u64) != 0#u64)
        let rounded ← if bump then do
            let (sum, _) ← feelite_decnum.Uint256.add_with_status q RoundedPowerWords.one
            ok sum
          else ok q
        let order1 ← feelite_decnum.Uint256.cmp_mag rounded limit
        if order1 ≥ 0#i8 then ok (RoundedEndpoint.Overflow, back doubled)
        else do
          let quantum ← -. (core.convert.num.FromI64I32.from scale)
          ok (RoundedEndpoint.Value rounded quantum, back doubled)

/-- The same bound in the extraction that defines `multiply_prefix` and `Bound::increment`. -/
def standalone (b : Bound) : feelite_decnum.rounded_power.Bound :=
  { digits := b.digits, len := b.len, exp := b.exp }

/-- The same bound in the extraction of the stage. -/
def staged (b : feelite_decnum.rounded_power.Bound) : Bound :=
  { digits := b.digits, len := b.len, exp := b.exp }

/-- The premises on the functions without an extracted body. -/
structure Contracts : Prop where
  /-- `Bound::from_nonzero_words`: the decimal digits of a nonzero coefficient without its
  trailing zeros, which move into the exponent. -/
  fromWords : ∀ (storage : Slice U8) (words : Array U64 4#usize) (exp : I64),
    0 < limbs words.val → 78 ≤ storage.val.length →
    ∃ out back e, Bound.from_nonzero_words storage words exp = .ok (out, back) ∧
      Denotes out e ∧ out.digits.val.length = storage.val.length ∧ out.len.val ≤ 78 ∧
      e.value = endpointValue (limbs words.val) exp.val ∧ e.coefficient ≤ limbs words.val ∧
      exp.val ≤ e.exponent ∧ e.exponent ≤ exp.val + 78 ∧ ¬ 10 ∣ e.coefficient
  /-- On the inputs of a product, whenever `RoundedPowerMultiplySpec.multiplyAssign` returns a
  bound and a ring, `Bound::multiply_assign` returns the same bound and ring. Its back function
  and the `rhs` it returns are not constrained. -/
  multiply : ∀ (self : Bound) (rhs : Option Bound) (up : Bool) (ring : Slice U8) (a b : Endpoint)
    (out : feelite_decnum.rounded_power.Bound) (ring1 : Slice U8),
    MultiplyInputs self rhs ring a b →
    RoundedPowerMultiplySpec.multiplyAssign (standalone self) (rhs.map standalone) up ring =
      .ok (out, ring1) →
    ∃ back rhs1, Bound.multiply_assign self rhs up ring = .ok (staged out, back, rhs1, ring1)
  /-- For the quantum `10^-s` and the limit `10^(38+s)`, whenever `quantizeModel` returns an
  endpoint, `Bound::quantize` returns the same endpoint. -/
  quantize : ∀ (b : Bound) (e : Endpoint) (s : ℕ) (quantum : I64) (limit : Uint256)
      (r : RoundedEndpoint),
    Denotes b e → s ≤ 38 → quantum.val = -(s : ℤ) → limbs limit.val = 10 ^ (38 + s) →
    |e.exponent| ≤ 2 ^ 100 →
    quantizeModel b quantum limit = .ok r → Bound.quantize b quantum limit = .ok r
  /-- For the scale `s`, the limit `10^(38+s)` and a remainder buffer one digit longer than the
  bound, whenever `reciprocalModel` returns an endpoint and a buffer, `reciprocal_endpoint`
  returns the same endpoint and a buffer of the same length. -/
  reciprocal : ∀ (b : Bound) (e : Endpoint) (s : ℕ) (scale : I32) (limit : Uint256)
      (remainder : Slice U8) (r : RoundedEndpoint) (remainder1 : Slice U8),
    Denotes b e → s ≤ 38 → scale.val = (s : ℤ) → limbs limit.val = 10 ^ (38 + s) →
    b.len.val + 1 ≤ remainder.val.length → |e.exponent| ≤ 2 ^ 100 →
    reciprocalModel b scale limit remainder = .ok (r, remainder1) →
    ∃ remainder2, rounded_power.reciprocal_endpoint b scale limit remainder =
        .ok (r, remainder2) ∧
      remainder2.val.length = remainder1.val.length
  /-- `convert_bracket` has the control flow of `convertModel`. -/
  convert : ∀ (T0 : Type) (inst : core.ops.function.FnMut T0 Bound RoundedEndpoint)
      (lo hi : Bound) (image : T0),
    rounded_power.convert_bracket inst lo hi image = convertModel inst lo hi image
  /-- `decimal_limb::scale_words` from the single word one: a power of ten below `2^256`. -/
  scale : ∀ (words : Slice U64) (k : U64),
    words.val = [1#u64, 0#u64, 0#u64, 0#u64] → k.val ≤ 76 →
    ∃ r out, decimal_limb.scale_words words 1#usize k = .ok (r, out) ∧
      out.val.length = 4 ∧ limbs out.val = 10 ^ k.val
  /-- `fixed_compare::fixed_parts_order` of two nonnegative values is zero exactly for equal
  values. -/
  order : ∀ (a : Uint256) (ea : I64) (b : Uint256) (eb : I64),
    ∃ i, fixed_compare.fixed_parts_order (a, ea, false) (b, eb, false) = .ok i ∧
      (i = 0#i8 ↔ fixedValue a ea = fixedValue b eb)
  /-- `FixedExactDecimal::without_padding` keeps the value. -/
  padding : ∀ (c : Uint256) (x : I64),
    ∃ n, fixed_exact.normalized.FixedExactDecimal.without_padding
        { coefficient := c, exponent := x, negative := false } = .ok n ∧
      fixedValue n.coefficient n.exponent = fixedValue c x

/-- The premises on the word functions that `quantizeModel` and `reciprocalModel` call. `multiply` is the contract of
`core` for `u64::carrying_mul_add`. `compare` is on `Iterator::cmp` of `core` for two reversed
iterators over four words, and states the result as the comparison of the values of the
words. `add` is the sum that `combine_equal_width`, a function of the product, returns for an
addition. -/
structure WordPremises : Prop where
  multiply : Feelite.QuantumPrimitiveContracts.CarryMulAdd
  add : Feelite.QuantumPrimitiveContracts.CombineAddPremise
    feelite_decnum.radix_carry.combine_equal_width.byOp
  compare : Feelite.DivisionLimbQuotientNarrow.IterCmpPremise

/-- The inputs of one stage: a nonzero coefficient, a positive power, a scale of at most 38, a
precision of at least 78 digits whose column sums fit 64 bits, and a workspace of five regions
of one more digit than the precision. -/
structure Inputs (words : Array U64 4#usize) (exponent : U32) (scale : I32) (precision : Usize)
    (scratch : Slice U8) : Prop where
  base : 0 < limbs words.val
  power : 0 < exponent.val
  places : 0 ≤ scale.val ∧ scale.val ≤ 38
  digits : 78 ≤ precision.val
  columns : 90 * precision.val ≤ U64.max
  workspace : scratch.val.length = 5 * (precision.val + 1)

/-- The stage result is the report of the stage model: the same case, and for a value the
units of `10^-s` as a number. -/
def Reports (s : ℕ) : RoundedPower → Report → Prop
  | .Value c x, .value units => fixedValue c x = (units : ℚ) / (10 : ℚ) ^ s
  | .Overflow, .overflow => True
  | .NeedsMorePrecision, .needsMorePrecision => True
  | _, _ => False

/-- The exact power of the base, or its reciprocal. -/
def exactPower (words : Array U64 4#usize) (exp : I64) (exponent : U32) (inverse : Bool) : ℚ :=
  if inverse = true then (endpointValue (limbs words.val) exp.val ^ exponent.val)⁻¹
  else endpointValue (limbs words.val) exp.val ^ exponent.val

/-- What the exact power `q` requires of a stage result at scale `s`: a value is `q` rounded
half-even at the scale and the operation does not overflow, an overflow is an overflow of the
operation, and a request for more precision is not constrained. -/
def Meets (s : ℕ) (q : ℚ) : RoundedPower → Prop
  | .Value c x => ¬ Overflows s q ∧ fixedValue c x = rounded s q
  | .Overflow => Overflows s q
  | .NeedsMorePrecision => True

/-- A stage returns what the exact power requires, and returns a value or an overflow when the
precision holds every digit of the exact power of the coefficient without its trailing zeros. -/
def Target : Prop :=
  ∀ (words : Array U64 4#usize) (exp : I64) (exponent : U32) (scale : I32) (inverse : Bool)
    (precision : Usize) (scratch : Slice U8),
    Inputs words exponent scale precision scratch →
    ∃ rp scratch1,
      rounded_power.rounded_integer_power words exp exponent scale inverse precision scratch =
        .ok (rp, scratch1) ∧
      Meets scale.val.toNat (exactPower words exp exponent inverse) rp ∧
      (∀ c t : ℕ, limbs words.val = c * 10 ^ t → ¬ 10 ∣ c →
        width c * exponent.val ≤ precision.val → rp ≠ RoundedPower.NeedsMorePrecision)

/-- Contract of `core` for `i32::from(u8)`: the conversion keeps the value. -/
def WidenFor (convert : U8 → Result I32) : Prop :=
  ∀ x : U8, ∃ y, convert x = .ok y ∧ y.val = (x.val : ℤ)

def Widen : Prop := WidenFor I32.Insts.CoreConvertFromU8.from

/-- The zero-extending cast satisfies the contract. -/
theorem widen_model : WidenFor fun x => .ok (UScalar.hcast .I32 x) := by
  intro x
  refine ⟨UScalar.hcast .I32 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U8.lt_succ_max x
  change x.val < 256 at h
  change Int.bmod (x.val : Int) (2 ^ 32) = _
  rw [Int.bmod_eq_of_le] <;> omega

/-- The inputs of `fixed_integer_power_stage`. No theorem here derives a field from the
constructors of the argument types. `PowerPrecision::new` does not check `columns`. -/
structure StageInputs (base : positive_decimal.PositiveDecimal) (power : U32) (scale : U8)
    (workspace : rounded_power.PowerWorkspace) : Prop where
  base : 0 < limbs base.coefficient.val
  power : 0 < power.val
  places : scale.val ≤ 38
  digits : 78 ≤ workspace.precision.val
  columns : 90 * workspace.precision.val ≤ U64.max
  storage : workspace.storage.val.length = 5 * (workspace.precision.val + 1)

/-- `fixed_integer_power_stage` returns what the exact power of the base requires. -/
def StageTarget : Prop :=
  ∀ (base : positive_decimal.PositiveDecimal) (power : U32) (scale : U8) (inverse : Bool)
    (workspace : rounded_power.PowerWorkspace),
    StageInputs base power scale workspace →
    ∃ rp workspace1,
      rounded_power.fixed_integer_power_stage base power scale inverse workspace =
        .ok (rp, workspace1) ∧
      Meets scale.val (exactPower base.coefficient base.exponent power inverse) rp ∧
      (∀ c t : ℕ, limbs base.coefficient.val = c * 10 ^ t → ¬ 10 ∣ c →
        width c * power.val ≤ workspace.precision.val → rp ≠ RoundedPower.NeedsMorePrecision)

end Feelite.RoundedPowerExtracted
