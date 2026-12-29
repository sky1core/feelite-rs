import NumberInputs
import DecimalTextRenderingProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.NumberConstructionProof

open Aeneas Aeneas.Std NumberConstructionFinalStatementTypes NumberConstructionSpec
open PublicClassificationSpecIndependent (Decimal Publishable publishable_neg signedValue exactValue valueOf Allowed allowed_neg)
open RestatementView (IsNarrow SelectsNarrow WideReads encode stored ValidSlots StoreValue
  StoreReturnsAt Run narrowFields narrowNegative narrowDomain)
open feelite.number (Number WideSlots NarrowNumber NumberStorage NarrowFlags)

private theorem word_bound (word : U64) : word.val < 10 ^ 38 := by
  have bound := word.hBounds
  change word.val < 2 ^ 64 at bound
  omega

private theorem parsed_integer (word : U64) (negative : Bool) :
    Stores (if negative then -(word.val : ℚ) else (word.val : ℚ))
      (Number.from_parsed_literal (core.convert.num.FromU128U64.from word) 0#i32 negative) := by
  have same : parsedValue (core.convert.num.FromU128U64.from word) 0#i32 negative =
      (if negative then -(word.val : ℚ) else (word.val : ℚ)) := by
    cases negative <;>
      simp [parsedValue, valueOf, core.convert.num.FromU128U64.from_val_eq,
        show (0#i32).val = 0 from rfl]
  rw [← same]
  apply NumberInputs.parsed
  rw [same]
  cases negative
  · exact NumberInputs.small word.val (word_bound word)
  · exact (publishable_neg _).2 (NumberInputs.small word.val (word_bound word))


private theorem signed_word_value (x : I64) (word : U64) (vw : word.val = x.val.natAbs) :
    (if decide (x < 0#i64) then -(word.val : ℚ) else (word.val : ℚ)) = (x.val : ℚ) := by
  simp only [vw, decide_eq_true_eq, IScalar.lt_equiv, show (0#i64).val = 0 from rfl]
  split_ifs with hx
  · simpa only [Int.cast_neg, Int.cast_natCast] using
      congrArg (fun i : Int => (i : ℚ)) (Int.eq_neg_natAbs_of_nonpos hx.le).symm
  · simpa only [Int.cast_natCast] using
      congrArg (fun i : Int => (i : ℚ)) (Int.ofNat_natAbs_of_nonneg (le_of_not_gt hx))

theorem integers_holds : integers := by
  constructor
  · intro abs x
    obtain ⟨word, run, vw⟩ := abs x
    rw [Number.from_i64, run, Std.bind_ok, Std.lift, Std.bind_ok, ← signed_word_value x word vw]
    exact parsed_integer word (x < 0#i64)
  · intro x
    simpa only [Number.from_u64, Std.lift, Std.bind_ok, Bool.false_eq_true, ite_false]
      using parsed_integer x false

private theorem from_parts_fields (d : PublicClassificationSpecIndependent.Decimal) :
    feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
      d.coefficient d.exponent d.negative = .ok (NumberStorageSpec.fromPartsFields d) := by
  unfold feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
  rw [PublicClassificationProof.is_zero_eq_decide, Std.bind_ok]
  change _ = Result.ok (if PublicClassificationSpec.coefficientValue d.coefficient = 0 then
    { d with exponent := 0#i64, negative := false } else d)
  by_cases zero : PublicClassificationSpec.coefficientValue d.coefficient = 0 <;>
    simp only [zero, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, Std.bind_ok]

theorem from_fixed_of_from_exact (build : NumberStorageSpec.FromExact) : NumberStorageSpec.FromFixed := by
  intro classifier exponent slots d valid fields content
  unfold Number.from_fixed
  rw [from_parts_fields d, Std.bind_ok]
  exact build classifier exponent slots (NumberStorageSpec.fromPartsFields d) valid content

theorem fixed_of_from_fixed (build : NumberStorageSpec.FromFixed) : fixed := by
  intro classifier exponent slots d valid fields content
  obtain ⟨n, run, sameValue⟩ := NumberInputs.parts d
  have same := Result.ok_injective ((from_parts_fields d).symm.trans run)
  have valueEq : signedValue fields = signedValue d := by
    change signedValue (NumberStorageSpec.fromPartsFields d) = _
    rw [same]
    exact sameValue
  obtain ⟨post, returns⟩ := build (classifyNumber_holds classifier) exponent slots d valid content
  refine ⟨?_, returns⟩
  intro out h
  obtain ⟨classification, sameNumber, outValid, _, allowed⟩ := post out h
  have storedFields : RestatementView.stored out.1 = (fields, classification) := by
    rw [sameNumber, NumberStorageProof.encoded_fields exponent]
  refine ⟨outValid, classification, sameNumber, ?_⟩
  unfold StoredAs
  rw [storedFields]
  exact ⟨valueEq, valueEq ▸ (allowedResult_iff_signedValue fields classification).mp allowed⟩

theorem from_fixed : NumberStorageSpec.FromFixed :=
  from_fixed_of_from_exact NumberStorageProof.from_exact

theorem fixed_holds : fixed := fixed_of_from_fixed from_fixed
theorem parsed_holds : NumberConstructionFinalStatementTypes.parsed := NumberInputs.parsed
open NumberLiteral (FoldPremise actualFold Step)
open NumberInputs (checked)
open feelite.number.literal (DecimalDigits)
open private foldMut foldModel from NumberLiteral

private abbrev closureStep :=
  DecimalDigits.into_number.closure.Insts.CoreOpsFunctionFnMutPairU128Shared0U8U128

private theorem closure_step (value : U128) (digit : U8)
    (h : value.val * 10 + digit.val < 2 ^ 128) :
    ∃ next, closureStep.call_mut () (value, digit) = .ok (next, ()) ∧
      next.val = value.val * 10 + digit.val := by
  have hMul : value.val * (10#u128).val ≤ U128.max := by
    rw [U128.max_eq, show (10#u128).val = 10 from rfl]
    omega
  obtain ⟨product, hp, hpVal⟩ := checked (U128.mul_spec hMul)
  change product.val = value.val * 10 at hpVal
  have hAdd : product.val + (core.convert.num.FromU128U8.from digit).val ≤ U128.max := by
    rw [core.convert.num.FromU128U8.from_val_eq, hpVal, U128.max_eq]
    omega
  obtain ⟨next, hn, hnVal⟩ := checked (U128.add_spec hAdd)
  refine ⟨next, ?_, ?_⟩
  · change Std.bind (value * 10#u128) (fun product =>
      Std.bind (Std.lift (core.convert.num.FromU128U8.from digit)) (fun widened =>
        Std.bind (product + widened) (fun sum => .ok (sum, ())))) = _
    simp only [hp, Std.lift, Std.bind_ok, hn]
  · change next.val = product.val + (core.convert.num.FromU128U8.from digit).val at hnVal
    rw [hnVal, hpVal, core.convert.num.FromU128U8.from_val_eq]

private theorem fold_digits (items : List U8) (hLen : items.length ≤ 38)
    (hDigit : ∀ digit ∈ items, digit.val < 10) :
    ∃ value, foldMut closureStep items 0#u128 () = .ok (value, ()) ∧
      value.val = Nat.ofDigits 10 (items.map (fun digit => digit.val)).reverse := by
  induction items using List.reverseRecOn with
  | nil => exact ⟨0#u128, rfl, rfl⟩
  | append_singleton items digit ih =>
    have hItems : ∀ item ∈ items, item.val < 10 :=
      fun item hi => hDigit item (List.mem_append_left _ hi)
    have hLength : items.length + 1 ≤ 38 := by simpa only [List.length_append, List.length_singleton] using hLen
    obtain ⟨value, hv, hvVal⟩ := ih (by omega) hItems
    have hNext : Nat.ofDigits 10 (((items ++ [digit]).map (fun byte => byte.val)).reverse) =
        value.val * 10 + digit.val := by
      rw [List.map_append, List.reverse_append]
      change Nat.ofDigits 10 (digit.val :: (items.map (fun byte => byte.val)).reverse) = _
      rw [Nat.ofDigits_cons, hvVal, Nat.mul_comm, Nat.add_comm]
    have hBound : Nat.ofDigits 10 (((items ++ [digit]).map (fun byte => byte.val)).reverse) <
        2 ^ 128 := by
      calc
        _ < 10 ^ (items.length + 1) := by
          have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
            (l := ((items ++ [digit]).map (fun byte => byte.val)).reverse) (by
              intro byte hb
              obtain ⟨source, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
              exact hDigit source hs)
          simpa only [List.length_reverse, List.length_map, List.length_append,
            List.length_singleton] using h
        _ ≤ 10 ^ 38 := Nat.pow_le_pow_right (by decide) hLength
        _ < 2 ^ 128 := by decide
    rw [hNext] at hBound
    obtain ⟨next, hn, hnVal⟩ := closure_step value digit hBound
    refine ⟨next, ?_, hnVal.trans hNext.symm⟩
    simp only [foldMut, List.foldlM_append] at hv ⊢
    rw [hv]
    change Std.bind (Result.ok (value, ())) _ = _
    rw [Std.bind_ok]
    rw [List.foldlM_cons]
    change Std.bind (closureStep.call_mut () (value, digit)) _ = _
    rw [hn]
    exact Std.bind_ok _ _

private theorem prefix_slice (d : DecimalDigits) (h : d.kept.val ≤ 38) :
    ∃ slice, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) d.digits ⟨d.kept⟩ = .ok slice ∧
      slice.val = d.digits.val.take d.kept.val := by
  have hRange : d.kept ≤ d.digits.to_slice.length := by
    simpa only [Slice.length, Array.val_to_slice, Array.property,
      show (38#usize).val = 38 from rfl] using h
  obtain ⟨slice, hs, hsVal, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨d.kept⟩ d.digits.to_slice hRange)
  refine ⟨slice, hs, ?_⟩
  simpa only [Array.val_to_slice, List.slice_zero_j] using hsVal

theorem literal_stores_narrow (fold : FoldPremise actualFold) (d : DecimalDigits)
    (hPrefix : DecimalPrefix d) (hPublic : Publishable (literalValue d)) :
    ∃ n, DecimalDigits.into_number d = .ok n ∧ StoredAs (literalValue d) n ∧
      RestatementView.IsNarrow n := by
  rcases hPrefix with ⟨hKept, hDigits⟩
  by_cases hEmpty : d.kept = 0#usize
  · have hZero : literalValue d = 0 := by
      simp only [literalValue, prefixDigits, hEmpty, show (0#usize).val = 0 from rfl,
        List.take_zero, List.map_nil, List.reverse_nil, Nat.ofDigits_nil, valueOf,
        Nat.cast_zero, zero_mul, mul_zero]
    rw [hZero, DecimalDigits.into_number, ite_eq_left hEmpty]
    obtain ⟨n, run, fields⟩ := integers_holds.2 0#u64
    obtain ⟨parsed, hparsed, narrow⟩ :=
      NumberInputs.parsed_is_narrow (core.convert.num.FromU128U64.from 0#u64) 0#i32 false
    have hzero : Number.from_u64 0#u64 = .ok parsed := by
      simpa only [Number.from_u64, Std.lift, Std.bind_ok] using hparsed
    have same := Result.ok_injective (hzero.symm.trans run)
    exact ⟨n, run, fields, same ▸ narrow⟩
  · obtain ⟨slice, hs, hsVal⟩ := prefix_slice d hKept
    have hSliceLen : slice.val.length ≤ 38 := by
      rw [hsVal, List.length_take]
      exact (Nat.min_le_left _ _).trans hKept
    have hSliceDigits : ∀ digit ∈ slice.val, digit.val < 10 := by
      intro digit hd
      apply hDigits digit.val
      exact List.mem_map.mpr ⟨digit, hsVal ▸ hd, rfl⟩
    obtain ⟨value, hv, hvVal⟩ := fold_digits slice.val hSliceLen hSliceDigits
    have hFold : actualFold closureStep ⟨slice, 0⟩ 0#u128 () = .ok value := by
      refine (fold closureStep slice).trans ?_
      change Std.bind (foldMut closureStep (slice.val.drop 0) 0#u128 ()) _ = _
      rw [List.drop_zero, hv, Std.bind_ok]
      rfl
    have same : parsedValue value d.exponent d.negative = literalValue d := by
      rw [parsedValue, literalValue, hvVal, hsVal]
      rfl
    obtain ⟨n, run, fields⟩ := NumberInputs.parsed value d.exponent d.negative (same.symm ▸ hPublic)
    obtain ⟨parsed, hparsed, narrow⟩ := NumberInputs.parsed_is_narrow value d.exponent d.negative
    have sameNumber := Result.ok_injective (hparsed.symm.trans run)
    rw [same] at fields
    refine ⟨n, ?_, fields, sameNumber ▸ narrow⟩
    unfold DecimalDigits.into_number
    unfold actualFold at hFold
    simp only [ite_eq_right hEmpty, hs, core.slice.Slice.iter, Std.bind_ok, hFold]
    exact run
theorem literal_holds : NumberConstructionFinalStatementTypes.literal := by
  intro fold d prefixOk valid
  obtain ⟨n, run, fields, _⟩ := literal_stores_narrow fold d prefixOk valid
  exact ⟨n, run, fields⟩

private theorem place_selected (exponent : PublicClassificationSpec.I64ToI32Contract)
    (slots : WideSlots) (valid : ValidSlots slots) (d : Decimal)
    (classification : RestatementView.Classification)
    (content : ¬ SelectsNarrow d → StoreValue) :
    Run (SelectsNarrow d ∨ StoreReturnsAt slots ⟨d, classification⟩)
      (Std.bind (NumberStorage.select d classification) (fun s => NumberStorage.place s slots))
      (fun (n, out) => ValidSlots out ∧ n = encode (d, classification)) := by
  obtain ⟨s, select, encoded, fields, narrow⟩ :=
    NumberStorageProof.selected exponent d classification
  rw [select, Std.bind_ok]
  cases s with
  | Narrow n =>
    rw [NumberStorageProof.place.1 n slots]
    exact ⟨fun out h => Result.ok_injective h ▸ ⟨valid, encoded⟩, fun _ => ⟨_, rfl⟩⟩
  | Wide w =>
    have wide : ¬ SelectsNarrow d := by
      intro hd
      obtain ⟨_, h⟩ := narrow.mp hd
      cases h
    have hw : w = ⟨d, classification⟩ := by
      cases w
      cases fields
      rfl
    subst w
    obtain ⟨post, returns⟩ := NumberStorageProof.place.2 (content wide) _ slots valid
    exact ⟨fun out h => let p := post out h; ⟨p.2, p.1.trans encoded⟩,
      fun h => returns (h.resolve_left wide)⟩

private theorem signed_magnitude (d : Decimal) :
    |signedValue d| = exactValue d.coefficient d.exponent := by
  have nonnegative : 0 ≤ exactValue d.coefficient d.exponent := by
    unfold exactValue valueOf
    exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)
  cases h : d.negative <;> simp [signedValue, h, abs_of_nonneg nonnegative]

private theorem signed_modified (d : Decimal) (negative : Bool) :
    signedValue { d with negative := negative } = if negative then -|signedValue d| else |signedValue d| := by
  rw [signed_magnitude]
  cases negative <;> simp [signedValue]

private theorem allowed_abs (q : ℚ) (classification : RestatementView.Classification) :
    Allowed q classification → Allowed |q| classification := by
  intro allowed
  by_cases h : 0 ≤ q
  · simpa only [abs_of_nonneg h] using allowed
  · rw [abs_of_neg (lt_of_not_ge h), allowed_neg]
    exact allowed

private theorem sign_parts_value (parts : Decimal) :
    signedValue (NumberStorageSpec.fromPartsFields parts) = signedValue parts := by
  obtain ⟨d, run, value⟩ := NumberInputs.parts parts
  rw [Result.ok_injective ((from_parts_fields parts).symm.trans run)]
  exact value

private theorem unary_of_fields {n m : Number} {d : Decimal} {negative : Bool}
    (same : stored m = (d, (stored n).2))
    (value : signedValue d = if negative then -|signedValue (stored n).1| else |signedValue (stored n).1|) :
    UnaryResult (fun q => if negative then -|q| else |q|) (stored n) m := by
  unfold UnaryResult
  rw [same]
  refine ⟨value, ?_⟩
  intro allowed
  have absAllowed := allowed_abs _ _ allowed
  cases negative
  · exact absAllowed
  · exact (allowed_neg _ _).mpr absAllowed

def SignChange (n : Number) : Prop :=
  ∀ slots negative, ValidSlots slots →
    (∃ d, SignFields n negative d) ∧
    SignedResult slots n negative (Number.with_sign n negative slots)
      (UnaryResult (fun q => if negative then -|q| else |q|) (stored n))

private theorem wide_sign (padding : NumberPadding.Contracts) (p : RestatementView.Pointer) :
    SignChange (.Wide p) := by
  intro slots negative valid
  let source := p.val.numeric
  obtain ⟨stripped, strip, same⟩ := NumberPadding.withoutPadding padding source
  let parts : Decimal := { stripped with negative := negative }
  refine ⟨⟨NumberStorageSpec.fromPartsFields parts, stripped, strip, rfl⟩, ?_⟩
  intro i32 reads d fields content
  obtain ⟨other, run, rfl⟩ := fields
  have equal := Result.ok_injective (strip.symm.trans run)
  subst other
  have exponent := i32 (Or.inr (fun h => h))
  have read := (reads (fun h => h)) p
  have domain : Number.public_domain (.Wide p) = .ok p.val.public_domain := by
    unfold Number.public_domain
    change Std.bind (RestatementView.deref p) _ = _
    rw [read, Std.bind_ok]
  unfold Number.with_sign
  change Run _ (Std.bind (RestatementView.deref p) _) _
  rw [read, Std.bind_ok, strip, Std.bind_ok, from_parts_fields parts, Std.bind_ok, domain, Std.bind_ok]
  have placed := place_selected exponent slots valid (NumberStorageSpec.fromPartsFields parts)
    p.val.public_domain content
  have observed : signedValue (NumberStorageSpec.fromPartsFields parts) =
      if negative then -|signedValue source| else |signedValue source| := by
    exact (sign_parts_value parts).trans ((signed_modified stripped negative).trans (by rw [same]))
  refine ⟨?_, placed.2⟩
  intro out returned
  obtain ⟨validOut, encoded⟩ := placed.1 out returned
  exact ⟨validOut, encoded, unary_of_fields (n := .Wide p)
    (by rw [encoded, NumberStorageProof.encoded_fields exponent]; rfl) observed⟩


private theorem coefficient_u128_correct (low high : U64) :
    ∃ out, feelite.feelite_decnum.decimal_limb.coefficient_u128 low high = .ok out ∧
      out.val = low.val + 2^64 * high.val := by
  let hi := core.convert.num.FromU128U64.from high
  let lo := core.convert.num.FromU128U64.from low
  obtain ⟨shifted, run, value, _⟩ := checked
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have bound : high.val * 2^64 < U128.size := by
    rw [U128.size, U128.numBits, UScalarTy.numBits]
    have h := high.hBounds
    change high.val < 18446744073709551616 at h
    change high.val * 18446744073709551616 < 340282366920938463463374607431768211456
    omega
  change shifted.val = (hi.val <<< 64) % U128.size at value
  rw [show hi.val = high.val from U64.cast_U128_val_eq high, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt bound] at value
  refine ⟨shifted ||| lo, ?_, ?_⟩
  · unfold feelite.feelite_decnum.decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (hi <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
  · rw [UScalar.val_or, value, show lo.val = low.val from U64.cast_U128_val_eq low]
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (U64.lt_succ_max low), Nat.shiftLeft_eq]
    ring

private theorem narrow_magnitude (n : NarrowNumber) :
    ∃ c, n.magnitude = .ok c ∧ c.val = RestatementView.coefficientValue (stored (.Narrow n)).1 := by
  obtain ⟨low, high, words⟩ : ∃ a b, n.coefficient.val = [a, b] := by
    have len := n.coefficient.property
    cases h : n.coefficient.val with
    | nil => simp [h] at len
    | cons a tail =>
      cases tail with
      | nil => simp [h] at len
      | cons b rest =>
        have len : (a :: b :: rest).length = 2 := h ▸ len
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
        exact ⟨a, b, by rw [empty]⟩
  obtain ⟨c, run, value⟩ := coefficient_u128_correct low high
  refine ⟨c, ?_, ?_⟩
  · have pack : feelite.feelite_decnum.decimal_limb.coefficient_u128 low high = .ok c := run
    unfold NarrowNumber.magnitude
    simp only [Array.index_usize, Array.getElem?_Usize_eq, words,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
    exact pack
  · have expanded : (Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])).val =
        [low, high, 0#u64, 0#u64] := by rw [Array.make_val _ _ (by simp [n.coefficient.property]), words]; rfl
    change c.val = (Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])).val.foldr
      (fun word higher => word.val + 2^64 * higher) 0
    simpa only [expanded, List.foldr_cons,
      List.foldr_nil, show (0#u64).val = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      using value

private theorem coefficient_observation (d : Decimal) :
    PublicClassificationSpecIndependent.coefficientValue d.coefficient = RestatementView.coefficientValue d := by
  unfold PublicClassificationSpecIndependent.coefficientValue RestatementView.coefficientValue
  induction d.coefficient.val with
  | nil => rfl
  | cons w rest ih => simp only [PublicClassificationSpecIndependent.limbsValue, List.foldr_cons, ih]

private theorem packed_words_value (low high : U64) :
    PublicClassificationSpecIndependent.coefficientValue (Array.make 4#usize [low, high, 0#u64, 0#u64]) =
      low.val + 2^64 * high.val := by
  change low.val + 2^64 * (high.val + 2^64 * 0) = low.val + 2^64 * high.val
  simp

theorem scalar_padding_of_wide (padding : NumberPadding.Contracts) :
    ∀ (n : U128) (limit : U64), ∃ (q : U128) (k : U32),
      feelite.feelite_decnum.decimal_factors.strip_u128_trailing_zeros n limit = .ok (q, k) ∧
      k.val ≤ limit.val ∧ k.val ≤ 77 ∧ n.val = q.val * 10 ^ k.val ∧
      (n.val = 0 → k.val = 0) ∧ (n.val ≠ 0 → k.val < limit.val → q.val % 10 ≠ 0) := by
  intro n limit
  let low := U64.ofNatCore (n.val % 2^64) (Nat.mod_lt _ (by decide))
  let high := U64.ofNatCore (n.val / 2^64) ((Nat.div_lt_iff_lt_mul (by decide)).mpr n.hBounds)
  let input := Array.make 4#usize [low, high, 0#u64, 0#u64]
  have inputValue : PublicClassificationSpecIndependent.coefficientValue input = n.val := by
    rw [packed_words_value, U64.ofNatCore_val_eq, U64.ofNatCore_val_eq, Nat.mod_add_div]
  obtain ⟨x, pack, xValue⟩ := coefficient_u128_correct low high
  have eq : x = n := by
    apply UScalar.eq_of_val_eq
    rw [xValue, ← inputValue, packed_words_value]
  subst x
  have packCall : feelite.feelite_decnum.decimal_limb.coefficient_u128 low high = .ok n := pack
  obtain ⟨reduced, removed, run, bound, count, value, isZero, stopped⟩ := padding.padding input limit
  unfold feelite.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding at run
  simp only [input, Array.index_usize, Array.getElem?_Usize_eq, Array.make_val,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, Std.lift,
    show (0#u64 ||| 0#u64) = 0#u64 from rfl, ite_true, packCall] at run
  obtain ⟨⟨q, k⟩, strip, next⟩ := NumberStorageProof.bind_returned run
  simp only [Std.uncurry_apply_pair] at next
  obtain ⟨hi, shift, hiValue, _⟩ :=
    checked (U128.ShiftRight_IScalar_spec q 64#i32 (by decide) (by decide))
  change hi.val = q.val >>> 64 at hiValue
  rw [Nat.shiftRight_eq_div_pow] at hiValue
  simp only [shift, Std.bind_ok] at next
  obtain ⟨redEq, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
  have outputValue : PublicClassificationSpecIndependent.coefficientValue reduced = q.val := by
    rw [← redEq, packed_words_value]
    have hhi : hi.val < 2^64 := by
      rw [hiValue, Nat.div_lt_iff_lt_mul (by decide)]
      exact q.hBounds
    rw [UScalar.cast_val_eq, UScalar.cast_val_mod_pow_of_inBounds_eq .U64 hi hhi]
    change q.val % 2^64 + 2^64 * hi.val = q.val
    rw [hiValue, Nat.mod_add_div]
  rw [inputValue, outputValue] at value
  rw [inputValue, outputValue] at stopped
  rw [inputValue] at isZero
  exact ⟨q, k, strip, bound, count, value, isZero, stopped⟩

private theorem scalar_padding_fields (padding : NumberPadding.Contracts)
    (c : U128) (nonzero : c.val ≠ 0) :
    ∃ q k, feelite.feelite_decnum.decimal_factors.strip_u128_trailing_zeros c core.num.U64.MAX =
      .ok (q, k) ∧ (q.val, k.val) = PublicClassificationSpecIndependent.stripTens c.val c.val ∧ q.val ≠ 0 ∧ k.val ≤ 77 := by
  obtain ⟨q, k, run, _, small, value, _, last⟩ := scalar_padding_of_wide padding c core.num.U64.MAX
  have qne : q.val ≠ 0 := fun h => nonzero (by simp [h] at value; exact value)
  have below : k.val < core.num.U64.MAX.val := by
    change k.val < 18446744073709551615
    omega
  have hk : k.val = PublicClassificationPremises.decimalValuation c.val := by
    apply Nat.le_antisymm
    · exact (PublicClassificationPremises.pow_dvd_iff_le_valuation nonzero _).mp ⟨q.val, value.trans (Nat.mul_comm _ _)⟩
    · by_contra! greater
      have divides := (PublicClassificationPremises.pow_dvd_iff_le_valuation nonzero (k.val + 1)).mpr (by omega)
      obtain ⟨m, hm⟩ := divides
      have cancel : q.val = 10 * m := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10 ^ k.val)
        calc
          10 ^ k.val * q.val = c.val := (Nat.mul_comm _ _).trans value.symm
          _ = 10 ^ (k.val + 1) * m := hm
          _ = 10 ^ k.val * (10 * m) := by rw [pow_succ, Nat.mul_assoc]
      have multiple : 10 ∣ q.val := ⟨m, cancel⟩
      exact last nonzero below (Nat.mod_eq_zero_of_dvd multiple)
  have hq : q.val = (PublicClassificationSpecIndependent.stripTens c.val c.val).1 := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10 ^ k.val)
    rw [← value, hk]
    exact PublicClassificationSpecIndependent.stripTens_eq c.val c.val
  exact ⟨q, k, run, Prod.ext hq hk, qne, small⟩

theorem narrow_sign (c : NumberPadding.Contracts) (n : NarrowNumber) : SignChange (.Narrow n) := by
  intro slots negative valid
  let src := (stored (.Narrow n)).1
  let classification := narrowDomain n.flags
  have flag : n.flags.public_domain = .ok classification := by cases h : n.flags <;> simp [classification, h, NarrowFlags.public_domain, narrowDomain]
  obtain ⟨x, magnitude, hx⟩ := narrow_magnitude n
  change x.val = RestatementView.coefficientValue src at hx
  let norm := PublicClassificationSpecIndependent.stripTens x.val x.val
  let raw : Decimal :=
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 norm.1⟩, ⟨BitVec.ofNat 64 (norm.1 / 2^64)⟩, 0#u64, 0#u64]
      exponent := ⟨BitVec.ofInt 64 (src.exponent.val + (norm.2 : Int))⟩
      negative }
  let d := NumberStorageSpec.fromPartsFields raw
  have goalFields : SignFields (.Narrow n) negative d := by
    change d = _
    unfold d raw norm
    rw [hx]
  refine ⟨⟨d, goalFields⟩, ?_⟩
  intro exponent _ observed fields content
  have equal : observed = d := fields.trans goalFields.symm
  clear fields goalFields
  subst observed
  by_cases zero : x = 0#u128
  · let z : NarrowNumber :=
      ⟨RestatementView.narrowFlags false classification, 0#i32, Array.repeat 2#usize 0#u64⟩
    have flagEq : NarrowFlags.new false classification = .ok z.flags := by
      cases h : n.flags <;> simp [z, classification, h, narrowDomain, NarrowFlags.new, RestatementView.narrowFlags]
    have run : Number.with_sign (.Narrow n) negative slots = .ok (.Narrow z, slots) := by
      simp only [Number.with_sign, magnitude, Std.bind_ok, zero, ite_true, flag,
        NarrowNumber.new, flagEq, z]
    have rawZero : raw.coefficient = Array.repeat 4#usize 0#u64 := by
      have normZero : norm = (0, 0) := by dsimp only [norm]; rw [zero]; rfl
      unfold raw
      rw [normZero]
      rfl
    have dZero : d = ⟨Array.repeat 4#usize 0#u64, 0#i64, false⟩ := by
      have zeroValue : RestatementView.coefficientValue raw = 0 := by
        unfold RestatementView.coefficientValue
        rw [rawZero]
        rfl
      rw [show d = NumberStorageSpec.fromPartsFields raw from rfl,
        NumberStorageSpec.fromPartsFields, ite_eq_left zeroValue]
      simp only [rawZero]
    have narrow : SelectsNarrow d := by rw [dZero]; exact ⟨rfl, rfl, by decide, by decide⟩
    have encoded : (feelite.number.Repr.Narrow z : Number) = encode (d, classification) := by
      classical
      rw [encode, ite_eq_left narrow, dZero]
      rfl
    have same : stored (.Narrow z) = (d, classification) := by
      rw [dZero]
      change ((⟨Array.make 4#usize (z.coefficient.val ++ [0#u64, 0#u64]),
          ⟨BitVec.ofInt 64 z.exponent.val⟩, narrowNegative z.flags⟩,
        narrowDomain z.flags) : RestatementView.StoredValue) = _
      cases h : n.flags <;>
        simp only [z, classification, h, narrowDomain, narrowNegative, RestatementView.narrowFlags] <;>
        rfl
    have sourceZero : signedValue src = 0 := by
      have h : PublicClassificationSpecIndependent.coefficientValue src.coefficient = 0 := by
        rw [coefficient_observation, ← hx, zero]
        rfl
      simp [signedValue, exactValue, valueOf, h]
    have result : signedValue d = if negative then -|signedValue src| else |signedValue src| := by
      rw [dZero, sourceZero]
      cases negative <;> simp [signedValue, exactValue, valueOf, show
        PublicClassificationSpecIndependent.coefficientValue (Array.repeat 4#usize 0#u64) = 0 from rfl]
    rw [run]
    refine ⟨?_, fun _ => ⟨_, rfl⟩⟩
    intro out returned
    rw [← Result.ok_injective returned]
    exact ⟨valid, encoded, unary_of_fields (n := .Narrow n) same result⟩
  · have nonzero : x.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨q, k, strip, normal, qne, count⟩ := scalar_padding_fields c x nonzero
    obtain ⟨delta, widen, deltaValue⟩ := c.fromU32Holds k (by omega)
    let i := core.convert.num.FromI64I32.from n.exponent
    have ieq : i.val = src.exponent.val := by
      rw [core.convert.num.FromI64I32.from_val_eq]
      change n.exponent.val = (⟨BitVec.ofInt 64 n.exponent.val⟩ : I64).val
      symm
      exact I64.ofInt_val_eq (by scalar_tac)
    obtain ⟨e, add, sum⟩ := checked (I64.add_spec (x := i) (y := delta) (by
      have bounds := n.exponent.hBounds
      rw [core.convert.num.FromI64I32.from_val_eq, deltaValue]
      scalar_tac) (by
      have bounds := n.exponent.hBounds
      rw [core.convert.num.FromI64I32.from_val_eq, deltaValue]
      scalar_tac))
    obtain ⟨high, shift, highValue, _⟩ :=
      checked (U128.ShiftRight_IScalar_spec q 64#i32 (by decide) (by decide))
    change high.val = q.val >>> 64 at highValue
    rw [Nat.shiftRight_eq_div_pow] at highValue
    let lo : U64 := UScalar.cast .U64 q
    let hi : U64 := UScalar.cast .U64 high
    have qValue : q.val = norm.1 := congrArg Prod.fst normal
    have kValue : k.val = norm.2 := congrArg Prod.snd normal
    have eValue : e.val = src.exponent.val + (norm.2 : Int) := by rw [sum, ieq, deltaValue, kValue]
    have packed : raw = ⟨Array.make 4#usize [lo, hi, 0#u64, 0#u64], e, negative⟩ := by
      have lowEq : (⟨BitVec.ofNat 64 norm.1⟩ : U64) = lo := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq]
        change norm.1 % 2^64 = q.val % 2^64
        rw [qValue]
      have highEq : (⟨BitVec.ofNat 64 (norm.1 / 2^64)⟩ : U64) = hi := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq]
        change (norm.1 / 2^64) % 2^64 = high.val % 2^64
        rw [highValue, qValue]
      have eqExp : (⟨BitVec.ofInt 64 (src.exponent.val + (norm.2 : Int))⟩ : I64) = e := by
        rw [← eValue]
        apply IScalar.eq_of_val_eq
        exact I64.ofInt_val_eq e.hBounds
      simp only [raw, lowEq, highEq, eqExp]
    have rawValue : PublicClassificationSpecIndependent.coefficientValue raw.coefficient = norm.1 := by
      rw [packed]
      have bound : high.val < 2 ^ 64 := by
        rw [highValue, Nat.div_lt_iff_lt_mul (by decide)]
        exact q.hBounds
      change lo.val + 2 ^ 64 * hi.val = norm.1
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 high bound, UScalar.cast_val_eq]
      change q.val % 2 ^ 64 + 2 ^ 64 * high.val = norm.1
      rw [highValue, Nat.mod_add_div, qValue]
    have rawNonzero : RestatementView.coefficientValue raw ≠ 0 := by
      rwa [← coefficient_observation, rawValue, ← qValue]
    have dRaw : d = raw := ite_eq_right rawNonzero
    have fitI32 := exponent (Or.inl (hx ▸ nonzero))
    have result : signedValue d = if negative then -|signedValue src| else |signedValue src| := by
      rw [dRaw, signed_magnitude]
      have exactEq : exactValue raw.coefficient raw.exponent = exactValue src.coefficient src.exponent := by
        have expEq : raw.exponent.val = src.exponent.val + (norm.2 : Int) := by rw [packed]; exact eValue
        have srcMag : PublicClassificationSpecIndependent.coefficientValue src.coefficient = x.val := by rw [coefficient_observation, ← hx]
        have factor : x.val = norm.1 * 10 ^ norm.2 := PublicClassificationSpecIndependent.stripTens_eq x.val x.val
        simp only [exactValue, valueOf, rawValue, expEq, srcMag]
        conv_rhs => rw [factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
        ring
      have rawSign : raw.negative = negative := rfl
      simp only [signedValue, rawSign, exactEq]
      cases negative <;> simp
    have routed : Number.with_sign (.Narrow n) negative slots = Std.bind
        (NumberStorage.select d classification) (fun s => NumberStorage.place s slots) := by
      have fromParts :
          feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
            (Array.make 4#usize [lo, hi, 0#u64, 0#u64]) e negative = .ok d := by
        have run := from_parts_fields raw
        change _ = Result.ok d at run
        rw [packed] at run
        exact run
      rw [dRaw, packed]
      unfold Number.with_sign
      simp only [magnitude, Std.bind_ok, ite_eq_right zero, strip, Std.uncurry_apply_pair, Std.lift,
        widen, Number.public_domain]
      have add' : (core.convert.num.FromI64I32.from n.exponent + delta : Result I64) = .ok e := add
      rw [add', Std.bind_ok]
      by_cases fits : -(2^31 : Int) ≤ e.val ∧ e.val < 2^31
      · obtain ⟨out, run, _⟩ := (fitI32 e).1 fits
        simp only [run, Std.bind_ok, shift, flag, NumberStorage.select, NumberStorage.place,
          Array.index_usize, Array.getElem?_Usize_eq, Array.make_val,
          show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
          show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
        change _ = Std.bind (Std.bind (NarrowNumber.new (Array.make 2#usize [lo, hi])
          out negative classification) (fun n => .ok (.Narrow n : NumberStorage))) _
        rw [Std.bind_assoc]
        congr 1
        funext n
        rw [Std.bind_ok]
      · obtain ⟨err, run⟩ := (fitI32 e).2 fits
        simp only [run, Std.bind_ok, shift, flag]
        change Std.bind (feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts
          (Array.make 4#usize [lo, hi, 0#u64, 0#u64]) e negative) _ = _
        rw [fromParts, Std.bind_ok, dRaw, packed]
    rw [routed]
    have placed := place_selected fitI32 slots valid d classification content
    refine ⟨?_, placed.2⟩
    intro out returned
    obtain ⟨validOut, encoded⟩ := placed.1 out returned
    refine ⟨validOut, encoded, unary_of_fields (n := .Narrow n) ?_ result⟩
    rw [encoded, NumberStorageProof.encoded_fields fitI32]
    rfl

private theorem negative_run (n : Number) (reads : ¬ IsNarrow n → WideReads) (slots : WideSlots) :
    Number.negated n slots = Number.with_sign n (!(stored n).1.negative) slots := by
  cases n with
  | Narrow n =>
    have run : NarrowFlags.negative n.flags = .ok (narrowNegative n.flags) := by
      cases n.flags <;> rfl
    simp only [Number.negated, run, Std.bind_ok, stored, narrowFields]
    cases narrowNegative n.flags <;> rfl
  | Wide p =>
    have read := (reads (fun h => h)) p
    unfold Number.negated
    change Std.bind (Std.bind (RestatementView.deref p) _) _ = _
    rw [read, Std.bind_ok, Std.bind_ok]
    rfl

private theorem signed_negation (d : Decimal) :
    (if !(d.negative) then -|signedValue d| else |signedValue d|) = -signedValue d := by
  rw [signed_magnitude]
  cases h : d.negative <;> simp [signedValue, h]

theorem signs_of_narrow
    (narrow : NumberPadding.Contracts → ∀ n : NarrowNumber, SignChange (.Narrow n)) : signs := by
  intro padding slots n valid v
  have changeSign : SignChange n := by
    cases n with
    | Narrow n => exact narrow padding n
    | Wide p => exact wide_sign padding p
  obtain ⟨negated, hn⟩ := changeSign slots (!v.1.negative) valid
  obtain ⟨absolute, ha⟩ := changeSign slots false valid
  refine ⟨negated, absolute, ?_, ha⟩
  intro i32 reads d fields content
  rw [negative_run n reads slots]
  have run := hn i32 reads d fields content
  dsimp only [v] at run ⊢
  simpa only [UnaryResult, signed_negation] using run

theorem signs_holds : signs :=
  signs_of_narrow narrow_sign
theorem prefixText_holds : prefixText := by
  intro c fold d prefixOk bounds
  obtain ⟨n, run, fields, narrow⟩ :=
    literal_stores_narrow fold d prefixOk (NumberInputs.literalBounds d prefixOk bounds)
  refine ⟨n, run, fields, ?_⟩
  have allowed : PublicClassificationSpecIndependent.Allowed (signedValue (RestatementView.stored n).1)
      (RestatementView.stored n).2 := fields.1.symm ▸ fields.2
  obtain ⟨result, text, publicText⟩ := DecimalTextRenderingProof.stored_holds c n (fun h => (h narrow).elim) allowed
  exact ⟨result, text, fields.1 ▸ publicText⟩
private theorem reads_of_encoded {f : PublicClassificationSpecIndependent.Decimal} {classification}
    {n : Number} (encoded : n = encode (f, classification))
    (reads : ¬ SelectsNarrow f → WideReads) : ¬ IsNarrow n → WideReads := by
  classical
  intro wide
  apply reads
  intro narrow
  subst n
  simp [encode, narrow, IsNarrow] at wide

private theorem print_of_fields (c : DecimalTextRenderingPremises.Contracts) {q : ℚ} {n : Number}
    (reads : ¬ IsNarrow n → WideReads) (fields : StoredAs q n) :
    ReadsPrint q n Number.to_decimal_text := by
  obtain ⟨result, run, published⟩ :=
    DecimalTextRenderingProof.stored_holds c n reads (fields.1.symm ▸ fields.2)
  exact ⟨fields, result, run, fields.1 ▸ published⟩

theorem outputs_of_signs (proveSigns : signs) : outputs := by
  intro c fold padding
  have printParsed : ∀ x e neg, Publishable (parsedValue x e neg) →
      Prints (parsedValue x e neg) (Number.from_parsed_literal x e neg) Number.to_decimal_text := by
    intro x e neg isPublic
    obtain ⟨n, run, fields⟩ := parsed_holds x e neg isPublic
    obtain ⟨m, other, narrow⟩ := NumberInputs.parsed_is_narrow x e neg
    have same := Result.ok_injective (other.symm.trans run)
    exact ⟨n, run, print_of_fields c (fun h => (h (same ▸ narrow)).elim) fields⟩
  have printWord (word : U64) (neg : Bool) :
      Prints (if neg then -(word.val : ℚ) else (word.val : ℚ))
        (Number.from_parsed_literal (core.convert.num.FromU128U64.from word) 0#i32 neg)
        Number.to_decimal_text := by
    obtain ⟨n, run, fields⟩ := parsed_integer word neg
    obtain ⟨m, other, narrow⟩ :=
      NumberInputs.parsed_is_narrow (core.convert.num.FromU128U64.from word) 0#i32 neg
    have same := Result.ok_injective (other.symm.trans run)
    exact ⟨n, run, print_of_fields c (fun h => (h (same ▸ narrow)).elim) fields⟩
  refine ⟨?_, ?_, ?_, printParsed, ?_, ?_, ?_⟩
  · intro abs x
    obtain ⟨word, run, vw⟩ := abs x
    rw [Number.from_i64, run, Std.bind_ok, Std.lift, Std.bind_ok, ← signed_word_value x word vw]
    exact printWord word (x < 0#i64)
  · intro word
    simpa only [Number.from_u64, Std.lift, Std.bind_ok, Bool.false_eq_true, ite_false]
      using printWord word false
  · intro slots d valid f exponent content
    have fixed := fixed_holds c.domain exponent slots d valid (fun h => (content h).1)
    refine ⟨?_, fixed.2⟩
    intro out run
    obtain ⟨validOut, classification, encoded, fields⟩ := fixed.1 out run
    exact ⟨validOut, classification, encoded,
      print_of_fields c (reads_of_encoded encoded fun h => (content h).2) fields⟩
  · intro d prefixOk isPublic
    obtain ⟨n, run, fields, narrow⟩ := literal_stores_narrow fold d prefixOk isPublic
    exact ⟨n, run, print_of_fields c (fun h => (h narrow).elim) fields⟩
  · intro slots n valid v allowed outputReads i32 inputReads d fields content
    have run := (proveSigns padding slots n valid).2.2.1 i32 inputReads d fields content
    refine ⟨?_, run.2⟩
    intro out returned
    obtain ⟨validOut, encoded, result⟩ := run.1 out returned
    exact ⟨validOut, encoded, print_of_fields c (reads_of_encoded encoded (outputReads d fields))
      ⟨result.1, result.2 allowed⟩⟩
  · intro slots n valid v allowed outputReads i32 inputReads d fields content
    have run := (proveSigns padding slots n valid).2.2.2 i32 inputReads d fields content
    refine ⟨?_, run.2⟩
    intro out returned
    obtain ⟨validOut, encoded, result⟩ := run.1 out returned
    exact ⟨validOut, encoded, print_of_fields c (reads_of_encoded encoded (outputReads d fields))
      ⟨result.1, result.2 allowed⟩⟩

theorem outputs_holds : outputs := outputs_of_signs signs_holds
theorem jointlySatisfiable_holds : jointlySatisfiable := by
  intro E
  obtain ⟨digits, zeros, widen, writer, render, utf, own, printing⟩ :=
    DecimalTextRenderingPremises.premisesJointlySatisfiable E
  obtain ⟨fold, foldHolds⟩ := NumberLiteral.fold_satisfiable
  obtain ⟨padding, absDiff, fromU32, paddingHolds⟩ := NumberPadding.premisesJointlySatisfiable
  exact ⟨digits, zeros, widen, writer, render, utf, own, fold, padding, absDiff, fromU32,
    printing, foldHolds, paddingHolds⟩

#print axioms integers_holds
#print axioms fixed_holds
#print axioms parsed_holds
#print axioms NumberInputs.literalBounds
#print axioms literal_holds
#print axioms prefixText_holds
#print axioms signs_holds
#print axioms outputs_holds
#print axioms jointlySatisfiable_holds

end Feelite.NumberConstructionProof
