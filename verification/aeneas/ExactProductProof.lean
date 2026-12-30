import ExactProductWords
import NormalizeWideRefusal
import DivisionQuantumScalarWidth

namespace Feelite.ExactProduct

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix capacity)
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue FitsStorage)
open DivisionProof (checked signedCoefficient decimalValue_eq coefficient_words)
open ProductDecimalFactorsSpec (Factors Exact Product residual twos fives stripped)
open ExactProductSpec (ArithmeticPremises Statement)
open ExactProductControl (State accumulate restore anyZero fixedProduct)
open StoredResultSpec (Stored)
open feelite_decnum
open fixed_exact.normalized (ExactDecimal ExactDecimalRef FixedExactError Width)
open fixed_exact.product (ProductWorkspace fixed_product_loop fixed_product_loop.body)
open core.iter.traits.iterator (Iterator)
open core.iter.sources.once (Once)
open core.iter.adapters.chain (Chain)
open private coefficientValue_injective from DivisionCorePremises
open private widenRemoved from NormalizeInstances

noncomputable section

def exponents (xs : List FixedExactDecimal) : Int := (xs.map fun x => x.exponent.val).sum

def sign (xs : List FixedExactDecimal) : Bool := xs.foldl (fun s x => xor s x.negative) false

def coefficients (xs : List FixedExactDecimal) : Nat :=
  (xs.map fun x => coefficientValue x.coefficient).prod

theorem signed_mul (a b : Nat) (s t : Bool) :
    signedCoefficient a s * signedCoefficient b t = signedCoefficient (a * b) (xor s t) := by
  cases s <;> cases t <;> simp [signedCoefficient]

theorem value_mul (m n e f : Int) :
    decimalValue m e * decimalValue n f = decimalValue (m * n) (e + f) := by
  rw [decimalValue_eq, decimalValue_eq, decimalValue_eq, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
  push_cast
  ring

theorem product_value (xs : List FixedExactDecimal) :
    (xs.map exactValue).prod =
      decimalValue (signedCoefficient (coefficients xs) (sign xs)) (exponents xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [coefficients, sign, exponents, signedCoefficient, decimalValue]
  | append_singleton xs x ih =>
    have last : exactValue x =
        decimalValue (signedCoefficient (coefficientValue x.coefficient) x.negative)
          x.exponent.val := rfl
    rw [List.map_append, List.prod_append, ih, List.map_singleton, List.prod_singleton, last,
      value_mul, signed_mul]
    simp [coefficients, sign, exponents]

theorem shift_value (s m : Nat) (negative : Bool) (e : Int) :
    decimalValue (signedCoefficient (s * 10 ^ m) negative) e =
      decimalValue (signedCoefficient s negative) (e + m) := by
  have split : signedCoefficient (s * 10 ^ m) negative =
      signedCoefficient s negative * (10 : Int) ^ m := by
    cases negative <;> simp [signedCoefficient]
  rw [decimalValue_eq, decimalValue_eq, split, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0),
    zpow_natCast]
  push_cast
  ring

theorem exponents_bound (xs : List FixedExactDecimal) :
    -(xs.length * 2 ^ 63 : Int) ≤ exponents xs ∧ exponents xs ≤ xs.length * 2 ^ 63 := by
  induction xs with
  | nil => simp [exponents]
  | cons x xs ih =>
    have lo : -(2 ^ 63 : Int) ≤ x.exponent.val := by scalar_tac
    have hi : x.exponent.val < 2 ^ 63 := by scalar_tac
    simp only [exponents, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast
    constructor <;> linarith [ih.1, ih.2]

structure Tracks (done : List FixedExactDecimal) (rows : List Factors) (st : State) : Prop where
  coefficient : coefficientValue st.coefficient = residual rows
  exponent : st.exponent.val = exponents done
  negative : st.negative = sign done
  twos : st.twos.val = (ProductDecimalFactorsSpec.twos rows : Nat)
  fives : st.fives.val = (ProductDecimalFactorsSpec.fives rows : Nat)
  count : rows.length = done.length
  twosBound : ProductDecimalFactorsSpec.twos rows ≤ 255 * rows.length
  fivesBound : ProductDecimalFactorsSpec.fives rows ≤ 255 * rows.length

theorem eight_words (xs : List U64) (h : xs.length = 8) :
    ∃ a b c d e f g k, xs = [a, b, c, d, e, f, g, k] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨k, _ | ⟨l, ls⟩⟩⟩⟩⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

private def OperandMatches (d : FixedExactDecimal) (ref : fixed_exact.normalized.ExactDecimalRef) : Prop :=
  ref.exponent = d.exponent ∧ ref.negative = d.negative ∧
    ∃ used, DivisionProof.Trimmed d.coefficient.val used ∧ ref.coefficient.val = d.coefficient.val.take used

private theorem read_operand (p : ArithmeticPremises) (d : FixedExactDecimal) :
    ∃ ref, DivisionSpec.operand d = .ok ref ∧ OperandMatches d ref := by
  let words := d.coefficient.to_slice
  obtain ⟨used, run, trim⟩ := AggregateDecimalDownshift.used_correct (drop_contract p) words
  obtain ⟨slice, hr, contents, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ words trim.1)
  refine ⟨⟨slice, d.exponent, d.negative⟩, ?_, rfl, rfl, used.val, ?_, ?_⟩
  · unfold DivisionSpec.operand fixed_exact.normalized.ExactDecimalRef.from_wide
      fixed_exact.normalized.ExactDecimalRef.from_words
    change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
      words ⟨used⟩ = ok slice at hr
    rw [show Std.lift (Array.to_slice d.coefficient) = ok words from rfl,
      Std.bind_ok, run, Std.bind_ok, hr, Std.bind_ok]
  · simpa only [words, DivisionProof.slice_array_val] using trim
  · simpa only [List.slice_zero_j, words, DivisionProof.slice_array_val] using contents

theorem accumulate_tracks (p : ArithmeticPremises) :
    ∀ (todo : List FixedExactDecimal) (trows : List Factors) (done : List FixedExactDecimal)
      (drows : List Factors) (st : State),
    Tracks done drows st →
    List.Forall₂ (fun (x : FixedExactDecimal) r =>
      fixed_exact.product.split_factors x.coefficient = .ok r ∧ Exact x.coefficient r)
      todo trows →
    done.length + todo.length ≤ 2 ^ 63 →
    ∃ final, accumulate st todo = .ok final ∧
      match final with
      | none => ∃ front tail, drows ++ trows = front ++ tail ∧ 2 ^ 256 ≤ residual front
      | some out => Tracks (done ++ todo) (drows ++ trows) out := by
  intro todo
  induction todo with
  | nil =>
    intro trows done drows st tracks rows _
    cases rows
    exact ⟨some st, rfl, by simpa using tracks⟩
  | cons input rest ih =>
    intro trows done drows st tracks rows size
    obtain ⟨r, trows, ⟨split, exact⟩, tail, rfl⟩ := List.forall₂_cons_left_iff.mp rows
    obtain ⟨res, tw, fv⟩ := r
    have twoBound : tw.val ≤ 255 := exact.twos
    have fiveBound : fv.val ≤ 255 := exact.fives
    have bound := exponents_bound done
    have count := tracks.count
    have length : done.length + rest.length + 1 ≤ 2 ^ 63 := by
      simpa [Nat.add_assoc] using size
    have lo : -(2 ^ 63 : Int) ≤ input.exponent.val := by scalar_tac
    have hi : input.exponent.val < 2 ^ 63 := by scalar_tac
    have wide : (core.convert.num.FromI128I64.from input.exponent).val = input.exponent.val :=
      core.convert.num.FromI128I64.from_val_eq input.exponent
    obtain ⟨exponent, erun, evalue⟩ := checked (I128.add_spec (x := st.exponent)
      (y := core.convert.num.FromI128I64.from input.exponent)
      (by rw [wide, tracks.exponent, I128.min_eq]; omega)
      (by rw [wide, tracks.exponent, I128.max_eq]; omega))
    obtain ⟨i, irun, ivalue⟩ := widenRemoved tw
    obtain ⟨j, jrun, jvalue⟩ := widenRemoved fv
    have twosBound := tracks.twosBound
    have fivesBound := tracks.fivesBound
    obtain ⟨newTwos, trun, tvalue⟩ := checked (I128.add_spec (x := st.twos) (y := i)
      (by rw [ivalue, tracks.twos, I128.min_eq]; omega)
      (by rw [ivalue, tracks.twos, I128.max_eq]; omega))
    obtain ⟨newFives, frun, fvalue⟩ := checked (I128.add_spec (x := st.fives) (y := j)
      (by rw [jvalue, tracks.fives, I128.min_eq]; omega)
      (by rw [jvalue, tracks.fives, I128.max_eq]; omega))
    obtain ⟨words, wrun, wvalue⟩ := product_words p st.coefficient res
    obtain ⟨a, b, c, d, e, f, g, k, hw⟩ := eight_words words.val words.property
    have next : Tracks (done ++ [input]) (drows ++ [(res, tw, fv)])
        ⟨Array.make 4#usize [a, b, c, d], exponent, xor st.negative input.negative, newTwos,
          newFives⟩ →
        ∃ final, accumulate ⟨Array.make 4#usize [a, b, c, d], exponent,
            xor st.negative input.negative, newTwos, newFives⟩ rest = .ok final ∧
          match final with
          | none => ∃ front tail, drows ++ (res, tw, fv) :: trows = front ++ tail ∧
              2 ^ 256 ≤ residual front
          | some out => Tracks (done ++ input :: rest) (drows ++ (res, tw, fv) :: trows) out := by
      intro tracked
      obtain ⟨final, run, correct⟩ := ih trows (done ++ [input]) (drows ++ [(res, tw, fv)]) _
        tracked tail (by simp only [List.length_append, List.length_singleton]; omega)
      refine ⟨final, run, ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using correct
    obtain ⟨ref, hoperand, hplace, hsign, used, trim, contents⟩ := read_operand p input
    have width : ref.coefficient.val.length ≤ 4 := by
      rw [contents, List.length_take, input.coefficient.property]
      exact Nat.min_le_right _ _
    obtain ⟨read, hread, readValue⟩ := DivisionQuantumScalarWidth.read_uint256_correct ref.coefficient width
    have read_eq : read = input.coefficient := coefficientValue_injective (by
      rwa [contents, trim.value, ← DivisionProof.coefficient_words] at readValue)
    subst read
    change fixed_exact.normalized.ExactDecimalRef.from_wide input.coefficient input.exponent input.negative =
      .ok ref at hoperand
    simp only [accumulate, hoperand, fixed_exact.normalized.ExactDecimalRef.parts, hplace, hsign,
      erun, Std.bind_ok,
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.multiply,
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read, hread,
      split, Std.lift, Std.bind_assoc, Std.uncurry_apply_pair]
    simp only [irun, jrun, trun, frun, wrun, Std.bind_ok,
      Array.index_usize, Array.getElem?_Usize_eq, hw,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
      show (4#usize).val = 4 from rfl, show (5#usize).val = 5 from rfl,
      show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    have parts : wordsValue words.val =
        wordsValue [a, b, c, d] + radix ^ 4 * wordsValue [e, f, g, k] := by
      rw [hw]
      exact DivisionProof.words_append [a, b, c, d] [e, f, g, k]
    by_cases high : (e ||| f ||| g ||| k) = 0#u64
    · have cond : ((e ||| f ||| g ||| k) != 0#u64) = false := by simp [high]
      simp only [cond, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
      apply next
      have zero : wordsValue [e, f, g, k] = 0 := by
        rw [DivisionProof.or_zero, DivisionProof.or_zero, DivisionProof.or_zero] at high
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := high
        rfl
      rw [zero, Nat.mul_zero, Nat.add_zero, wvalue, tracks.coefficient] at parts
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change wordsValue [a, b, c, d] = _
        rw [← parts]
        simp [ProductDecimalFactorsSpec.residual]
      · change exponent.val = _
        rw [evalue, wide, tracks.exponent]
        simp [exponents]
      · change xor st.negative input.negative = _
        rw [tracks.negative]
        simp [sign]
      · change newTwos.val = _
        rw [tvalue, ivalue, tracks.twos]
        simp [ProductDecimalFactorsSpec.twos]
      · change newFives.val = _
        rw [fvalue, jvalue, tracks.fives]
        simp [ProductDecimalFactorsSpec.fives]
      · simp [count]
      · simp only [ProductDecimalFactorsSpec.twos, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.length_append, List.length_singleton] at twosBound ⊢
        omega
      · simp only [ProductDecimalFactorsSpec.fives, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.length_append, List.length_singleton] at fivesBound ⊢
        omega
    · have cond : ((e ||| f ||| g ||| k) != 0#u64) = true := bne_iff_ne.mpr high
      simp only [cond, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
      refine ⟨none, rfl, drows ++ [(res, tw, fv)], trows, by simp, ?_⟩
      have nonzero : wordsValue [e, f, g, k] ≠ 0 := by
        intro zero
        apply high
        rw [DivisionProof.words_zero] at zero
        rw [DivisionProof.or_zero, DivisionProof.or_zero, DivisionProof.or_zero]
        exact ⟨⟨⟨zero e (by simp), zero f (by simp)⟩, zero g (by simp)⟩, zero k (by simp)⟩
      have large : radix ^ 4 ≤ wordsValue words.val := by
        rw [parts]
        have : 1 ≤ wordsValue [e, f, g, k] := Nat.pos_of_ne_zero nonzero
        nlinarith [Nat.zero_le (wordsValue [a, b, c, d]), Nat.zero_le (radix ^ 4)]
      rw [wvalue, tracks.coefficient] at large
      have width : radix ^ 4 = 2 ^ 256 := by decide
      rw [width] at large
      simpa [ProductDecimalFactorsSpec.residual] using large

theorem any_zero (rest : List FixedExactDecimal) :
    anyZero rest = .ok (decide (∃ x ∈ rest, coefficientValue x.coefficient = 0)) := by
  induction rest with
  | nil => simp [anyZero]
  | cons x xs ih =>
    rw [anyZero, DivisionProof.is_zero_correct, Std.bind_ok]
    by_cases zero : coefficientValue x.coefficient = 0
    · simp [zero]
    · simp [zero, ih]

theorem rows_exact (p : ArithmeticPremises) (xs : List FixedExactDecimal)
    (nonzero : ∀ x ∈ xs, coefficientValue x.coefficient ≠ 0) :
    ∃ rows, List.Forall₂ (fun (x : FixedExactDecimal) r =>
      fixed_exact.product.split_factors x.coefficient = .ok r ∧ Exact x.coefficient r)
      xs rows := by
  have divide : ProductDecimalFactorsSpec.Premise := by
    intro words d width which
    obtain ⟨r, q, run, size, value, small⟩ := p.divide words d (by omega)
    exact ⟨r, q, run, size.trans width, value, small⟩
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨r, run, exact⟩ :=
      ProductDecimalFactors.split_correct divide x.coefficient (nonzero x List.mem_cons_self)
    obtain ⟨rows, tail⟩ := ih (fun y hy => nonzero y (List.mem_cons_of_mem x hy))
    exact ⟨r :: rows, .cons ⟨run, exact⟩ tail⟩

theorem product_parts (xs : List FixedExactDecimal) (rows : List Factors)
    (product : Product (xs.map fun x => x.coefficient) rows) :
    (xs.map exactValue).prod =
      decimalValue (signedCoefficient (stripped rows) (sign xs))
        (exponents xs + (min (twos rows) (fives rows) : Nat)) := by
  have value : coefficients xs = stripped rows * 10 ^ min (twos rows) (fives rows) := by
    rw [← product.value, List.map_map]
    rfl
  rw [product_value, value, shift_value]

theorem refused (xs : List FixedExactDecimal) (rows : List Factors)
    (product : Product (xs.map fun x => x.coefficient) rows) (wide : 2 ^ 256 ≤ stripped rows) :
    ¬ FitsStorage (xs.map exactValue).prod := by
  rw [product_parts xs rows product]
  exact WideDecimalNormalization.wide_refused _ wide (.inr product.canonical)

private theorem finish_factored_stored (p : ArithmeticPremises) (xs : List FixedExactDecimal)
    (rows : List Factors) (st : State) (tracks : Tracks xs rows st)
    (product : Product (xs.map fun x => x.coefficient) rows) (length : xs.length ≤ 2 ^ 63) :
    ∃ result,
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish
        ⟨st.coefficient, st.twos, st.fives⟩ st.exponent st.negative = .ok result ∧
      Stored (xs.map exactValue).prod result := by
  have bound := exponents_bound xs
  unfold fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish
  have count := tracks.count
  have twosBound := tracks.twosBound
  have fivesBound := tracks.fivesBound
  have minValue : (core.cmp.impls.OrdI128.min st.twos st.fives).val =
      min (twos rows : Int) (fives rows : Int) := by
    rw [core.cmp.impls.OrdI128.min_val, tracks.twos, tracks.fives]
  obtain ⟨exponent, erun, evalue⟩ := checked (I128.add_spec (x := st.exponent)
    (y := core.cmp.impls.OrdI128.min st.twos st.fives)
    (by rw [minValue, tracks.exponent, I128.min_eq]; omega)
    (by rw [minValue, tracks.exponent, I128.max_eq]; omega))
  obtain ⟨difference, drun, dvalue⟩ := checked (I128.sub_spec (x := st.twos) (y := st.fives)
    (by rw [tracks.twos, tracks.fives, I128.min_eq]; omega)
    (by rw [tracks.twos, tracks.fives, I128.max_eq]; omega))
  obtain ⟨excess, zrun, zvalue⟩ := p.unsignedAbs difference
  rw [dvalue, tracks.twos, tracks.fives] at zvalue
  simp only [erun, drun, zrun, Std.bind_ok, Std.lift]
  have stepFactor : (if st.twos > st.fives then ok 2#u64 else ok 5#u64) =
      ok (if st.twos > st.fives then 2#u64 else 5#u64) := by split <;> rfl
  rw [stepFactor, Std.bind_ok]
  by_cases big : excess > 255#u128
  · simp only [big, ↓reduceIte]
    refine ⟨_, rfl, refused _ _ product (product.excessOverflow ?_)⟩
    have large : 255 < excess.val := by scalar_tac
    omega
  · simp only [big, ↓reduceIte]
    have key : ∃ factor : U64, 0 < factor.val ∧
        (if st.twos > st.fives then 2#u64 else 5#u64) = factor ∧
        coefficientValue st.coefficient * factor.val ^ excess.val = stripped rows := by
      by_cases more : st.twos > st.fives
      · have order : (fives rows : Int) < twos rows := by
          rw [← tracks.twos, ← tracks.fives]
          scalar_tac
        refine ⟨2#u64, by decide, by simp [more], ?_⟩
        rw [tracks.coefficient, stripped,
          show fives rows - twos rows = 0 by omega,
          show excess.val = twos rows - fives rows by omega]
        simp
      · have order : (twos rows : Int) ≤ fives rows := by
          rw [← tracks.twos, ← tracks.fives]
          scalar_tac
        refine ⟨5#u64, by decide, by simp [more], ?_⟩
        rw [tracks.coefficient, stripped,
          show twos rows - fives rows = 0 by omega,
          show excess.val = fives rows - twos rows by omega]
        simp
    obtain ⟨factor, positive, choice, restoredValue⟩ := key
    rw [choice, factored_finish_loop_eq]
    simp only [show (0#u128).val = 0 from rfl, Nat.sub_zero]
    obtain ⟨out, rrun, restored⟩ := restore_value p factor positive excess.val st.coefficient
    rw [rrun, Std.bind_ok]
    rw [restoredValue] at restored
    cases out with
    | none => exact ⟨_, rfl, refused _ _ product restored⟩
    | some c =>
      have range : DecimalNormalization.DistanceFits exponent.val := by
        unfold DecimalNormalization.DistanceFits DecimalNormalization.MaxExponent
        rw [evalue, minValue, tracks.exponent]
        omega
      obtain ⟨result, nrun, stored⟩ :=
        NormalizeFromLeaves.normalize_fixed_stored (leaves p) c exponent st.negative range
      refine ⟨result, nrun, ?_⟩
      rw [product_parts _ rows product]
      have same : DivisionProof.normalizationValue c exponent st.negative =
          decimalValue (signedCoefficient (stripped rows) (sign xs))
            (exponents xs + (min (twos rows) (fives rows) : Nat)) := by
        unfold DivisionProof.normalizationValue
        rw [restored, tracks.negative, evalue, minValue, tracks.exponent, Nat.cast_min]
      rw [← same]
      exact stored


private def zeroProduct : Result (core.result.Result ExactDecimal FixedExactError) :=
  fixed_exact.normalized.normalize U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization
    0#u64 0#i128 false

private def selectedProduct {I : Type} (reader : Iterator I ExactDecimalRef) (first : ExactDecimalRef)
    (operands : I) (bits : U32) : Result (core.result.Result ExactDecimal FixedExactError) := do
  let width ← Width.for_bits bits
  match width with
  | .Word =>
    fixed_exact.product.accumulate U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace reader first operands
  | .DoubleWord =>
    fixed_exact.product.accumulate U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace reader first operands
  | .EightWords =>
    fixed_exact.product.accumulate
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace reader first operands

private def scanOperands (bits : U32) : List ExactDecimalRef → Result (Option U32)
  | [] => .ok (some bits)
  | ref :: rest => do
    let zero ← ref.is_zero
    if zero then .ok none
    else
      let width ← ref.bit_len
      scanOperands (if width > 1#u32 then core.num.U32.saturating_add bits width else bits) rest

private def chainedReader {I : Type} (reader : Iterator I ExactDecimalRef) :
    Iterator (Chain (Once ExactDecimalRef) I) ExactDecimalRef :=
  { next := Chain.Insts.CoreIterTraitsIteratorIterator.next
      (Once.Insts.CoreIterTraitsIteratorIterator ExactDecimalRef) reader }

private theorem scan_uses_yields {I : Type} (reader : Iterator I ExactDecimalRef)
    (iter : Chain (Once ExactDecimalRef) I) (operands : I)
    (first : ExactDecimalRef) (bits : U32) (refs : List ExactDecimalRef)
    (yields : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket
      (chainedReader reader)) iter refs) :
    fixed_product_loop reader iter operands first.coefficient first.exponent first.negative bits = (do
      let result ← scanOperands bits refs
      match result with
      | none => zeroProduct
      | some bits => selectedProduct reader first operands bits) := by
  cases first with
  | mk coefficient exponent negative =>
    induction refs generalizing iter bits with
    | nil =>
      obtain ⟨rest, next⟩ := yields
      change Chain.Insts.CoreIterTraitsIteratorIterator.next _ reader iter = .ok (none, rest) at next
      rw [fixed_product_loop, loop.eq_1]
      simp only [fixed_product_loop.body, next, scanOperands, selectedProduct,
        Std.uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
      congr 1
      funext width
      cases width <;> simp only [Std.bind_assoc, Std.bind_ok, Std.bind_pure]
    | cons ref refs ih =>
      obtain ⟨rest, next, more⟩ := yields
      change Chain.Insts.CoreIterTraitsIteratorIterator.next _ reader iter = .ok (some ref, rest) at next
      rw [fixed_product_loop, loop.eq_1]
      simp only [fixed_product_loop.body, next, scanOperands,
        Std.uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
      congr 1
      funext zero
      cases zero
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
        congr 1
        funext width
        split
        · simpa only [↓reduceIte, Std.lift, Std.bind_ok, fixed_product_loop,
            fixed_product_loop.body] using ih rest (core.num.U32.saturating_add bits width) more
        · simpa only [↓reduceIte, Std.lift, Std.bind_ok, fixed_product_loop,
            fixed_product_loop.body] using ih rest bits more
      · simp only [↓reduceIte, Std.bind_assoc, Std.bind_ok, Std.bind_pure, zeroProduct]

private abbrev ProductResult := core.result.Result ExactDecimal FixedExactError

private abbrev Feeds (reader : Iterator I ExactDecimalRef) (it : I) (refs : List ExactDecimalRef) :=
  IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs

private abbrev Reads (refs : List ExactDecimalRef) (rows : List FixedExactDecimal) :=
  List.Forall₂ (fun ref d => DivisionSpec.operand d = .ok ref) refs rows

private theorem operand_matches (p : ArithmeticPremises) {d : FixedExactDecimal}
    {ref : ExactDecimalRef} (read : DivisionSpec.operand d = .ok ref) : OperandMatches d ref := by
  obtain ⟨r, run, h⟩ := read_operand p d
  exact (Result.ok_injective (run.symm.trans read)) ▸ h

private theorem operand_words {d : FixedExactDecimal} {ref : ExactDecimalRef}
    (h : OperandMatches d ref) :
    wordsValue ref.coefficient.val = coefficientValue d.coefficient := by
  obtain ⟨_, _, _, trim, contents⟩ := h
  rw [contents, trim.value, coefficient_words]

open private trimmed_empty_iff from DivisionEntry

private theorem operand_nonempty {d : FixedExactDecimal} {ref : ExactDecimalRef}
    (h : OperandMatches d ref) :
    0 < ref.coefficient.val.length ↔ coefficientValue d.coefficient ≠ 0 := by
  obtain ⟨_, _, _, trim, contents⟩ := h
  rw [contents, Nat.pos_iff_ne_zero, coefficient_words]
  exact not_congr (trimmed_empty_iff trim)

open private topBounds widthArith from DivisionQuantumScalarWidth

private theorem operand_width (p : ArithmeticPremises) {d : FixedExactDecimal}
    {ref : ExactDecimalRef} (read : DivisionSpec.operand d = .ok ref)
    (nonzero : coefficientValue d.coefficient ≠ 0) :
    ∃ bits, ref.bit_len = .ok bits ∧
      2 ^ (64 * (ref.coefficient.val.length - 1)) ≤ coefficientValue d.coefficient ∧
      coefficientValue d.coefficient < 2 ^ bits.val := by
  have h := operand_matches p read
  have positive := (operand_nonempty h).2 nonzero
  have value := operand_words h
  obtain ⟨_, _, used, trim, contents⟩ := h
  have len : ref.coefficient.val.length = used := by
    rw [contents, List.length_take, Nat.min_eq_left trim.1]
  have lenBound : used ≤ 4 := trim.1.trans d.coefficient.property.le
  let j := ref.coefficient.val.length - 1
  have jBound : j < ref.coefficient.val.length := by omega
  let word := ref.coefficient.val[j]
  have top : word.val ≠ 0 := by
    have last : ref.coefficient.val.getLast? = some word := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem jBound]
    rw [contents] at last
    exact trim.2.2 _ last
  obtain ⟨lower, upper⟩ := topBounds ref.coefficient.val j jBound top
  rw [List.take_of_length_le (by omega : ref.coefficient.val.length ≤ j + 1),
    value] at lower upper
  let size := Slice.len ref.coefficient
  have sizeVal : size.val = ref.coefficient.val.length := Slice.len_val _
  obtain ⟨last, lastRun, lastVal, _⟩ := checked
    (Usize.sub_spec (x := size) (y := 1#usize) (by change 1 ≤ size.val; omega))
  have lastEq : last.val = j := lastVal
  let idx := UScalar.cast .U32 last
  have idxVal : idx.val = j := by
    change (UScalar.cast .U32 last).val = j
    rw [UScalar.cast_val_eq, lastEq]
    exact Nat.mod_eq_of_lt (by change j < 4294967296; omega)
  obtain ⟨usedWord, run, wordVal⟩ := checked
    (Slice.index_usize_spec ref.coefficient last (by
      change last.val < ref.coefficient.val.length
      rwa [lastEq]))
  have wordEq : usedWord = word := by simpa [word, lastEq] using wordVal
  subst usedWord
  obtain ⟨bits, bitsRun, bitsVal⟩ := widthArith idx word (by omega)
  refine ⟨bits, ?_, lower, ?_⟩
  · simp only [ExactDecimalRef.bit_len, ← show size = Slice.len ref.coefficient from rfl,
      lastRun, Std.bind_ok, Std.lift, run]
    simpa only [Std.bind_tc_eq, Std.bind_ok, idx, word, lastEq] using bitsRun
  · simpa only [bitsVal, idxVal] using upper

private def accumulateRows {W : Type} (ws : ProductWorkspace W) :
    List ExactDecimalRef → W → I128 → Bool → Result ProductResult
  | [], c, e, s => ws.finish c e s
  | ref :: refs, c, e, s => do
    let (words, place, sign) ← ref.parts
    let exponent ← e + core.convert.num.FromI128I64.from place
    let (r, c') ← ws.multiply c words
    match r with
    | .Ok () => accumulateRows ws refs c' exponent (xor s sign)
    | .Err err => .ok (.Err err)

private theorem accumulate_loop_uses_yields {I W : Type} (ws : ProductWorkspace W)
    (reader : Iterator I ExactDecimalRef) {it : I} {refs : List ExactDecimalRef}
    (feeds : Feeds reader it refs) (c : W) (e : I128) (s : Bool) :
    fixed_exact.product.accumulate_loop ws reader it s e c = accumulateRows ws refs c e s := by
  induction refs generalizing it c e s with
  | nil =>
    obtain ⟨next, step⟩ := feeds
    change reader.next it = .ok (none, next) at step
    rw [fixed_exact.product.accumulate_loop, loop.eq_1]
    simp only [fixed_exact.product.accumulate_loop.body, step, Std.bind_ok,
      Std.uncurry_apply_pair, accumulateRows, Std.bind_assoc, Std.bind_pure]
  | cons ref refs ih =>
    obtain ⟨next, step, more⟩ := feeds
    change reader.next it = .ok (some ref, next) at step
    rw [fixed_exact.product.accumulate_loop, loop.eq_1]
    simp only [fixed_exact.product.accumulate_loop.body, step, Std.bind_ok,
      Std.uncurry_apply_pair, accumulateRows, Std.bind_assoc,
      ExactDecimalRef.parts, Std.lift]
    congr 1
    funext exponent
    congr 1
    funext result
    obtain ⟨r, c'⟩ := result
    cases r with
    | Ok payload =>
      cases payload
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      simpa only [fixed_exact.product.accumulate_loop, fixed_exact.product.accumulate_loop.body,
        core.result.Result.Insts.CoreOpsTry.branch, ExactDecimalRef.parts, Std.lift, Std.bind_ok,
        Std.uncurry_apply_pair, Std.bind_assoc] using ih more c' exponent (xor s ref.negative)
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private abbrev factored := fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace

private theorem factored_rows {refs : List ExactDecimalRef} {rows : List FixedExactDecimal}
    (reads : Reads refs rows) (st : State) :
    accumulateRows factored refs ⟨st.coefficient, st.twos, st.fives⟩ st.exponent st.negative =
      (do
        let out ← accumulate st rows
        match out with
        | none => .ok (.Err .Unrepresentable)
        | some out => factored.finish ⟨out.coefficient, out.twos, out.fives⟩ out.exponent out.negative) := by
  induction reads generalizing st with
  | nil => simp [accumulateRows, accumulate, Std.bind_ok]
  | @cons ref d refs rows read _ ih =>
    change ExactDecimalRef.from_wide d.coefficient d.exponent d.negative = .ok ref at read
    simp only [accumulateRows, accumulate, read, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext parts
    obtain ⟨words, exp, sign⟩ := parts
    simp only [Std.uncurry_apply_pair, Std.bind_assoc]
    congr 1
    funext exponent
    congr 1
    funext res
    obtain ⟨r, c'⟩ := res
    cases r with
    | Ok payload =>
      cases payload
      exact ih ⟨c'.coefficient, exponent, xor st.negative sign, c'.twos, c'.fives⟩
    | Err err => cases err; simp [Std.bind_ok]

private theorem coefficients_append (xs ys : List FixedExactDecimal) :
    coefficients (xs ++ ys) = coefficients xs * coefficients ys := by
  simp [coefficients, List.prod_append]

private theorem coefficients_pos (xs : List FixedExactDecimal)
    (nonzero : ∀ d ∈ xs, coefficientValue d.coefficient ≠ 0) : 0 < coefficients xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (Nat.pos_of_ne_zero (nonzero x List.mem_cons_self))
      (ih fun y mem => nonzero y (List.mem_cons_of_mem _ mem))

private theorem saturating_add_val (a b : U32) :
    (core.num.U32.saturating_add a b).val = min (2 ^ 32 - 1) (a.val + b.val) := by
  change (BitVec.ofNat 32 (min (UScalar.max .U32) (a.val + b.val))).toNat = _
  rw [UScalar.max, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((min_le_left _ _).trans_lt (by decide : 2 ^ 32 - 1 < 2 ^ 32))

private theorem scan_values (p : ArithmeticPremises) {refs : List ExactDecimalRef}
    {rows : List FixedExactDecimal} (reads : Reads refs rows) (bits : U32) :
    ∃ out, scanOperands bits refs = .ok out ∧
      match out with
      | none => ∃ d ∈ rows, coefficientValue d.coefficient = 0
      | some out =>
        (∀ d ∈ rows, coefficientValue d.coefficient ≠ 0) ∧
        ∃ weight : Nat, out.val = min (2 ^ 32 - 1) (bits.val + weight) ∧
          coefficients rows ≤ 2 ^ weight ∧
          (0 < weight → coefficients rows < 2 ^ weight) := by
  induction reads generalizing bits with
  | nil =>
    refine ⟨some bits, rfl, by simp, 0, ?_, by decide, by simp⟩
    exact (min_eq_right (show bits.val ≤ 2 ^ 32 - 1 by scalar_tac)).symm
  | @cons ref d refs rows read _ ih =>
    have h := operand_matches p read
    by_cases zero : coefficientValue d.coefficient = 0
    · have empty : ref.coefficient.val.length = 0 := by
        have := (operand_nonempty h).1
        by_contra ne
        exact this (Nat.pos_of_ne_zero ne) zero
      refine ⟨none, ?_, d, List.mem_cons_self, zero⟩
      simp [scanOperands, ExactDecimalRef.is_zero, core.slice.Slice.is_empty, empty, Std.bind_ok]
    · have positive := (operand_nonempty h).2 zero
      obtain ⟨width, run, _, coeff⟩ := operand_width p read zero
      let cost := if width.val > 1 then width.val else 0
      let next := if width > 1#u32 then core.num.U32.saturating_add bits width else bits
      have nextVal : next.val = min (2 ^ 32 - 1) (bits.val + cost) := by
        by_cases large : width.val > 1
        · simpa [next, cost, show width > 1#u32 from large, large] using saturating_add_val bits width
        · have small : ¬ width > 1#u32 := large
          have bounded : bits.val ≤ 4294967295 := by
            have hbits : bits.val < 2 ^ 32 := bits.hBounds
            omega
          simpa [next, cost, small, large] using bounded
      obtain ⟨out, scan, result⟩ := ih next
      refine ⟨out, ?_, ?_⟩
      · simp only [scanOperands, ExactDecimalRef.is_zero, core.slice.Slice.is_empty,
          show ref.coefficient.length ≠ 0 from Nat.ne_of_gt positive, decide_false,
          Bool.false_eq_true, ↓reduceIte, Std.bind_ok, run]
        exact scan
      · cases out with
        | none =>
          obtain ⟨x, mem, z⟩ := result
          exact ⟨x, List.mem_cons_of_mem _ mem, z⟩
        | some b =>
          obtain ⟨nz, weight, saturated, le, lt⟩ := result
          refine ⟨?_, cost + weight, ?_, ?_, ?_⟩
          · intro x mem
            rcases List.mem_cons.mp mem with rfl | tail
            · exact zero
            · exact nz x tail
          · rw [saturated, nextVal]
            omega
          · have factor : coefficientValue d.coefficient ≤ 2 ^ cost := by
              by_cases large : width.val > 1
              · simpa [cost, large] using coeff.le
              · have equal : width.val = 0 ∨ width.val = 1 := by omega
                rcases equal with h | h <;> simp [cost, h] at coeff ⊢ <;> omega
            rw [show coefficients (d :: rows) = coefficientValue d.coefficient * coefficients rows from rfl,
              pow_add]
            exact Nat.mul_le_mul factor le
          · intro pos
            rw [show coefficients (d :: rows) = coefficientValue d.coefficient * coefficients rows from rfl,
              pow_add]
            by_cases large : width.val > 1
            · have factor : coefficientValue d.coefficient < 2 ^ cost := by simpa [cost, large] using coeff
              have positive := coefficients_pos rows nz
              exact (Nat.mul_lt_mul_of_pos_right factor positive).trans_le (Nat.mul_le_mul_left _ le)
            · have costZero : cost = 0 := ite_eq_right large
              have widthSmall : width.val = 0 ∨ width.val = 1 := by omega
              have one : coefficientValue d.coefficient = 1 := by
                rcases widthSmall with h | h <;> simp [h] at coeff <;> omega
              simpa [one, costZero] using lt (by omega)

private theorem exponent_step (done : List FixedExactDecimal) (d : FixedExactDecimal)
    (e : I128) (value : e.val = exponents done) (size : done.length + 1 ≤ 2 ^ 63) :
    ∃ next, (e + core.convert.num.FromI128I64.from d.exponent : Result I128) = .ok next ∧
      next.val = exponents (done ++ [d]) := by
  have bound := exponents_bound done
  have lo : -(2 ^ 63 : Int) ≤ d.exponent.val := by scalar_tac
  have hi : d.exponent.val < 2 ^ 63 := by scalar_tac
  obtain ⟨next, run, val⟩ := checked (I128.add_spec (x := e)
    (y := core.convert.num.FromI128I64.from d.exponent)
    (by rw [value, core.convert.num.FromI128I64.from_val_eq, I128.min_eq]; omega)
    (by rw [value, core.convert.num.FromI128I64.from_val_eq, I128.max_eq]; omega))
  refine ⟨next, run, ?_⟩
  rw [val, value, core.convert.num.FromI128I64.from_val_eq]
  simp [exponents]

private theorem scalar_read {ty : UScalarTy} (width : Nat)
    (power : 64 * width = ty.numBits)
    (p : ArithmeticPremises) {ref : ExactDecimalRef} {d : FixedExactDecimal}
    (read : DivisionSpec.operand d = .ok ref) (nonzero : coefficientValue d.coefficient ≠ 0)
    (small : coefficientValue d.coefficient < 2 ^ ty.numBits)
    (readWord : Slice U64 → Result (UScalar ty))
    (readCorrect : ∀ words, 0 < words.val.length → words.val.length ≤ width →
      ∃ word, readWord words = .ok word ∧ word.val = wordsValue words.val) :
    ∃ word, readWord ref.coefficient = .ok word ∧ word.val = coefficientValue d.coefficient := by
  obtain ⟨_, _, lower, _⟩ := operand_width p read nonzero
  have bound : ref.coefficient.val.length ≤ width := by
    by_contra! h
    have pow : 2 ^ ty.numBits ≤ 2 ^ (64 * (ref.coefficient.val.length - 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      omega
    exact (not_le_of_gt small) (pow.trans lower)
  have matched := operand_matches p read
  obtain ⟨word, run, value⟩ := readCorrect _ ((operand_nonempty matched).2 nonzero) bound
  exact ⟨word, run, value.trans (operand_words matched)⟩

open DecimalNormalization
open fixed_exact.normalized (Normalization normalize)
open private scalarStripLimit scalarStripLimit_val from NormalizeInstances

private theorem scalar64_normalization (p : ArithmeticPremises) (c : U64) :
    NormalizationLeaves U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization c c.val := by
  constructor
  · simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.is_zero]
    congr 1
    by_cases h : c = 0#u64
    · subst c
      rfl
    · have notVal : c.val ≠ 0 := fun eq => h (UScalar.eq_of_val_eq eq)
      simp [h, notVal]
  · exact fun places _ => pad64_correct (leaves p).multiply p.firstMut c places
  · intro limit nonnegative pos
    let capped := scalarStripLimit limit
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      scalarStripLimit_val limit nonnegative
    obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ :=
      Feelite.TrailingZeros.strip_u64_correct c capped
    obtain ⟨i, widen, iVal⟩ := widenRemoved removed
    let n := core.convert.num.FromU128U64.from out
    have nVal : n.val = out.val := core.convert.num.FromU128U64.from_val_eq out
    refine ⟨.Ok (.Narrow n, i), out.val, removed.val, ?_, value, by omega,
      fun below => stopped (Nat.ne_of_gt pos) (by omega), nVal, iVal, trivial⟩
    simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift, Std.bind_ok,
      ← show capped = IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) from rfl,
      U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      run, Std.bind_ok, Std.uncurry_apply_pair,
      U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, widen]
    rfl

private theorem scalar128_normalization (p : ArithmeticPremises) (c : U128) :
    NormalizationLeaves U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization c c.val := by
  constructor
  · simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.is_zero]
    congr 1
    by_cases h : c = 0#u128
    · subst c
      rfl
    · have notVal : c.val ≠ 0 := fun eq => h (UScalar.eq_of_val_eq eq)
      simp [h, notVal]
  · exact fun places _ => pad128_correct (leaves p).multiply p.firstMut c places
  · intro limit nonnegative pos
    let capped := scalarStripLimit limit
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      scalarStripLimit_val limit nonnegative
    obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ := padding128_extracted p.zeros c capped
    obtain ⟨i, widen, iVal⟩ := widenRemoved removed
    refine ⟨.Ok (.Narrow out, i), out.val, removed.val, ?_, value, by omega,
      fun below => stopped (Nat.ne_of_gt pos) (by omega), rfl, iVal, trivial⟩
    simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift, Std.bind_ok,
      ← show capped = IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) from rfl,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      run, Std.bind_ok, Std.uncurry_apply_pair,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, widen]
    rfl

private theorem scalar_finished {ty : UScalarTy} {inst : Normalization (UScalar ty)}
    {c : UScalar ty} (localProof : NormalizationLeaves inst c c.val) (e : I128) (neg : Bool)
    (range : DistanceFits e.val) :
    ∃ result, normalize inst c e neg = .ok result ∧
      Stored (DivisionCorePremises.normalizeInputValue c.val e neg) result := by
  obtain ⟨res, run, stored, _⟩ := normalize_observes_at_distance
    NormalizeFromLeaves.small NormalizeFromLeaves.large localProof e neg range
    (fun _ => NormalizeFromLeaves.refuse)
  exact ⟨res, run, NormalizeFromLeaves.stored_of stored⟩

private theorem exponent_distance (xs : List FixedExactDecimal) (e : I128)
    (exp : e.val = exponents xs) (size : xs.length ≤ 2 ^ 63) : DistanceFits e.val := by
  have h := exponents_bound xs
  unfold DistanceFits MaxExponent
  omega

private theorem scalar_rows {ty : UScalarTy} (width : Nat) (power : 64 * width = ty.numBits)
    (p : ArithmeticPremises) (ws : ProductWorkspace (UScalar ty))
    (readCorrect : ∀ words, 0 < words.val.length → words.val.length ≤ width →
      ∃ word, ws.from_words words = .ok word ∧ word.val = wordsValue words.val)
    (multiply : ∀ c words, ws.multiply c words =
      (do let w ← ws.from_words words; let v ← c * w; .ok (.Ok (), v)))
    (finish : ∀ c e neg, DistanceFits e.val →
      ∃ result, ws.finish c e neg = .ok result ∧
        Stored (DivisionCorePremises.normalizeInputValue c.val e neg) result)
    {refs : List ExactDecimalRef} {rows : List FixedExactDecimal}
    (reads : Reads refs rows) (done : List FixedExactDecimal)
    (c : UScalar ty) (e : I128) (neg : Bool)
    (coefficient : c.val = coefficients done) (exp : e.val = exponents done) (sgn : neg = sign done)
    (size : (done ++ rows).length ≤ 2 ^ 63)
    (nonzero : ∀ d ∈ done ++ rows, coefficientValue d.coefficient ≠ 0)
    (bound : coefficients (done ++ rows) < 2 ^ ty.numBits) :
    ∃ result, accumulateRows ws refs c e neg = .ok result ∧
      Stored (((done ++ rows).map exactValue).prod) result := by
  induction reads generalizing done c e neg with
  | nil =>
    simp only [List.append_nil] at size ⊢
    obtain ⟨result, run, stored⟩ := finish c e neg (exponent_distance done e exp size)
    refine ⟨result, run, ?_⟩
    rw [product_value]
    simpa only [DivisionCorePremises.normalizeInputValue, signedCoefficient, coefficient, exp, sgn] using stored
  | @cons ref d refs rows read _ ih =>
    have nonzeroD := nonzero d (List.mem_append_right _ List.mem_cons_self)
    have positiveDone : 0 < coefficients done :=
      coefficients_pos done fun x hx => nonzero x (List.mem_append_left _ hx)
    have positiveRest : 0 < coefficients rows :=
      coefficients_pos rows fun x hx => nonzero x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have shape : done ++ d :: rows = (done ++ [d]) ++ rows := by simp
    have value : coefficients (done ++ [d]) = coefficients done * coefficientValue d.coefficient := by
      rw [coefficients_append]
      simp [coefficients]
    have prefixFits : coefficients done * coefficientValue d.coefficient < 2 ^ ty.numBits := by
      rw [shape, coefficients_append, value] at bound
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positiveRest) bound
    have small : coefficientValue d.coefficient < 2 ^ ty.numBits :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ positiveDone) prefixFits
    obtain ⟨word, input, inputValue⟩ := scalar_read width power p read nonzeroD small _ readCorrect
    obtain ⟨next, mulRun, mulValue⟩ := checked (UScalar.mul_spec (x := c) (y := word) (by
      rw [coefficient, inputValue]
      rw [UScalar.max]
      omega))
    obtain ⟨exponent, addRun, exponentValue⟩ := exponent_step done d e exp (by
      rw [List.length_append, List.length_cons] at size
      omega)
    have matched := operand_matches p read
    obtain ⟨result, run, stored⟩ := ih (done ++ [d]) next exponent (xor neg d.negative)
      (by rw [mulValue, coefficient, inputValue, value]) exponentValue (by simp [sign, List.foldl_append, sgn]) (shape ▸ size) (shape ▸ nonzero) (shape ▸ bound)
    refine ⟨result, ?_, shape.symm ▸ stored⟩
    simpa only [accumulateRows, ExactDecimalRef.parts, matched.1, matched.2.1, addRun, multiply,
      input, mulRun, Std.bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair] using run

private theorem scalar_accumulate {I : Type} {ty : UScalarTy} (width : Nat)
    (power : 64 * width = ty.numBits) (p : ArithmeticPremises) (ws : ProductWorkspace (UScalar ty))
    (readCorrect : ∀ words, 0 < words.val.length → words.val.length ≤ width →
      ∃ word, ws.from_words words = .ok word ∧ word.val = wordsValue words.val)
    (multiply : ∀ c words, ws.multiply c words =
      (do let w ← ws.from_words words; let v ← c * w; .ok (.Ok (), v)))
    (finish : ∀ c e neg, DistanceFits e.val →
      ∃ result, ws.finish c e neg = .ok result ∧
        Stored (DivisionCorePremises.normalizeInputValue c.val e neg) result)
    (reader : Iterator I ExactDecimalRef) (it : I)
    {first : ExactDecimalRef} {refs : List ExactDecimalRef} {d : FixedExactDecimal}
    {rows : List FixedExactDecimal} (read : DivisionSpec.operand d = .ok first)
    (reads : Reads refs rows) (feeds : Feeds reader it refs) (size : (d :: rows).length ≤ 2 ^ 63)
    (nonzero : ∀ x ∈ d :: rows, coefficientValue x.coefficient ≠ 0)
    (bound : coefficients (d :: rows) < 2 ^ ty.numBits) :
    ∃ result, fixed_exact.product.accumulate ws reader first it = .ok result ∧
      Stored (((d :: rows).map exactValue).prod) result := by
  have positive := coefficients_pos rows fun x hx => nonzero x (List.mem_cons_of_mem _ hx)
  have small := (Nat.le_mul_of_pos_right (coefficientValue d.coefficient) positive).trans_lt bound
  obtain ⟨word, input, inputValue⟩ := scalar_read width power p read
    (nonzero d List.mem_cons_self) small _ readCorrect
  have matched := operand_matches p read
  let exponent := core.convert.num.FromI128I64.from d.exponent
  have firstExponent : exponent.val = exponents [d] := by
    simp [exponent, core.convert.num.FromI128I64.from_val_eq, exponents]
  obtain ⟨result, run, stored⟩ := scalar_rows width power p ws readCorrect multiply finish reads
    [d] word exponent d.negative (by simpa [coefficients] using inputValue)
    firstExponent (by simp [sign]) size nonzero bound
  refine ⟨result, ?_, stored⟩
  rw [fixed_exact.product.accumulate]
  simp only [ExactDecimalRef.parts, matched.1, matched.2.1, Std.lift, Std.bind_ok,
    Std.uncurry_apply_pair, input, accumulate_loop_uses_yields ws reader feeds]
  exact run

private theorem factored_accumulate {I : Type} (p : ArithmeticPremises)
    (reader : Iterator I ExactDecimalRef) (it : I)
    {first : ExactDecimalRef} {refs : List ExactDecimalRef} {d : FixedExactDecimal}
    {rows : List FixedExactDecimal} (read : DivisionSpec.operand d = .ok first)
    (reads : Reads refs rows) (feeds : Feeds reader it refs) (size : (d :: rows).length ≤ 2 ^ 63)
    (nonzero : ∀ x ∈ d :: rows, coefficientValue x.coefficient ≠ 0) :
    ∃ result, fixed_exact.product.accumulate factored reader first it = .ok result ∧
      Stored (((d :: rows).map exactValue).prod) result := by
  obtain ⟨factors, exacts⟩ := rows_exact p (d :: rows) nonzero
  have product : Product ((d :: rows).map fun x => x.coefficient) factors :=
    ProductDecimalFactors.product_of_exact (List.forall₂_map_left_iff.mpr (exacts.imp fun _ _ h => h.2))
  obtain ⟨⟨c, twos, fives⟩, tail, ⟨split, exactFirst⟩, exactTail, rfl⟩ :=
    List.forall₂_cons_left_iff.mp exacts
  obtain ⟨i, irun, ivalue⟩ := widenRemoved twos
  obtain ⟨j, jrun, jvalue⟩ := widenRemoved fives
  let e := core.convert.num.FromI128I64.from d.exponent
  let st : State := ⟨c, e, d.negative, i, j⟩
  have tracks : Tracks [d] [(c, twos, fives)] st := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp [st, residual]
    · simp [st, e, core.convert.num.FromI128I64.from_val_eq, exponents]
    · simp [st, sign]
    · simpa [st, ProductDecimalFactorsSpec.twos] using ivalue
    · simpa [st, ProductDecimalFactorsSpec.fives] using jvalue
    · simpa [ProductDecimalFactorsSpec.twos] using exactFirst.twos
    · simpa [ProductDecimalFactorsSpec.fives] using exactFirst.fives
  have m := operand_matches p read
  have len : first.coefficient.val.length ≤ 4 := by
    obtain ⟨_, _, _, _, contents⟩ := m
    rw [contents, List.length_take, d.coefficient.property]
    exact Nat.min_le_right _ _
  obtain ⟨word, input, inputValue⟩ := DivisionQuantumScalarWidth.read_uint256_correct first.coefficient len
  have same : word = d.coefficient :=
    coefficientValue_injective (inputValue.trans (operand_words m))
  subst word
  have start :
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.from_words
        first.coefficient = .ok ⟨c, i, j⟩ := by
    simp only [fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.from_words,
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read, input, split,
      Std.bind_ok, Std.uncurry_apply_pair, irun, jrun]
  obtain ⟨final, run, correct⟩ := accumulate_tracks p rows tail [d] [(c, twos, fives)] st
    tracks exactTail (by simpa [Nat.add_comm] using size)
  have execution : fixed_exact.product.accumulate factored reader first it = (do
      let out ← accumulate st rows
      match out with
      | none => .ok (.Err .Unrepresentable)
      | some out => factored.finish ⟨out.coefficient, out.twos, out.fives⟩ out.exponent out.negative) := by
    rw [fixed_exact.product.accumulate]
    simp only [ExactDecimalRef.parts, m.1, m.2.1, Std.lift, Std.bind_ok,
      Std.uncurry_apply_pair, start, accumulate_loop_uses_yields factored reader feeds]
    exact factored_rows reads st
  rw [execution, run, Std.bind_ok]
  cases final with
  | none =>
    obtain ⟨front, back, parts, wide⟩ := correct
    exact ⟨_, rfl, refused _ _ product (product.prefixOverflow front back parts wide)⟩
  | some out =>
    exact finish_factored_stored p (d :: rows) ((c, twos, fives) :: tail) out correct product size

private theorem zero_stored (p : ArithmeticPremises) (rows : List FixedExactDecimal)
    (zero : ∃ d ∈ rows, coefficientValue d.coefficient = 0) :
    ∃ result, zeroProduct = .ok result ∧ Stored (rows.map exactValue).prod result := by
  have value : (rows.map exactValue).prod = 0 := by
    obtain ⟨d, mem, z⟩ := zero
    exact List.prod_eq_zero (List.mem_map.mpr ⟨d, mem, (DivisionProof.exactValue_zero_iff d).2 z⟩)
  rw [value]
  simpa [zeroProduct, DivisionCorePremises.normalizeInputValue, DivisionSpec.decimalValue] using
    scalar_finished (scalar64_normalization p 0#u64) 0#i128 false (by unfold DistanceFits MaxExponent; decide +kernel)

private theorem selected_stored {I : Type} (p : ArithmeticPremises)
    (reader : Iterator I ExactDecimalRef) (it : I) {first : ExactDecimalRef} {refs : List ExactDecimalRef}
    {d : FixedExactDecimal} {rows : List FixedExactDecimal} (read : DivisionSpec.operand d = .ok first)
    (reads : Reads refs rows) (feeds : Feeds reader it refs) (size : (d :: rows).length ≤ 2 ^ 63)
    (bits : U32) (nonzero : ∀ x ∈ d :: rows, coefficientValue x.coefficient ≠ 0)
    (weight : Nat) (total : bits.val = min (2 ^ 32 - 1) weight)
    (bound : coefficients (d :: rows) ≤ 2 ^ weight)
    (strict : 0 < weight → coefficients (d :: rows) < 2 ^ weight) :
    ∃ result, selectedProduct reader first it bits = .ok result ∧
      Stored (((d :: rows).map exactValue).prod) result := by
  have fits (n : Nat) (positive : 0 < n) (small : bits.val ≤ n) (narrow : n ≤ 128) :
      coefficients (d :: rows) < 2 ^ n := by
    have wt : weight ≤ n := by omega
    by_cases zero : weight = 0
    · rw [zero, pow_zero] at bound
      exact bound.trans_lt (one_lt_pow₀ (by decide) (by omega))
    · exact (strict (Nat.pos_of_ne_zero zero)).trans_le (Nat.pow_le_pow_right (by decide) wt)
  unfold selectedProduct
  rw [DivisionProof.width_for_bits_correct, Std.bind_ok]
  by_cases narrow : bits.val ≤ 64
  · rw [ite_eq_left narrow]
    exact scalar_accumulate 1 rfl p U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace
      DivisionQuantumScalarWidth.read_u64_correct (fun _ _ => rfl)
      (fun c e neg range => scalar_finished (scalar64_normalization p c) e neg range)
      reader it read reads feeds size nonzero (fits 64 (by decide) narrow (by decide))
  · rw [ite_eq_right narrow]
    by_cases medium : bits.val ≤ 128
    · rw [ite_eq_left medium]
      exact scalar_accumulate 2 rfl p U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace
        DivisionQuantumScalarWidth.read_u128_correct (fun _ _ => rfl)
        (fun c e neg range => scalar_finished (scalar128_normalization p c) e neg range)
        reader it read reads feeds size nonzero (fits 128 (by decide) medium (by decide))
    · rw [ite_eq_right medium]
      exact factored_accumulate p reader it read reads feeds size nonzero

theorem stored_from_yields (p : ExactProductSpec.Premises) {I : Type}
    (reader : Iterator I ExactDecimalRef) (copy : core.clone.Clone I)
    (it : I) (first : ExactDecimalRef) (refs : List ExactDecimalRef)
    (d : FixedExactDecimal) (rows : List FixedExactDecimal)
    (read : DivisionSpec.operand d = .ok first) (reads : Reads refs rows)
    (cloned : ∀ rest, reader.next it = .ok (some first, rest) →
      ∃ copied, copy.clone rest = .ok copied ∧ Feeds reader copied refs)
    (feeds : Feeds reader it (first :: refs)) (size : rows.length < 2 ^ 63) :
    ∃ result, fixed_exact.product.fixed_product reader copy it = .ok result ∧
      Stored (((d :: rows).map exactValue).prod) result := by
  obtain ⟨rest, next, tail⟩ := feeds
  change reader.next it = .ok (some first, rest) at next
  obtain ⟨once, onceRun, onceFeeds⟩ := p.2.1 first
  obtain ⟨copied, cloneRun, copiedFeeds⟩ := cloned rest next
  obtain ⟨chain, chainRun, chainFeeds⟩ := p.2.2 reader once copied [first] refs onceFeeds copiedFeeds
  have all : Reads (first :: refs) (d :: rows) := .cons read reads
  obtain ⟨bits, scanned, value⟩ := scan_values p.1 all 0#u32
  simp only [fixed_exact.product.fixed_product, next, Std.bind_ok, Std.uncurry_apply_pair,
    onceRun, cloneRun, chainRun]
  rw [scan_uses_yields reader chain rest first 0#u32 (first :: refs) chainFeeds, scanned]
  simp only [Std.bind_ok]
  cases bits with
  | none => exact zero_stored p.1 _ value
  | some bits =>
    obtain ⟨nz, weight, total, bound, strict⟩ := value
    exact selected_stored p.1 reader rest read reads tail (by simpa [List.length_cons] using Nat.succ_le_of_lt size)
      bits nz weight (by simpa using total) bound strict

open private operands from ExactProductControl

private theorem model_yields (p : ArithmeticPremises) (rows : List FixedExactDecimal) :
    ∃ refs, Feeds operands rows refs ∧ Reads refs rows := by
  induction rows with
  | nil => exact ⟨[], ⟨[], rfl⟩, .nil⟩
  | cons d rows ih =>
    obtain ⟨refs, feeds, reads⟩ := ih
    obtain ⟨ref, run, _⟩ := read_operand p d
    refine ⟨ref :: refs, ⟨rows, ?_, feeds⟩, .cons run reads⟩
    change (do let ref ← DivisionSpec.operand d; .ok (some ref, rows)) = .ok (some ref, rows)
    rw [run, Std.bind_tc_ok]

theorem statement : Statement := by
  intro p first rest size
  obtain ⟨ref, read, _⟩ := read_operand p.1 first
  obtain ⟨refs, feeds, reads⟩ := model_yields p.1 rest
  have next : operands.next (first :: rest) = .ok (some ref, rest) := by
    change (do let ref ← DivisionSpec.operand first; .ok (some ref, rest)) = .ok (some ref, rest)
    rw [read, Std.bind_tc_ok]
  have clones tail (head : operands.next (first :: rest) = .ok (some ref, tail)) :
      ∃ copied, ok tail = .ok copied ∧ Feeds operands copied refs := by
    have same : rest = tail := (Prod.mk.inj (Result.ok_injective (next.symm.trans head))).2
    subst tail
    exact ⟨rest, rfl, feeds⟩
  have input : Feeds operands (first :: rest) (ref :: refs) := ⟨rest, next, feeds⟩
  obtain ⟨r, run, stored⟩ := stored_from_yields p operands { clone := ok } (first :: rest)
    ref refs first rest read reads clones input size
  unfold fixedProduct
  rw [run, Std.bind_ok]
  cases r with
  | Ok value =>
    simp only [DivisionEquiv.into_fixed_eq_toFixed, Std.bind_ok]
    exact ⟨_, rfl, stored⟩
  | Err err => exact ⟨_, rfl, stored⟩

end
end Feelite.ExactProduct
