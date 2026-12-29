import NumberMagnitude

namespace Feelite.NumberParts

open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open NumberMagnitude (Contracts unsignedAt)
open NumberScale (V)
open OrderRestatementView NumberCompareTarget
open feelite.feelite_decnum.fixed_exact.normalized

def SignedI8Order : Prop :=
  ∀ a b : I8, core.cmp.impls.OrdI8.cmp a b = compare a.val b.val

def exact_decimal_order_correct : Prop :=
  NumberMagnitude.Contracts → ∀ (a b : FixedExactDecimal),
    let run : Result I8 := do
      let x ← operand a
      let y ← operand b
      feelite.feelite_decnum.fixed_compare.exact_decimal_order x y
    ∃ out, run = .ok out ∧ out.val = expectedSign a b

def narrowOperand (words : Array U64 2#usize) (e : I32) (neg : Bool) : FixedExactDecimal :=
  { coefficient := Array.make 4#usize (words.val ++ [0#u64, 0#u64])
    exponent := ⟨BitVec.ofInt 64 e.val⟩
    negative := neg }

def NarrowOrderTarget : Prop :=
  ∀ (a : Array U64 2#usize) (ae : I32) (an : Bool)
    (b : Array U64 2#usize) (be : I32) (bn : Bool), ∃ out : I8,
    feelite.feelite_decnum.fixed_compare.narrow_decimal_order (a, ae, an) (b, be, bn) = .ok out ∧
      out.val = expectedSign (narrowOperand a ae an) (narrowOperand b be bn)

def NumberCompareNarrowPath : Prop :=
  ∀ a b : feelite.number.NarrowNumber,
    feelite.number.Number.compare (.Narrow a) (.Narrow b) =
      feelite.feelite_decnum.fixed_compare.narrow_decimal_order
        (a.coefficient, a.exponent, narrowNegative a.flags)
        (b.coefficient, b.exponent, narrowNegative b.flags)

def NumberCompareGeneralPath : Prop :=
  ∀ a b : feelite.number.Number, ¬ (IsNarrow a ∧ IsNarrow b) →
    feelite.number.Number.compare a b = (do
      let x ← feelite.number.Number.exact_operand_ref a
      let y ← feelite.number.Number.exact_operand_ref b
      feelite.feelite_decnum.fixed_compare.exact_decimal_order x y)

theorem number_compare_narrow_path : NumberCompareNarrowPath := by
  intro a b
  obtain ⟨fa, ea, ca⟩ := a
  obtain ⟨fb, eb, cb⟩ := b
  cases fa <;> cases fb <;>
    simp only [feelite.number.Number.compare, feelite.number.NarrowFlags.negative,
      narrowNegative, Std.bind_ok]

theorem number_compare_general_path : NumberCompareGeneralPath := by
  intro a b hw
  cases a <;> cases b
  · exact (hw ⟨trivial, trivial⟩).elim
  all_goals rfl

def signedAt (q : Int) (x : Uint256) (e : I64) (negative : Bool) : Int :=
  if negative then -(unsignedAt q x e : Int) else (unsignedAt q x e : Int)

private theorem sign_monotone : Monotone Int.sign := by
  intro a b hab
  by_cases hb : b < 0
  · have ha : a < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_neg_one_of_neg hb]
  by_cases ha : 0 < a
  · have hbp : 0 < b := by omega
    rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hbp]
  have h1 : Int.sign a ≤ 0 := Int.sign_nonpos_iff.mpr (by omega)
  have h2 : 0 ≤ Int.sign b := Int.sign_nonneg_iff.mpr (by omega)
  omega

private theorem sign_bounds (z : Int) : -1 ≤ Int.sign z ∧ Int.sign z ≤ 1 := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem unit_sign_mul (s m : I8) (z : Int) (hs : s.val = 1 ∨ s.val = -1)
    (hm : m.val = Int.sign z) : ∃ out : I8, (s * m : Result I8) = .ok out ∧ out.val = s.val * Int.sign z := by
  have hb := sign_bounds z
  have hprod : -1 ≤ s.val * m.val ∧ s.val * m.val ≤ 1 := by
    rcases hs with h | h <;> rw [h, hm] <;> omega
  obtain ⟨out, hr, hv⟩ := NumberScale.ok_of_spec (I8.mul_spec (x := s) (y := m)
    (by rw [I8.min_eq]; omega) (by rw [I8.max_eq]; omega))
  exact ⟨out, hr, by rw [hv, hm]⟩

private theorem negative_flag_of_value_negative (q : Int) (x : Uint256) (e : I64)
    (negative : Bool) (h : signedAt q x e negative < 0) : negative = true := by
  cases negative with
  | false => simp [signedAt] at h; omega
  | true => rfl

private theorem nonnegative_flag_of_value_positive (q : Int) (x : Uint256) (e : I64)
    (negative : Bool) (h : 0 < signedAt q x e negative) : negative = false := by
  cases negative with
  | false => rfl
  | true => simp [signedAt] at h; omega

theorem coefficientValue_append (xs ys : List U64) :
    coefficientValue (xs ++ ys) =
      coefficientValue xs + (2 ^ 64) ^ xs.length * coefficientValue ys := by
  induction xs with
  | nil => simp [coefficientValue]
  | cons x xs ih =>
    change x.val + 2 ^ 64 * coefficientValue (xs ++ ys) =
      x.val + 2 ^ 64 * coefficientValue xs + (2 ^ 64) ^ (xs.length + 1) * coefficientValue ys
    rw [ih, pow_succ]
    ring

theorem coefficientValue_zeros (width : Nat) :
    coefficientValue (List.replicate width 0#u64) = 0 := by
  induction width with
  | zero => rfl
  | succ n ih =>
    change 0 + 2 ^ 64 * coefficientValue (List.replicate n 0#u64) = 0
    rw [ih, Nat.mul_zero, Nat.zero_add]

private theorem coefficientValue_nonzero_of_mem {xs : List U64} {last : U64}
    (mem : last ∈ xs) (nz : last.val ≠ 0) : coefficientValue xs ≠ 0 := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    change x.val + 18446744073709551616 * coefficientValue xs ≠ 0
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih mem
      omega

theorem trim_operand_words {search : ExactComparisonPremiseModels.RPositionFn}
    (h : ExactComparisonPremiseModels.RPositionPremise search) (s : Slice U64)
    (bound : s.val.length ≤ 4) :
    ∃ used : Usize,
      Std.bind (search ⟨s, 0⟩)
        (fun (o, _) => match o with | none => .ok 0#usize | some i => i + 1#usize) = .ok used ∧
      used.val ≤ s.val.length ∧ coefficientValue (s.val.take used.val) = coefficientValue s.val ∧
      (used.val = 0 ↔ coefficientValue s.val = 0) := by
  let f : Option Usize → Result Usize := fun o =>
    match o with | none => .ok 0#usize | some i => i + 1#usize
  obtain ⟨used, modelRun, len, drop, last⟩ :=
    _root_.Feelite.SliceSearch.nonzeroFromBack_used f (bound := 4) rfl (fun _ _ => rfl) s bound
  obtain ⟨⟨o, next⟩, model⟩ := _root_.Feelite.SliceSearch.nonzeroFromBack_ok s.val.length ⟨s, 0⟩
  obtain ⟨rest, run⟩ := h ⟨s, 0⟩ rfl (by change s.val.length ≤ 8; omega) o next model
  have value : coefficientValue (s.val.take used.val) = coefficientValue s.val := by
    conv_rhs => rw [← List.take_append_drop used.val s.val]
    rw [coefficientValue_append, drop, coefficientValue_zeros, Nat.mul_zero, Nat.add_zero]
  refine ⟨used, ?_, len, value, ?_⟩
  · rw [run, Std.bind_ok]
    rw [model, Std.bind_ok] at modelRun
    exact modelRun
  · rw [← value]
    constructor
    · intro zero
      simp [zero, coefficientValue]
    · intro zero
      by_contra nonzero
      have ht : s.val.take used.val ≠ [] := by
        intro empty
        have hlen := congrArg List.length empty
        simp [Nat.min_eq_left len] at hlen
        omega
      let w := (s.val.take used.val).getLast ht
      have get : (s.val.take used.val).getLast? = some w := List.getLast?_eq_some_getLast ht
      exact coefficientValue_nonzero_of_mem (List.getLast_mem ht) (last w get) zero

private theorem build_operand {search : ExactComparisonPremiseModels.RPositionFn}
    (h : ExactComparisonPremiseModels.RPositionPremise search) (s : Slice U64) (e : I64) (negative : Bool)
    (bound : s.val.length ≤ 4) (integerWords : Result Usize)
    (integer : integerWords = Std.bind (search ⟨s, 0⟩)
      (fun (o, _) => match o with | none => .ok 0#usize | some i => i + 1#usize)) :
    ∃ o : ExactDecimalRef,
      (Std.bind integerWords (fun used =>
        Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨used⟩ s)
          (fun coeff => .ok ⟨coeff, e, negative⟩))) = .ok o ∧
      o.exponent = e ∧ o.negative = negative ∧ o.coefficient.val.length ≤ s.val.length ∧
      coefficientValue o.coefficient.val = coefficientValue s.val ∧
      (o.coefficient.val.length = 0 ↔ coefficientValue s.val = 0) := by
  obtain ⟨used, run, len, value, zero⟩ := trim_operand_words h s bound
  obtain ⟨words, read, range, _⟩ :=
    NumberScale.ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨used⟩ s len)
  rw [integer, run, Std.bind_ok, read, Std.bind_ok]
  rw [List.slice_zero_j] at range
  have width : words.val.length = used.val := by rw [range, List.length_take, Nat.min_eq_left len]
  exact ⟨⟨words, e, negative⟩, rfl, rfl, rfl, by simpa only [width] using len,
    by simpa only [range] using value, by simpa only [width] using zero⟩


theorem operand_of_words (h : Contracts) (s : Slice U64) (e : I64) (negative : Bool)
    (bound : s.val.length ≤ 4) :
    ∃ o : ExactDecimalRef, ExactDecimalRef.from_words s e negative = .ok o ∧
      o.exponent = e ∧ o.negative = negative ∧ o.coefficient.val.length ≤ s.val.length ∧
      coefficientValue o.coefficient.val = coefficientValue s.val ∧
      (o.coefficient.val.length = 0 ↔ coefficientValue s.val = 0) := by
  have integer : payload.integer_words s = Std.bind (NumberMagnitude.extractedRPosition ⟨s, 0⟩)
      (fun (o, _) => match o with | none => .ok 0#usize | some i => i + 1#usize) := by
    unfold payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    congr 1
    funext pair
    rcases pair with ⟨o, _⟩
    cases o <;> rfl
  exact build_operand h.rPosition s e negative bound _ integer

theorem exact_operand_ref_correct (h : Contracts) (reads : WideReads) (n : feelite.number.Number) :
    let d := (stored n).1
    ∃ o : ExactDecimalRef, feelite.number.Number.exact_operand_ref n = .ok o ∧
      o.exponent = d.exponent ∧ o.negative = d.negative ∧ o.coefficient.val.length ≤ 4 ∧
      coefficientValue o.coefficient.val = coefficientValue d.coefficient.val ∧
      (o.coefficient.val.length = 0 ↔ coefficientValue d.coefficient.val = 0) := by
  cases n with
  | Narrow n =>
    let e := core.convert.num.FromI64I32.from n.exponent
    let neg := narrowNegative n.flags
    let words := n.coefficient.to_slice
    have bound : words.val.length ≤ 4 := by
      rw [Array.val_to_slice, n.coefficient.property]
      decide
    obtain ⟨o, run, exponent, negative, width, value, zero⟩ :=
      operand_of_words h words e neg bound
    have flags : feelite.number.NarrowFlags.negative n.flags = .ok neg := by
      unfold neg
      cases n.flags <;> rfl
    have coeff : coefficientValue (stored (.Narrow n)).1.coefficient.val =
        coefficientValue words.val := by
      change coefficientValue (Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])).val = _
      rw [Array.make_val _ _ (by simp [n.coefficient.property]), coefficientValue_append, Array.val_to_slice]
      rfl
    refine ⟨o, ?_, exponent, negative, width.trans bound, value.trans coeff.symm, ?_⟩
    · unfold feelite.number.Number.exact_operand_ref
      simp only [Std.lift, Std.bind_ok, flags]
      change ExactDecimalRef.from_narrow n.coefficient e neg = .ok o
      unfold ExactDecimalRef.from_narrow
      simp only [Std.lift, Std.bind_ok]
      exact run
    · simpa only [coeff] using zero
  | Wide p =>
    let d := p.val.numeric
    let words := d.coefficient.to_slice
    have bound : words.val.length ≤ 4 := by
      rw [Array.val_to_slice, d.coefficient.property]
      decide
    obtain ⟨o, run, exponent, negative, width, value, zero⟩ :=
      operand_of_words h words d.exponent d.negative bound
    refine ⟨o, ?_, exponent, negative, width.trans bound, ?_, ?_⟩
    · unfold feelite.number.Number.exact_operand_ref
      change Std.bind (deref p) _ = .ok o
      rw [reads p, Std.bind_ok]
      change FixedExactDecimal.as_operand d = .ok o
      unfold FixedExactDecimal.as_operand ExactDecimalRef.from_wide
      simp only [Std.lift, Std.bind_ok]
      exact run
    · simpa only [Array.val_to_slice, words, stored, d] using value
    · simpa only [Array.val_to_slice, words, stored, d] using zero


theorem comparisonSign_expected (a b : FixedExactDecimal) :
    NumberMagnitude.comparisonSign (coefficientValue a.coefficient.val) a.exponent a.negative
      (coefficientValue b.coefficient.val) b.exponent b.negative = expectedSign a b := by
  unfold NumberMagnitude.comparisonSign expectedSign NumberCompareTarget.numeratorAt
  simp only [NumberMagnitude.signedMagnitude, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  cases a.negative <;> cases b.negative <;> simp [neg_mul]

#print axioms sign_monotone
#print axioms sign_bounds
#print axioms unit_sign_mul
#print axioms negative_flag_of_value_negative
#print axioms nonnegative_flag_of_value_positive

end Feelite.NumberParts
