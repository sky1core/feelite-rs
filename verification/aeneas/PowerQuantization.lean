import RoundedPowerQuantizeProof
import RoundedPowerStageBoundDigits

namespace Feelite.PowerQuantization

open Aeneas Aeneas.Std Result
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint)
open RoundedPowerExtracted (Denotes quantizeModel appendAll prefix_spec overflow_spec)
open RoundedPowerBracket (Endpoint)

noncomputable section

open DivisionProof (checked)
open RoundedPowerStageBoundDigits (AnyFor extractedAny any_ne_byte)

private theorem zero :
    rounded_power.ZERO = feelite_decnum.rounded_power.ZERO := by
  unfold rounded_power.ZERO feelite_decnum.rounded_power.ZERO
  rfl

private theorem append (c : Uint256) (d : U8) :
    rounded_power.append_bounded c d = feelite_decnum.rounded_power.append_bounded c d := rfl

private theorem bounds (q : I64) :
    -(2^63 : ℤ) ≤ q.val ∧ q.val < 2^63 := by scalar_tac

private theorem cast (q : I64) :
    core.convert.num.FromI128I64.from q = IScalar.cast .I128 q := by
  have := bounds q
  apply IScalar.eq_of_val_eq
  rw [core.convert.num.FromI128I64.from_val_eq, IScalar.cast_val_eq]
  change q.val = Int.bmod q.val (2 ^ 64)
  symm
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem shift_ok (b : Bound) (q : I64) (h : |b.exp.val| ≤ 2 ^ 100) :
    ∃ shift : I128, (b.exp - IScalar.cast .I128 q : Result I128) = .ok shift ∧
      shift ≠ IScalar.min .I128 := by
  have val : (IScalar.cast .I128 q).val = q.val := by
    rw [← cast, core.convert.num.FromI128I64.from_val_eq]
  have := bounds q
  have within := abs_le.mp h
  have lo : I128.min = -2 ^ 127 := by scalar_tac
  have hi : I128.max = 2 ^ 127 - 1 := by scalar_tac
  obtain ⟨shift, run, eq⟩ := checked (I128.sub_spec (x := b.exp)
    (y := IScalar.cast .I128 q) (by rw [val]; omega) (by rw [val]; omega))
  refine ⟨shift, run, fun hm => ?_⟩
  rw [val] at eq
  rw [eq, IScalar.min_IScalarTy_I128_eq] at hm
  omega

private theorem cut_range {n : Usize} {d : I128}
    (pos : 0 < d.val) (bound : ¬ d > UScalar.hcast .I128 n) :
    0 < (IScalar.hcast .Usize d).val ∧ (IScalar.hcast .Usize d).val ≤ n.val := by
  have len : (UScalar.hcast IScalarTy.I128 n).val = n.val := by
    have cap := RoundedPowerExtracted.usize_lt
    have hn : n.val ≤ Usize.max := by scalar_tac
    rw [UScalar.hcast_val_eq]
    change Int.bmod (n.val : Int) (2 ^ 128) = _
    apply Int.bmod_eq_of_le_mul_two <;> omega
  have small := mt (IScalar.lt_equiv _ _).mpr bound
  rw [len] at small
  have width : (n.val : ℤ) < 2 ^ UScalarTy.Usize.numBits := by exact_mod_cast n.hBounds
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem earlier (test : AnyFor extractedAny) (s : Slice U8)
    (i : Usize) (h : i.val ≤ s.val.length) :
    ∃ t rest, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        s { «end» := i } = .ok t ∧
      extractedAny Bound.quantize.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool
        ⟨t, 0⟩ () = .ok ((s.val.take i.val).any (· != 0#u8), rest) := by
  obtain ⟨t, run, eq, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i⟩ s h)
  obtain ⟨rest, found⟩ := any_ne_byte 0#u8 test
    Bound.quantize.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool (fun _ => rfl) t
  refine ⟨t, rest, ?_, ?_⟩
  · rwa [Slice.index_SliceIndexRangeToUsizeSliceInst]
  · simpa only [eq, List.slice_zero_j] using found

private theorem same_loop (it : RoundedPowerExtracted.DigitIter) (c : Uint256) :
    rounded_power.quantize_loop1 it c = rounded_power.quantize_loop0 it c := rfl

private theorem fold (s : Slice U8) (c : Uint256) :
    rounded_power.quantize_loop0 ⟨⟨s, 0⟩⟩ c = appendAll c s.val.reverse := by
  generalize h : s.val.reverse = xs
  induction xs generalizing s c with
  | nil =>
    have empty : ¬ 0 < s.val.length := by simp [List.reverse_eq_nil_iff.mp h]
    have back : core.slice.iter.IteratorSliceIter.next_back
        (⟨s, 0⟩ : core.slice.iter.Iter U8) = .ok (none, ⟨s, 0⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      exact dite_eq_right empty
    rw [rounded_power.quantize_loop0, rounded_power.quantize_loop0_loop, loop.eq_1]
    simp only [rounded_power.quantize_loop0_loop.body, Std.uncurry_apply_pair,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, back, Std.bind_ok,
      appendAll]
  | cons x xs ih =>
    have shape : s.val = xs.reverse ++ [x] := by
      simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse h
    have pos : 0 < s.val.length := by simp [shape]
    obtain ⟨⟨o, ⟨t, i⟩⟩, back, last, taken, idx⟩ := checked
      (core.slice.iter.IteratorSliceIter.next_back.spec (⟨s, 0⟩ : core.slice.iter.Iter U8) pos)
    change i = 0 at idx
    subst i
    have hx : o = some x := by simpa [shape] using last
    subst o
    have tail : t.val.reverse = xs := by
      have ht : t.val = xs.reverse := by simpa [shape] using taken
      rw [ht, List.reverse_reverse]
    rw [rounded_power.quantize_loop0, rounded_power.quantize_loop0_loop, loop.eq_1]
    simp only [rounded_power.quantize_loop0_loop.body, Std.uncurry_apply_pair,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, back, Std.bind_ok,
      append, appendAll]
    rw [Std.bind_assoc]
    congr 1
    funext coeff
    rw [Std.bind_ok]
    exact ih t coeff tail

theorem quantize (test : AnyFor extractedAny)
    (b : Bound) (q : I64) (limit : Uint256)
    (len : b.len.val ≤ b.digits.val.length) (width : |b.exp.val| ≤ 2 ^ 100) :
    Bound.quantize b q limit = quantizeModel b q limit := by
  obtain ⟨shift, sub, notMin⟩ := shift_ok b q width
  obtain ⟨digits, prefixCall, val⟩ := prefix_spec b len
  have size : digits.val.length = b.len.val := by
    rw [val, List.length_take, Nat.min_eq_left len]
  have over := overflow_spec b width
  by_cases big : 38 < b.exp.val + b.len.val
  · simp only [Bound.quantize, quantizeModel, over, Std.bind_ok, decide_eq_true big, ↓reduceIte]
  simp only [Bound.quantize, quantizeModel, over, Std.bind_ok, decide_eq_false big,
    Bool.false_eq_true, ↓reduceIte, lift, cast, sub, prefixCall, zero,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, same_loop, fold]
  by_cases pos : shift ≥ 0#i128
  · simp only [pos, ↓reduceIte]
  simp only [pos, ↓reduceIte]
  obtain ⟨d, negate, valD⟩ := checked (IScalar.neg_step shift notMin)
  have neg : (-. shift : Result I128) = .ok d := negate
  simp only [neg, Std.bind_ok]
  by_cases far : d > UScalar.hcast .I128 b.len
  · simp only [far, ↓reduceIte]
  let cut := IScalar.hcast UScalarTy.Usize d
  have dpos : 0 < d.val := by
    have := mt (IScalar.le_equiv _ _).mpr pos
    rw [show (0#i128).val = 0 from rfl] at this
    omega
  have valid : 0 < cut.val ∧ cut.val ≤ b.len.val := cut_range dpos far
  obtain ⟨tail, index, rest, _⟩ := checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨cut⟩ digits
      (by change cut.val ≤ digits.val.length; rw [size]; exact valid.2))
  have one : (1#usize).val = 1 := rfl
  obtain ⟨below, pred, low, _⟩ := checked
    (Usize.sub_spec (x := cut) (y := 1#usize) (by rw [one]; omega))
  obtain ⟨half, read, _⟩ := checked
    (Slice.index_usize_spec b.digits below (by change below.val < b.digits.val.length; omega))
  obtain ⟨head, restIt, front, any⟩ := earlier test digits below (by omega)
  simp only [far, ↓reduceIte, ← show cut = IScalar.hcast .Usize d from rfl,
    Slice.index_SliceIndexRangeFromUsizeSliceInst, index, Std.bind_ok,
    rest, pred, read, front, any]
  congr 1
  funext coeff
  congr 1
  funext word
  by_cases gt : half > 5#u8
  case' pos =>
    simp only [gt, decide_true, Bool.true_or, ↓reduceIte, RoundedPowerWords.one]
  case' neg =>
    simp only [gt, decide_false, Bool.false_or, ↓reduceIte]
    by_cases eq : half = 5#u8
    case' pos =>
      simp only [eq, decide_true, Bool.true_and, ↓reduceIte]
      cases (word &&& 1#u64 != 0#u64) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, RoundedPowerWords.one, Std.uncurry_apply_pair]
    case' neg =>
      simp only [eq, decide_false, Bool.false_and, ↓reduceIte, RoundedPowerWords.one]
  all_goals
    congr 1
    funext bump
    cases bump <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨_, _⟩
    simp only [Std.uncurry_apply_pair, Std.bind_ok]

open RoundedPowerExtracted (Image WordPremises limbs quantize_model MultiplyInputs
  standalone staged reciprocalModel convertModel)
open RoundedPowerQuantize (quantized)

theorem image (test : AnyFor extractedAny) (w : WordPremises) (b : Bound)
    (e : Endpoint) (s : ℕ) (q : I64) (limit : Uint256)
    (h : Denotes b e) (hs : s ≤ 38) (hq : q.val = -(s : ℤ))
    (hl : limbs limit.val = 10 ^ (38 + s)) (hx : |e.exponent| ≤ 2 ^ 100) :
    ∃ r, Bound.quantize b q limit = .ok r ∧
      Image r (quantized s e.coefficient e.exponent) := by
  rw [quantize test b q limit h.range.2 (h.exponent.symm ▸ hx)]
  exact quantize_model w.multiply w.add w.compare b e s q limit h hs hq hl hx

private theorem same (p q : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 p q = .ok (decide (p.val = q.val)) := by
  obtain ⟨r, run, eq⟩ := checked
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 p q
      (by intro x y; simp [WP.spec_ok]))
  rw [run]
  congr 1
  rw [Slice.eq_iff] at eq
  exact Bool.eq_iff_iff.mpr (eq.trans (Iff.of_eq decide_eq_true_eq).symm)

theorem convert {T0 : Type} (inst : core.ops.function.FnMut T0 Bound RoundedEndpoint)
    (lo hi : Bound) (image : T0) :
    rounded_power.convert_bracket inst lo hi image = convertModel inst lo hi image := by
  unfold rounded_power.convert_bracket convertModel
  congr 1
  funext ⟨lower, st⟩
  simp only [Std.uncurry_apply_pair]
  by_cases h : lo.exp = hi.exp
  · simp only [h, ↓reduceIte, same, Std.bind_assoc, Std.bind_ok]
  · simp only [h, ↓reduceIte, Std.bind_ok, Bool.false_eq_true]

theorem raw {T0 : Type} (inst : core.ops.function.FnMut T0 Bound RoundedEndpoint)
    (lo hi : Bound) (image : T0) :
    (do
      let (rp, _) ← rounded_power.convert_bracket inst lo hi image
      ok rp) = rounded_power.convert_bracket_raw inst lo hi image := by
  unfold rounded_power.convert_bracket rounded_power.convert_bracket_raw
  rw [Std.bind_assoc]
  congr 1
  funext ⟨lower, st⟩
  simp only [Std.uncurry_apply_pair]
  by_cases exp : lo.exp = hi.exp
  case' pos =>
    simp only [exp, ↓reduceIte, Std.bind_assoc]
    congr 1
    funext p
    congr 1
    funext q
    congr 1
    funext b
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok,
      Std.uncurry_apply_pair, Std.bind_pure]
  case' neg => simp only [exp, ↓reduceIte, Std.bind_assoc]
  all_goals
    congr 1
    funext ⟨upper, _⟩
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok, Std.bind_pure]

theorem control (test : AnyFor extractedAny)
    (multiply : ∀ (self : Bound) (rhs : Option Bound) (up : Bool) (ring : Slice U8) (a b : Endpoint)
    (out : feelite_decnum.rounded_power.Bound) (ring1 : Slice U8),
      MultiplyInputs self rhs ring a b →
      RoundedPowerMultiplySpec.multiplyAssign (standalone self) (rhs.map standalone) up ring =
        .ok (out, ring1) →
      ∃ back rhs1, Bound.multiply_assign self rhs up ring = .ok (staged out, back, rhs1, ring1))
    (reciprocal : ∀ (b : Bound) (e : Endpoint) (s : ℕ) (scale : I32) (limit : Uint256)
        (remainder : Slice U8) (r : RoundedEndpoint) (remainder1 : Slice U8),
      Denotes b e → s ≤ 38 → scale.val = (s : ℤ) → limbs limit.val = 10 ^ (38 + s) →
      b.len.val + 1 ≤ remainder.val.length → |e.exponent| ≤ 2 ^ 100 →
      reciprocalModel b scale limit remainder = .ok (r, remainder1) →
      ∃ remainder2, rounded_power.reciprocal_endpoint b scale limit remainder =
          .ok (r, remainder2) ∧
        remainder2.val.length = remainder1.val.length) :
    RoundedPowerComposition.Control := by
  refine ⟨multiply, ?_, reciprocal, fun _ => convert⟩
  intro b e s q limit r h _ _ _ hx run
  rwa [quantize test b q limit h.range.2 (h.exponent.symm ▸ hx)]

end

end Feelite.PowerQuantization

#print axioms Feelite.PowerQuantization.quantize
#print axioms Feelite.PowerQuantization.image
#print axioms Feelite.PowerQuantization.convert
#print axioms Feelite.PowerQuantization.raw
#print axioms Feelite.PowerQuantization.control
