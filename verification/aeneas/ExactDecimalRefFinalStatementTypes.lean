import RestatementView
import NumberContractDefinitions

namespace Feelite.ExactDecimalRefFinalStatementTypes

open Aeneas Aeneas.Std RestatementView feelite.number
open ExactComparisonPremiseModels (RPositionPremise)
open feelite.feelite_decnum.fixed_exact.normalized

def fromNarrowReturns : Prop :=
  RPositionPremise NumberMagnitude.extractedRPosition → ∀ words e neg, ∃ r, ExactDecimalRef.from_narrow words e neg = .ok r

def fromWideReturns : Prop :=
  RPositionPremise NumberMagnitude.extractedRPosition → ∀ words e neg, ∃ r, ExactDecimalRef.from_wide words e neg = .ok r

def narrowWide : Prop :=
  RPositionPremise NumberMagnitude.extractedRPosition → ∀ words e neg, ExactDecimalRef.from_narrow words e neg =
    ExactDecimalRef.from_wide (Array.make 4#usize (words.val ++ [0#u64, 0#u64])) e neg

def exactOperandRef : Prop :=
  RPositionPremise NumberMagnitude.extractedRPosition → ∀ n : Number, (¬ IsNarrow n → WideReads) →
    Number.exact_operand_ref n = operand (stored n).1

private theorem fromWords (search : RPositionPremise NumberMagnitude.extractedRPosition)
    (s : Slice U64) (bound : s.val.length ≤ 8) (e : I64) (neg : Bool) :
    ∃ i : Option Usize, SliceSearch.Last (· != 0#u64) s.val i ∧
      ∃ r, ExactDecimalRef.from_words s e neg = .ok r ∧ r.exponent = e ∧ r.negative = neg ∧
        r.coefficient.val = s.val.take (i.elim 0 (fun j => j.val + 1)) := by
  obtain ⟨i, rest, model, last, _⟩ :=
    SliceSearch.walk (· != 0#u64) SliceSearch.val_zero_iff_bne_false
      SliceSearch.nonzeroFromBack_walks s
  obtain ⟨_, found⟩ := search ⟨s, 0⟩ rfl bound i rest model
  let finish (index : Option Usize) : Result Usize :=
    match index with | none => .ok 0#usize | some j => j + 1#usize
  have integer : feelite.feelite_decnum.payload.integer_words s = finish i := by
    unfold feelite.feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    change Std.bind (NumberMagnitude.extractedRPosition ⟨s, 0⟩) _ = _
    rw [found, Std.bind_ok, Std.uncurry_apply_pair]
    cases i <;> rfl
  have cut (u : Usize) (size : u.val = i.elim 0 (fun j => j.val + 1))
      (within : u.val ≤ s.val.length) (hu : feelite.feelite_decnum.payload.integer_words s = .ok u) :
      ∃ r, ExactDecimalRef.from_words s e neg = .ok r ∧ r.exponent = e ∧ r.negative = neg ∧
        r.coefficient.val = s.val.take (i.elim 0 (fun j => j.val + 1)) := by
    have spec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ s within
    cases h : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨u⟩ s with
    | ret words =>
      rw [h] at spec
      obtain ⟨value, _⟩ := (WP.spec_ok words).1 spec
      refine ⟨⟨words, e, neg⟩, ?_, rfl, rfl, ?_⟩
      · unfold ExactDecimalRef.from_words
        rw [hu, Std.bind_ok]
        change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨u⟩ s) _ = _
        rw [h, Std.bind_ok]
      · simpa only [List.slice_zero_j, size] using value
    | vis _ _ => rw [h, WP.spec_vis] at spec; contradiction
    | div => rw [h, WP.spec_div] at spec; contradiction
  refine ⟨i, last, ?_⟩
  cases i with
  | none => exact cut 0#usize rfl (Nat.zero_le _) integer
  | some j =>
    obtain ⟨pre, word, post, shape, index, _, _⟩ := last
    have within : j.val + 1 ≤ s.val.length := by simp [shape, index]
    have spec := Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac)
    cases h : j + 1#usize with
    | ret u =>
      rw [h] at spec
      have size := (WP.spec_ok u).1 spec
      exact cut u size (by simpa only [size, show (1#usize).val = 1 from rfl] using within) (integer.trans h)
    | vis _ _ => rw [h, WP.spec_vis] at spec; contradiction
    | div => rw [h, WP.spec_div] at spec; contradiction

theorem fromNarrowReturns_holds : fromNarrowReturns := by
  intro search words e neg
  obtain ⟨_, _, r, run, _⟩ := fromWords search words.to_slice (by simp [words.property]) e neg
  exact ⟨r, by simpa only [ExactDecimalRef.from_narrow, Std.lift, Std.bind_ok] using run⟩

theorem fromWideReturns_holds : fromWideReturns := by
  intro search words e neg
  obtain ⟨_, _, r, run, _⟩ := fromWords search words.to_slice (by simp [words.property]) e neg
  exact ⟨r, by simpa only [ExactDecimalRef.from_wide, Std.lift, Std.bind_ok] using run⟩

private theorem last_with_padding {xs : List U64} {i : Option Usize}
    (h : SliceSearch.Last (· != 0#u64) xs i) :
    SliceSearch.Last (· != 0#u64) (xs ++ [0#u64, 0#u64]) i := by
  have zeros : ∀ w ∈ [0#u64, 0#u64], (w != 0#u64) = false := by simp
  cases i with
  | none => exact fun w hw => (List.mem_append.mp hw).elim (h w) (zeros w)
  | some i =>
    obtain ⟨pre, word, post, shape, index, hit, miss⟩ := h
    exact ⟨pre, word, post ++ [0#u64, 0#u64], by simp [shape], index, hit,
      fun w hw => (List.mem_append.mp hw).elim (miss w) (zeros w)⟩

theorem narrowWide_holds : narrowWide := by
  intro search words e neg
  let padded := Array.make 4#usize (words.val ++ [0#u64, 0#u64])
  have padding : padded.val = words.val ++ [0#u64, 0#u64] :=
    Array.make_val _ _ (by simp [words.property])
  obtain ⟨i, hi, a, ha, hae, han, hav⟩ :=
    fromWords search words.to_slice (by simp [words.property]) e neg
  obtain ⟨j, hj, b, hb, hbe, hbn, hbv⟩ :=
    fromWords search padded.to_slice (by simp [padded.property]) e neg
  rw [Array.val_to_slice] at hi hav
  rw [Array.val_to_slice, padding] at hj hbv
  have same := SliceSearch.Last.unique (last_with_padding hi) hj
  subst j
  have length : i.elim 0 (fun j => j.val + 1) ≤ words.val.length := by
    cases i with
    | none => exact Nat.zero_le _
    | some j =>
      obtain ⟨pre, word, post, shape, index, _, _⟩ := hi
      simp [shape, index]
  rw [List.take_append_of_le_length length, ← hav] at hbv
  have equal : a = b := by
    cases a
    cases b
    congr
    · exact Slice.ext _ _ hbv.symm
    · exact hae.trans hbe.symm
    · exact han.trans hbn.symm
  simp only [ExactDecimalRef.from_narrow, ExactDecimalRef.from_wide, Std.lift, Std.bind_ok]
  change ExactDecimalRef.from_words words.to_slice e neg =
    ExactDecimalRef.from_words padded.to_slice e neg
  rw [ha, hb, equal]

theorem exactOperandRef_holds : exactOperandRef := by
  intro search n reads
  cases n with
  | Narrow n =>
    have exponent : core.convert.num.FromI64I32.from n.exponent = ⟨BitVec.ofInt 64 n.exponent.val⟩ := by
      apply IScalar.eq_of_val_eq
      rw [core.convert.num.FromI64I32.from_val_eq]
      let bound : -(2 ^ 63 : Int) ≤ n.exponent.val ∧ n.exponent.val < 2^63 := by scalar_tac
      exact (I64.ofInt_val_eq (x := n.exponent.val) bound).symm
    cases flags : n.flags <;>
      simpa only [Number.exact_operand_ref, flags, NarrowFlags.negative, Std.lift, Std.bind_ok,
        operand, stored, narrowFields, narrowNegative, exponent]
        using narrowWide_holds search n.coefficient (⟨BitVec.ofInt 64 n.exponent.val⟩ : I64) _
  | Wide p =>
    have read := (reads (fun h => h)) p
    unfold Number.exact_operand_ref
    change Std.bind (deref p) _ = _
    rw [read, Std.bind_ok]
    rfl

#print axioms ExactDecimalRef.from_narrow
#print axioms ExactDecimalRef.from_wide
#print axioms Number.exact_operand_ref
#print axioms operand
#print axioms fromNarrowReturns_holds
#print axioms fromWideReturns_holds
#print axioms narrowWide_holds
#print axioms exactOperandRef_holds

end Feelite.ExactDecimalRefFinalStatementTypes
