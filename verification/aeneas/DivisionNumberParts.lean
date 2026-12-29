import NumberParts
import DivisionNumberMagnitude
import Batteries.Tactic.OpenPrivate

namespace Feelite.NumberMagnitude

open Aeneas Aeneas.Std ExactComparisonPremiseModels

noncomputable def divisionRPosition : RPositionFn := fun it =>
  feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it ()

abbrev DivisionContracts := ContractsFor
  feelite_decnum.core.num.U64.carrying_mul_add
  feelite_decnum.core.slice.Slice.first_mut.{0}
  feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0}
  feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp.{0}
  feelite_decnum.core.num.I64.abs_diff divisionRPosition

end Feelite.NumberMagnitude

namespace Feelite.NumberParts

open Aeneas Aeneas.Std Result
open NumberCompareTarget
open feelite.feelite_decnum.fixed_exact.normalized
open private build_operand from NumberParts

private theorem division_operand (h : NumberMagnitude.DivisionContracts) (s : Slice U64)
    (e : I64) (negative : Bool) (bound : s.val.length ≤ 4) :
    ∃ o : ExactDecimalRef, _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
        s e negative = .ok o ∧
      o.exponent = e ∧ o.negative = negative ∧ o.coefficient.val.length ≤ s.val.length ∧
      coefficientValue o.coefficient.val = coefficientValue s.val ∧
      (o.coefficient.val.length = 0 ↔ coefficientValue s.val = 0) := by
  have integer : _root_.feelite_decnum.payload.integer_words s =
      Std.bind (NumberMagnitude.divisionRPosition ⟨s, 0⟩)
        (fun (o, _) => match o with | none => .ok 0#usize | some i => i + 1#usize) := by
    unfold _root_.feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    congr 1
    funext pair
    rcases pair with ⟨o, _⟩
    cases o <;> rfl
  exact build_operand h.rPosition s e negative bound _ integer

theorem fixed_parts_order_correct (h : NumberMagnitude.DivisionContracts)
    (x : _root_.feelite_decnum.Uint256) (e : I64) (nx : Bool)
    (y : _root_.feelite_decnum.Uint256) (f : I64) (ny : Bool) :
    let a : FixedExactDecimal := ⟨x, e, nx⟩
    let b : FixedExactDecimal := ⟨y, f, ny⟩
    ∃ out : I8, _root_.feelite_decnum.fixed_compare.fixed_parts_order (x, e, nx) (y, f, ny) = .ok out ∧
      out.val = expectedSign a b := by
  dsimp only
  obtain ⟨a, ar, ae, an, aw, av, az⟩ := division_operand h x.to_slice e nx (by simp [x.property])
  obtain ⟨b, br, be, bn, bw, bv, bz⟩ := division_operand h y.to_slice f ny (by simp [y.property])
  have ax : a.coefficient.val.length ≤ 4 := aw.trans (by simp [x.property])
  have ay : b.coefficient.val.length ≤ 4 := bw.trans (by simp [y.property])
  obtain ⟨out, run, value⟩ := DivisionNumberMagnitude.exact_order
    ⟨h.intrinsic, h.firstMut, h.iteratorCmp, h.absDiff⟩ a b ax ay
    (az.trans (by rw [av])) (bz.trans (by rw [bv]))
  refine ⟨out, ?_, ?_⟩
  · unfold _root_.feelite_decnum.fixed_compare.fixed_parts_order
    simp only [Std.uncurry_apply_pair, _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide,
      Std.lift, Std.bind_ok, ar, br]
    exact run
  · rw [← comparisonSign_expected]
    change out.val = NumberMagnitude.comparisonSign (coefficientValue x.val) e nx (coefficientValue y.val) f ny
    simpa only [DivisionNumberMagnitude.comparisonSign, NumberMagnitude.comparisonSign,
      DivisionNumberMagnitude.signedMagnitude, NumberMagnitude.signedMagnitude,
      ae, an, av, be, bn, bv, Array.val_to_slice] using value

#print axioms fixed_parts_order_correct

end Feelite.NumberParts
