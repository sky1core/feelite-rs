import AggregateCallDispatch
import IteratorItems
import SignedSumStep
import DivisionWordProofs

namespace Feelite.SumScalarAccumulate

open Aeneas Aeneas.Std
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open StackExtract.feelite_decnum.fixed_exact.sum
open Feelite.SumDispatch (plusI64_holds plusI128_holds)
open DivisionProof (checked)

theorem plusWord_eq (a b : I64) :
    StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.plus a b =
      (a + b : Result I64) := rfl

theorem plusDoubleWord_eq (a b : I128) :
    StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.plus a b =
      (a + b : Result I128) := rfl

theorem plusWord (a b : I64) :
    I64.min ≤ a.val + b.val → a.val + b.val ≤ I64.max →
    ∃ c, StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.plus a b =
      .ok c ∧ c.val = a.val + b.val := by
  rw [plusWord_eq]
  exact plusI64_holds a b

theorem plusDoubleWord (a b : I128) :
    I128.min ≤ a.val + b.val → a.val + b.val ≤ I128.max →
    ∃ c, StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.plus a b =
      .ok c ∧ c.val = a.val + b.val := by
  rw [plusDoubleWord_eq]
  exact plusI128_holds a b

theorem loop_sum {A I : Type}
    (ops : SignedCoefficient A) (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (minimum : I64) (decode : A → Int) (aligned : ExactDecimalRef → Int) (limit : Nat)
    (it : I) (total : A) (refs : List ExactDecimalRef)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (scaled : ∀ x ∈ refs, ∃ a, ops.scaled x minimum = .ok a ∧ decode a = aligned x)
    (plus : ∀ a b, (decode a + decode b).natAbs < limit →
      ∃ c, ops.plus a b = .ok c ∧ decode c = decode a + decode b)
    (fits : (decode total).natAbs + (refs.map fun x => (aligned x).natAbs).sum < limit) :
    ∃ result, accumulate_loop ops reader it minimum total = .ok result ∧
      decode result = decode total + (refs.map aligned).sum ∧ (decode result).natAbs < limit := by
  induction refs generalizing it total with
  | nil =>
    obtain ⟨after, stop⟩ := items
    change reader.next it = .ok (none, after) at stop
    refine ⟨total, ?_, by simp, by simpa using fits⟩
    rw [accumulate_loop, loop.eq_1]
    simp only [accumulate_loop.body, stop, Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    obtain ⟨it', next, rest⟩ := items
    change reader.next it = .ok (some x, it') at next
    obtain ⟨a, scaleRun, scaleValue⟩ := scaled x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at fits
    have triangle := Int.natAbs_add_le (decode total) (aligned x)
    obtain ⟨t, plusRun, plusValue⟩ := plus total a (by rw [scaleValue]; omega)
    obtain ⟨result, recursiveRun, recursiveValue, range⟩ :=
      ih it' t rest (fun y hy => scaled y (List.mem_cons_of_mem x hy)) (by
        rw [plusValue, scaleValue]
        omega)
    refine ⟨result, ?_, ?_, range⟩
    · rw [accumulate_loop, loop.eq_1]
      simp only [accumulate_loop.body, next, scaleRun, plusRun, Std.bind_ok,
        Std.uncurry_apply_pair]
      exact recursiveRun
    · rw [recursiveValue, plusValue, scaleValue, List.map_cons, List.sum_cons, add_assoc]

private theorem absolute {ty : IScalarTy} (a zero : IScalar ty) (zeroVal : zero.val = 0)
    (fits : a.val.natAbs < 2 ^ (ty.numBits - 1)) :
    ∃ positive, (if a < zero then -. a else .ok a) = .ok positive ∧
      positive.val = (a.val.natAbs : Int) := by
  have sign : a < zero ↔ a.val < 0 := by rw [IScalar.lt_equiv, zeroVal]
  by_cases neg : a.val < 0
  · rw [ite_eq_left (sign.mpr neg)]
    have minVal : IScalar.min ty = -(2 ^ (ty.numBits - 1) : Int) := by rw [IScalar.min]
    have abs : (a.val.natAbs : Int) = -a.val := by
      rw [← Int.natAbs_neg, Int.ofNat_natAbs_of_nonneg (by omega)]
    have castFit : (a.val.natAbs : Int) < 2 ^ (ty.numBits - 1) := by exact_mod_cast fits
    have notMin : a.val ≠ IScalar.min ty := by
      rw [minVal]
      omega
    obtain ⟨n, run, value⟩ := checked (IScalar.neg_step a notMin)
    exact ⟨n, run, value.trans abs.symm⟩
  · rw [ite_eq_right (fun h => neg (sign.mp h))]
    exact ⟨a, rfl, (Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt neg)).symm⟩

private theorem unsigned {i : IScalarTy} {u : UScalarTy} (a : IScalar i) (n : Nat)
    (value : a.val = (n : Int)) (fit : n < 2 ^ u.numBits) :
    (IScalar.hcast u a).val = n := by
  rw [IScalar.hcast_val_eq, value]
  exact_mod_cast Int.emod_eq_of_lt (show 0 ≤ (n : Int) by positivity)
    (by exact_mod_cast fit : (n : Int) < 2 ^ u.numBits)

theorem magnitude_word (a : I64) (fit : a.val.natAbs < 2 ^ 63) :
    ∃ c sign,
      StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.magnitude_and_sign a = .ok (c, sign) ∧
      c.val = a.val.natAbs ∧ sign = decide (a.val < 0) := by
  obtain ⟨m, run, value⟩ := absolute a 0#i64 rfl fit
  let w := IScalar.hcast .U64 m
  have magnitude : w.val = a.val.natAbs := unsigned m _ value (fit.trans (by decide))
  refine ⟨core.convert.num.FromU128U64.from w, decide (a < 0#i64), ?_, ?_, ?_⟩
  · simp only [StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.magnitude_and_sign,
      run, Std.bind_ok, Std.lift]
    rfl
  · exact (U64.cast_U128_val_eq w).trans magnitude
  · simp only [IScalar.lt_equiv, show (0#i64).val = 0 from rfl]

theorem magnitude_double (a : I128) (fit : a.val.natAbs < 2 ^ 127) :
    ∃ c sign,
      StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.magnitude_and_sign a = .ok (c, sign) ∧
      c.val = a.val.natAbs ∧ sign = decide (a.val < 0) := by
  obtain ⟨m, run, value⟩ := absolute a 0#i128 rfl fit
  let w := IScalar.hcast .U128 m
  refine ⟨w, decide (a < 0#i128), ?_, unsigned m _ value (fit.trans (by decide)), ?_⟩
  · simp only [StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.magnitude_and_sign,
      run, Std.bind_ok, Std.lift, core.convert.FromSame.from]
    rfl
  · simp only [IScalar.lt_equiv, show (0#i128).val = 0 from rfl]

theorem accumulate_fields {A I : Type}
    (ops : SignedCoefficient A) (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (minimum : I64) (decode : A → Int) (aligned : ExactDecimalRef → Int) (limit : Nat)
    (it : I) (refs : List ExactDecimalRef)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (start : ∃ total, ops.coredefaultDefaultInst.default = .ok total ∧ decode total = 0)
    (scaled : ∀ x ∈ refs, ∃ a, ops.scaled x minimum = .ok a ∧ decode a = aligned x)
    (plus : ∀ a b, (decode a + decode b).natAbs < limit →
      ∃ c, ops.plus a b = .ok c ∧ decode c = decode a + decode b)
    (finish : ∀ a, (decode a).natAbs < limit →
      ∃ c sign, ops.magnitude_and_sign a = .ok (c, sign) ∧
        c.val = (decode a).natAbs ∧ sign = decide (decode a < 0))
    (fits : (refs.map fun x => (aligned x).natAbs).sum < limit) :
    ∃ out : NarrowSum, accumulate ops reader it minimum = .ok out ∧
      let total := (refs.map aligned).sum
      out.coefficient.val = total.natAbs ∧ out.negative = decide (total < 0) ∧
        out.exponent = if total = 0 then 0#i64 else minimum := by
  obtain ⟨initial, startRun, startVal⟩ := start
  obtain ⟨total, loopRun, totalVal, totalFits⟩ :=
    loop_sum ops reader minimum decode aligned limit it initial refs items scaled plus
      (by simpa only [startVal, Int.natAbs_zero, zero_add])
  rw [startVal, zero_add] at totalVal
  obtain ⟨c, sign, finishRun, magVal, signVal⟩ := finish total totalFits
  by_cases zero : c = 0#u128
  · refine ⟨⟨c, 0#i64, sign⟩, ?_, magVal.trans (congrArg Int.natAbs totalVal), ?_, ?_⟩
    · simp only [accumulate, startRun, loopRun, finishRun, Std.bind_ok, Std.uncurry_apply_pair,
        ite_eq_left zero]
    · rw [signVal, totalVal]
    · have z : (refs.map aligned).sum = 0 := by
        rw [zero, totalVal] at magVal
        exact Int.natAbs_eq_zero.mp magVal.symm
      simp only [z, ite_true]
  · refine ⟨⟨c, minimum, sign⟩, ?_, magVal.trans (congrArg Int.natAbs totalVal), ?_, ?_⟩
    · simp only [accumulate, startRun, loopRun, finishRun, Std.bind_ok, Std.uncurry_apply_pair,
        ite_eq_right zero]
    · rw [signVal, totalVal]
    · have nz : (refs.map aligned).sum ≠ 0 := by
        intro h
        apply zero
        apply UScalar.eq_of_val_eq
        rw [magVal, totalVal, h]
        rfl
      simp only [ite_eq_right nz]

end Feelite.SumScalarAccumulate
