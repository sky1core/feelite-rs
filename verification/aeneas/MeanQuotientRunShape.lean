import MeanQuotientRunSpec

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result ControlFlow Error
open MeanQuotientRunSpec
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

noncomputable def carryFinish (quotient2 : Buffer) (up : Bool) (target1 : I64)
    (negative : Bool) : Answer := do
  let quotient3 ←
    if up
    then
      do
      let (s2, deref_mut_back) ←
        lift (alloc.vec.Vec.deref_mut quotient2)
      let (b2, s3) ← radix_carry.add_one s2
      if b2
      then
        let quotient4 := deref_mut_back s3
        alloc.vec.Vec.push quotient4 1#u64
      else ok (deref_mut_back s3)
    else ok quotient2
  fixed_division.mean_quotient.finish quotient3 target1 negative

noncomputable def checkedFinish (quotient2 : Buffer) (up : Bool) (target1 : I64)
    (negative : Bool) : Answer := do
  let fits ← round.automatic_coefficient_fits (alloc.vec.Vec.deref quotient2) up
  if fits then carryFinish quotient2 up target1 negative
  else ok (.Err .Unrepresentable)

noncomputable def afterLoop (divisor : Divisor) (target1 : I64) (negative : Bool)
    (quotient2 : Buffer) (remainder1 : U64) (place : I64) : Answer := do
  if remainder1 = 0#u64
  then fixed_division.mean_quotient.finish quotient2 place negative
  else
    let s := alloc.vec.Vec.deref quotient2
    let o ← core.slice.Slice.first s
    let odd ←
      core.option.Option.is_some_and
        fixed_division.mean_quotient.calculate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool
        o ()
    let up ←
      fixed_division.mean_quotient.round_up_words remainder1 divisor odd
    checkedFinish quotient2 up target1 negative

noncomputable def reserve (quotient : Buffer) (remainder : U64) (exponent target1 : I64) :
    Result Buffer :=
  if remainder != 0#u64
  then
    if exponent > target1
    then
      do
      let i := alloc.vec.Vec.len quotient
      let i1 ← lift (core.num.Usize.saturating_sub 5#usize i)
      alloc.vec.Vec.reserve_exact alloc.alloc.Global quotient i1
    else ok quotient
  else ok quotient

noncomputable def afterDivide (divisor : Divisor) (quotient : Buffer) (remainder : U64) (exponent target1 : I64)
    (negative : Bool) : Answer := do
  if exponent >= target1 then
    let quotient1 ← reserve quotient remainder exponent target1
    let (quotient2, remainder1, place) ← calculate_loop divisor quotient1 target1 remainder exponent
    afterLoop divisor target1 negative quotient2 remainder1 place
  else
    let i ← lift (core.convert.num.FromI128I64.from target1)
    let i1 ← lift (core.convert.num.FromI128I64.from exponent)
    let places ← i - i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut quotient)
    let i2 ← lift (IScalar.hcast .U128 places)
    let (dropped, s1) ← decimal_discard.discard s i2
    let quotient1 := deref_mut_back s1
    let quotient2 ←
      alloc.vec.Vec.truncate alloc.alloc.Global quotient1 dropped.used
    let midpoint ←
      decimal_discard.Discard.midpoint dropped (remainder != 0#u64)
    let s2 := alloc.vec.Vec.deref quotient2
    let o ← core.slice.Slice.first s2
    let odd ←
      core.option.Option.is_some_and
        fixed_division.mean_quotient.calculate.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool
        o ()
    let b1 ← core.cmp.Ordering.is_gt midpoint
    let b2 ← core.cmp.Ordering.is_eq midpoint
    let up ← round.half_even_increment b1 b2 odd
    let b3 ← decimal_discard.Discard.nonzero dropped
    let inexact ← if b3
                    then ok true
                    else ok (remainder != 0#u64)
    if inexact then checkedFinish quotient2 up target1 negative
    else carryFinish quotient2 up target1 negative

theorem calculate_eq (w : wide.Wide) (target : I32) (divisor : Divisor) :
    calculate w target divisor = (do
      let target1 ← lift (core.convert.num.FromI64I32.from target)
      let b ← alloc.vec.Vec.is_empty w.words
      if b then finish w.words 0#i64 false
      else
        let (remainder, quotient) ← divide_and_trim w.words divisor
        afterDivide divisor quotient remainder w.exponent target1 w.negative) := rfl

end Feelite.MeanQuotientRun
