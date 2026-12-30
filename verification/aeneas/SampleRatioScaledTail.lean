import SampleRatioCompose
import DivisionLimbQuotientNarrow
import DivisionProof
import SquareRootStorageDecisionGeometry
import ScaledRadicandProof

namespace Feelite.SampleRatioScaledTail

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix capacity wordsValue_lt)
open DivisionProof (checked Trimmed)
open DivisionSpec (exactValue decimalValue FitsStorage FitsI64)
open RootOutcome (Outcome)
open SquareRootMidpointSpec (Nearest Bracket Ready Decision refineSide isExact)
open SquareRootStorageDecisionSpec (FiniteRoot Trace Conclusion Stored)
open SquareRootScaleGridSpec (Within)
open AggregateDecimalDownshiftSpec (rounded)
open MeanQuotientRunSpec (Divisor word Premises)
open SampleRatioSpec (Correct)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

open SampleRatioCompose (onGrid outsideRange WithNearest nearestAtScale)

theorem grid_iff {a b n d q : Nat} {exact : Bool}
    (scale : SquareRootStorageDecisionSpec.Scaled a b n d) (ready : Ready n d q exact) :
    onGrid a b ↔ exact = true :=
  (SquareRootStorageDecision.geometry a b n d q exact scale ready).2.2.1.symm

noncomputable def increment (denominator : Divisor) (val : PreparedRadicand)
    (root_len : Usize) (root1 integer_remainder1 s3 : Slice U64)
    (index_mut_back : Slice U64 → Slice U64) : Result (Bool × Slice U64) := do
  let s4 ←
    core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 root1
  let trial2 := index_mut_back s4
  let trial3 ← Slice.update trial2 root_len 0#u64
  let o1 ←
    payload.compare_equal_width core.cmp.OrdU64 integer_remainder1
      trial3
  let midpoint ←
    match o1 with
    | Ordering.lt => ok Ordering.lt
    | Ordering.eq =>
      do
      let i7 ← lift (core.convert.num.FromU128U64.from val.remainder)
      let i8 ← 400#u128 * i7
      let i9 ← lift (core.convert.num.FromU128U64.from val.discarded)
      let i10 ← 4#u128 * i9
      let i11 ← i8 + i10
      let i12 ←
        core.num.nonzero.NonZero.get
          U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner
          denominator
      let i13 ← lift (core.convert.num.FromU128U64.from i12)
      let i14 ← 100#u128 * i13
      let compare ← lift (core.cmp.impls.OrdU128.cmp i11 i14)
      let b ←
        core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq compare
          Ordering.eq
      if b
      then if val.sticky
           then ok Ordering.gt
           else ok compare
      else ok compare
    | Ordering.gt => ok Ordering.gt
  let b ← core.cmp.Ordering.is_gt midpoint
  let b1 ← core.cmp.Ordering.is_eq midpoint
  let i7 ← Slice.index_usize root1 0#usize
  let i8 ← lift (i7 &&& 1#u64)
  let up ← round.half_even_increment b b1 (i8 != 0#u64)
  ok (up, trial3)

noncomputable def tail (denominator : Divisor) (val : PreparedRadicand)
    (stored_exponent : I128) : Result Outcome := do
  let i2 := alloc.vec.Vec.len val.input
  let i3 ← core.num.Usize.div_ceil i2 2#usize
  let root_len ← i3 + 1#usize
  let i4 ← root_len * 3#usize
  let total ← i4 + 2#usize
  let scratch ←
    alloc.vec.from_elem_global core.clone.CloneU64 0#u64 total
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut scratch)
  let ((root, remaining), split_at_mut_back) ←
    core.slice.Slice.split_at_mut s1 root_len
  let i5 ← root_len + 1#usize
  let ((integer_remainder, trial), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut remaining i5
  let s2 := alloc.vec.Vec.deref val.input
  let (root1, integer_remainder1, trial1) ←
    fixed_sqrt.restoring_root_into s2 root integer_remainder trial
  let i6 ← payload.integer_words integer_remainder1
  let exact ←
    if i6 = 0#usize
    then
      if val.remainder = 0#u64
      then if val.discarded = 0#u64
           then ok (¬ val.sticky)
           else ok false
      else ok false
    else ok false
  if exact
  then
    let rest := split_at_mut_back1 (integer_remainder1, trial1)
    let scratch1 := deref_mut_back (split_at_mut_back (root1, rest))
    fixed_sqrt.store_scaled_root scratch1 root_len stored_exponent
  else
    let (s3, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) trial1
        { «end» := root_len }
    let (up, trial3) ← increment denominator val root_len root1 integer_remainder1 s3 index_mut_back
    let b2 ← round.automatic_coefficient_fits root1 up
    if b2
    then
      let root2 ←
        if up
        then do
             let (_, root3) ← radix_carry.add_one root1
             ok root3
        else ok root1
      let rest := split_at_mut_back1 (integer_remainder1, trial3)
      let scratch1 := deref_mut_back (split_at_mut_back (root2, rest))
      fixed_sqrt.store_scaled_root scratch1 root_len stored_exponent
    else
      ok (core.result.Result.Err
        fixed_sqrt.FixedSqrtError.CoefficientOverflow)

theorem exact_flag (used : Usize) (r b : U64) (sticky : Bool) :
    (if used = 0#usize then
      if r = 0#u64 then if b = 0#u64 then ok (decide (¬ sticky = true)) else ok false
      else ok false
    else ok false : Result Bool) = ok (isExact used r b sticky) := by
  have e1 : used = 0#usize ↔ used.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => (UScalar.eq_equiv _ _).mpr h⟩
  have e2 : r = 0#u64 ↔ r.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => (UScalar.eq_equiv _ _).mpr h⟩
  have e3 : b = 0#u64 ↔ b.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => (UScalar.eq_equiv _ _).mpr h⟩
  unfold isExact
  simp only [e1, e2, e3]
  by_cases h1 : used.val = 0 <;> by_cases h2 : r.val = 0 <;> by_cases h3 : b.val = 0 <;>
    cases sticky <;> simp [h1, h2, h3]

theorem within_of_nearest {a b k : ℕ} (h : Nearest a b k) : Within a b k := by
  have double (x : ℕ) : 4 * (b * x ^ 2) = b * (2 * x) ^ 2 := by
    rw [Nat.mul_pow, mul_left_comm]
  constructor
  · rcases Nat.eq_zero_or_pos k with rfl | pos
    · simp
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    rw [double]
    exact (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) 2)).trans (h.2.1 pos)
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    rw [double]
    exact h.1.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) 2))

theorem fits_small {k : ℕ} {e : ℤ} (small : k < 10 ^ 76) (lo : -38 ≤ e) (hi : e ≤ 0) :
    FitsStorage (decimalValue k e) := by
  refine ⟨k, e, ?_, ⟨by omega, by omega⟩, rfl⟩
  have : (10 : ℕ) ^ 76 < 2 ^ 256 := by norm_num
  simp only [Int.natAbs_natCast]
  omega

theorem parity (x : Slice U64) (nonempty : 0 < x.val.length) :
    ∃ w : U64, Slice.index_usize x 0#usize = ok w ∧
      ((w &&& 1#u64) != 0#u64) = decide (wordsValue x.val % 2 = 1) := by
  obtain ⟨w, run, eq⟩ := checked (Slice.index_usize_spec x 0#usize (by scalar_tac))
  refine ⟨w, run, ?_⟩
  have test := DivisionProof.val_and_one w
  obtain ⟨head, rest, split⟩ : ∃ h r, x.val = h :: r := by
    cases hx : x.val with
    | nil => rw [hx] at nonempty; simp at nonempty
    | cons h r => exact ⟨h, r, rfl⟩
  have wEq : w = head := by rw [eq]; simp [split]
  have value : wordsValue x.val % 2 = w.val % 2 := by
    rw [split, wEq]
    show (head.val + 2 ^ 64 * wordsValue rest) % 2 = head.val % 2
    omega
  by_cases z : (w &&& 1#u64) = 0#u64
  · have hz : w.val % 2 = 0 := by rw [← test, z]; rfl
    simp [z, value, hz]
  · have hz : w.val % 2 = 1 := by
      have hn : (w &&& 1#u64).val ≠ 0 := fun he => z (UScalar.eq_of_val_eq he)
      omega
    simp [z, value, hz]

theorem bind_eq {α β : Type} {A : Result α} {F : α → Result β} {y : β} (x : α)
    (first : A = ok x) (rest : F x = ok y) : (do let a ← A; F a) = ok y := by
  rw [first]; simpa using rest

theorem overwrite {α : Type} (xs ys : List α) (z : α) (h : ys.length = xs.length + 1) :
    (ys.setSlice! 0 xs).set xs.length z = xs ++ [z] := by
  have slice : ys.setSlice! 0 xs = xs ++ ys.drop xs.length := by
    rw [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left (by omega), List.take_of_length_le le_rfl]
  obtain ⟨y, tail⟩ : ∃ y, ys.drop xs.length = [y] := by
    have len : (ys.drop xs.length).length = 1 := by rw [List.length_drop]; omega
    match hd : ys.drop xs.length, len with
    | [y], _ => exact ⟨y, rfl⟩
  rw [slice, tail, List.set_append_right _ _ le_rfl, Nat.sub_self]
  rfl

private theorem apply_rounding {v w : Slice U64} {inc : Bool}
    (applied : SquareRootStorageDecisionSpec.Applied v inc w) :
    (if inc = true then do
      let (_, root4) ← radix_carry.add_one v
      ok root4
    else ok v) = ok w := by
  have step := applied.1
  cases inc with
  | true =>
    simp only [ite_true] at step ⊢
    simp only [step, Std.bind_ok, Std.uncurry_apply_pair]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at step ⊢
    rw [step]

theorem stored_run {a b : ℕ} {v : Slice U64} {inc : Bool} {target : I64}
    (st : Stored v inc target)
    (nearest : Nearest a b (rounded (wordsValue v.val) inc))
    (other : ¬ FiniteRoot a b → ∀ k : ℕ, Nearest a b k → FitsStorage (decimalValue k target.val)) :
  ∃ root3 : Slice U64,
    (if inc = true then do
      let (_, root4) ← radix_carry.add_one v
      ok root4
    else ok v) = ok root3 ∧
    ∀ (buffer : alloc.vec.Vec U64) (rootLen : Usize),
      rootLen.val = root3.val.length → rootLen.val ≤ buffer.val.length →
      buffer.val.take rootLen.val = root3.val →
      ∃ out, fixed_sqrt.store_scaled_root buffer rootLen
        (core.convert.num.FromI128I64.from target) = ok out ∧ WithNearest a b target.val out := by
  obtain ⟨w, applied, store⟩ := st
  refine ⟨w, apply_rounding applied, ?_⟩
  intro buffer rootLen rootLength room prefixWords
  obtain ⟨stored, storeRun, value⟩ := store buffer rootLen
    (rootLength.trans applied.2.1) room prefixWords
  cases stored with
  | Ok y =>
    exact ⟨_, storeRun, ⟨fun _ => ⟨_, nearest, value⟩,
      fun _ => ⟨_, within_of_nearest nearest, value⟩⟩,
      fun _ => ⟨_, y, rfl, nearest, value⟩⟩
  | Err err =>
    cases err
    have impossible : ¬ FiniteRoot a b → False := fun nf => value (other nf _ nearest)
    exact ⟨_, storeRun, ⟨fun _ => ⟨_, nearest, value⟩, fun nf => (impossible nf).elim⟩,
      fun nf => (impossible nf).elim⟩

theorem rounded_tail (p : Premises) (contracts : ScaledRadicandSpec.Contracts)
    {n : Divisor} {d : U64} (get : core.num.nonzero.NonZero.get word n = ok d)
    (val : PreparedRadicand) (target : I64)
    (s : Slice U64) (i j : Nat) (k : U128) (h a : Nat)
    (tmin : -38 ≤ target.val) (tmax : target.val ≤ 0)
    (prepared : ScaledRadicandSpec.Prepared s d i j k h (alloc.vec.Vec.deref val.input)
      val.remainder val.discarded a val.sticky)
    (index : val.input.val.length * 32 ≤ Usize.max) :
    ∃ out, tail n val (core.convert.num.FromI128I64.from target) = ok out ∧
      nearestAtScale (wordsValue s.val * 10 ^ i) (d.val * 10 ^ j) target.val out := by
  have usize : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]
  have lenVal : (alloc.vec.Vec.len val.input).val = val.input.val.length := rfl
  obtain ⟨i3, ceilRun, ceilLo, ceilHi⟩ := checked
    (UScalar.div_ceil.spec_bounds (alloc.vec.Vec.len val.input) 2#usize (by decide))
  have ceilRun' : core.num.Usize.div_ceil (alloc.vec.Vec.len val.input) 2#usize = ok i3 := ceilRun
  have two : (2#usize).val = 2 := rfl
  rw [lenVal, two] at ceilLo ceilHi
  obtain ⟨rootLen, rootRun, rootVal⟩ := checked (Usize.add_spec (x := i3) (y := 1#usize)
    (by scalar_tac))
  obtain ⟨i4, mulRun, mulVal⟩ := checked (Usize.mul_spec (x := rootLen) (y := 3#usize)
    (by scalar_tac))
  obtain ⟨total, totalRun, totalVal⟩ := checked (Usize.add_spec (x := i4) (y := 2#usize)
    (by scalar_tac))
  obtain ⟨scratch, scratchRun, scratchVal, scratchLen⟩ := checked
    (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 total rfl)
  have rootV : rootLen.val = i3.val + 1 := rootVal
  have i4V : i4.val = rootLen.val * 3 := mulVal
  have totalV : total.val = i4.val + 2 := totalVal
  have sliceLen : scratch.slice.length = total.val := scratchLen
  have sliceVal : scratch.slice.val = List.replicate total.val 0#u64 := scratchVal
  obtain ⟨⟨⟨root, remaining⟩, back1⟩, split1, rootLength, remainingLength, rootTake,
      remainingDrop, restoreScratch⟩ := checked
    (core.slice.Slice.split_at_mut.spec scratch.slice rootLen (by rw [sliceLen]; omega))
  dsimp only at rootLength remainingLength rootTake remainingDrop
  obtain ⟨i5, i5Run, i5Val⟩ := checked (Usize.add_spec (x := rootLen) (y := 1#usize)
    (by scalar_tac))
  have i5V : i5.val = rootLen.val + 1 := i5Val
  obtain ⟨⟨⟨rem, trial⟩, back2⟩, split2, remLength, trialLength, remTake, trialDrop, restoreRemaining⟩ :=
    checked
    (core.slice.Slice.split_at_mut.spec remaining i5 (by rw [remainingLength, sliceLen]; omega))
  dsimp only at remLength trialLength remTake trialDrop
  have derefVal : (alloc.vec.Vec.deref val.input).val = val.input.val := by
    simp [alloc.vec.Vec.deref]
  have lenEq : rootLen.val = ScaledRadicandSpec.rootLen val.input.val.length := by
    unfold ScaledRadicandSpec.rootLen
    omega
  have shape : ScaledRadicandSpec.Layout (alloc.vec.Vec.deref val.input) root rem trial := by
    show root.val = List.replicate (ScaledRadicandSpec.rootLen (alloc.vec.Vec.deref val.input).val.length)
        0#u64 ∧
      rem.val = List.replicate
        (ScaledRadicandSpec.rootLen (alloc.vec.Vec.deref val.input).val.length + 1) 0#u64 ∧
      trial.val = List.replicate
        (ScaledRadicandSpec.rootLen (alloc.vec.Vec.deref val.input).val.length + 1) 0#u64
    rw [derefVal, ← lenEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [rootTake, sliceVal, List.take_replicate]
      congr 1
      omega
    · rw [remTake, remainingDrop, sliceVal, List.drop_replicate, List.take_replicate]
      congr 1
      omega
    · rw [trialDrop, remainingDrop, sliceVal, List.drop_replicate, List.drop_replicate]
      congr 1
      omega
  have indexIn : (alloc.vec.Vec.deref val.input).val.length * 32 ≤ Usize.max := by
    rw [derefVal]
    exact index
  obtain ⟨_, _, buffers⟩ := ScaledRadicand.layout (alloc.vec.Vec.deref val.input) indexIn
  obtain ⟨initial, width, spare⟩ := buffers root rem trial shape
  obtain ⟨⟨root1, rem1, trial1⟩, used, inc, restoreRun, correct, countRun, ready, trace,
      conclusion⟩ :=
    SquareRootStorageDecision.statement contracts.1 _ root rem trial initial width spare d val.remainder
      val.discarded k.val a val.sticky prepared.parts (wordsValue s.val) i j target
      prepared.scale.value
      (ScaledRadicand.domain target)
  dsimp only at restoreRun correct countRun ready trace conclusion
  have flag := exact_flag used val.remainder val.discarded val.sticky
  obtain ⟨exact, hx⟩ : ∃ ex, isExact used val.remainder val.discarded val.sticky = ex := ⟨_, rfl⟩
  rw [hx] at ready trace flag
  have onGrid_iff : onGrid (wordsValue s.val * 10 ^ i) (d.val * 10 ^ j) ↔ exact = true :=
    grid_iff prepared.scale ready
  obtain ⟨_, nearest, _, storage⟩ := conclusion
  have rootLen1 : root1.val.length = rootLen.val := by
    have := correct.rootLength
    dsimp only at this
    change root.length = rootLen.val at rootLength
    change root1.val.length = root.length at this
    omega
  have remLen1 : rem1.val.length = i5.val := correct.remainderLength.trans remLength
  have trialLen1 : trial1.val.length = remaining.val.length - i5.val :=
    correct.trialLength.trans trialLength
  have rootPos : 0 < rootLen.val := by omega
  have reassemble (v t : Slice U64) (hv : v.val.length = rootLen.val)
      (ht : t.val.length = trial1.val.length) :
      let buffer : alloc.vec.Vec U64 := { slice := back1 (v, back2 (rem1, t)) }
      rootLen.val ≤ buffer.val.length ∧ buffer.val.take rootLen.val = v.val := by
    dsimp only
    obtain ⟨_, restLength⟩ := restoreRemaining rem1 t remLen1 (ht.trans trialLen1)
    obtain ⟨words, length⟩ := restoreScratch v (back2 (rem1, t)) hv
      (restLength.trans remainingLength)
    constructor
    · change rootLen.val ≤ (back1 (v, back2 (rem1, t))).length
      rw [length, sliceLen]
      omega
    · change (back1 (v, back2 (rem1, t))).val.take rootLen.val = v.val
      rw [words, ← hv, List.take_left]
  unfold tail
  simp only [ceilRun', rootRun, mulRun, totalRun, scratchRun, lift, alloc.vec.Vec.deref_mut,
    Std.bind_ok, split1, i5Run, split2, restoreRun, countRun, Std.uncurry_apply_pair, flag]
  cases exact with
  | true =>
    have incFalse : inc = false := trace
    subst inc
    obtain ⟨w, applied, stores⟩ := stored_run storage nearest (fun nf => by
      obtain ⟨q, eq⟩ := onGrid_iff.mpr rfl
      exact (nf ⟨0, q, by simpa using eq⟩).elim)
    have eq : root1 = w := by simpa only [Bool.false_eq_true, ite_false, Result.ok.injEq] using applied
    subst w
    obtain ⟨room, prefixWords⟩ := reassemble root1 trial1 rootLen1 rfl
    obtain ⟨out, run, near⟩ := stores ⟨back1 (root1, back2 (rem1, trial1))⟩ rootLen
      rootLen1.symm room prefixWords
    exact ⟨out, run, fun outside => (outside.1 (onGrid_iff.mpr rfl)).elim, fun _ => near⟩
  | false =>
    obtain ⟨ext, ord, extVal, cmpRun, decision⟩ := trace
    have trialLen1 : trial1.val.length = rootLen.val + 1 := by
      have h1 := correct.trialLength
      dsimp only at h1
      change trial.length = remaining.length - i5.val at trialLength
      change trial1.val.length = trial.length at h1
      omega
    obtain ⟨⟨s3, back⟩, imRun, s3Val, s3Len, backSpec⟩ := checked
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨rootLen⟩ trial1
        (by change rootLen.val ≤ trial1.val.length; omega))
    have imRun' : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U64) trial1 ⟨rootLen⟩ = ok (s3, back) :=
      imRun
    have incrementRun : increment n val rootLen root1 rem1 s3 back = ok (inc, ext) := by
      change s3.length = rootLen.val at s3Len
      obtain ⟨s4, copyRun, s4Eq⟩ := checked
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 s3 root1
          (by rw [s3Len]; exact rootLen1.symm))
      rw [s4Eq] at copyRun
      have backVal : (back root1).val = trial1.val.setSlice! 0 root1.val := backSpec root1
      obtain ⟨trial3, updRun, trial3Eq⟩ := checked (Slice.update_spec (back root1) rootLen 0#u64
        (by change rootLen.val < (back root1).val.length
            rw [backVal, List.length_setSlice!]; omega))
      have extEq : trial3 = ext := by
        apply Slice.ext
        rw [trial3Eq, Slice.set_val_eq, backVal, extVal, ← rootLen1]
        exact overwrite root1.val trial1.val 0#u64 (by omega)
      subst extEq
      unfold increment
      simp only [Std.bind_ok, copyRun, updRun, cmpRun]
      refine bind_eq (refineSide ord d val.remainder val.discarded val.sticky) ?_ ?_
      · have rv := core.convert.num.FromU128U64.from_val_eq val.remainder
        have bv := core.convert.num.FromU128U64.from_val_eq val.discarded
        have dv := core.convert.num.FromU128U64.from_val_eq d
        have rb : val.remainder.val < 18446744073709551616 := U64.lt_succ_max val.remainder
        have bb : val.discarded.val < 18446744073709551616 := U64.lt_succ_max val.discarded
        have db : d.val < 18446744073709551616 := U64.lt_succ_max d
        have c400 : (400#u128).val = 400 := rfl
        have c4 : (4#u128).val = 4 := rfl
        have c100 : (100#u128).val = 100 := rfl
        obtain ⟨i8, m1, i8v⟩ := checked (U128.mul_spec (x := 400#u128)
          (y := core.convert.num.FromU128U64.from val.remainder)
          (by rw [U128.max_eq, rv, c400]; omega))
        obtain ⟨i10, m2, i10v⟩ := checked (U128.mul_spec (x := 4#u128)
          (y := core.convert.num.FromU128U64.from val.discarded)
          (by rw [U128.max_eq, bv, c4]; omega))
        rw [rv, c400] at i8v
        rw [bv, c4] at i10v
        obtain ⟨i11, a1, i11v⟩ := checked (U128.add_spec (x := i8) (y := i10)
          (by rw [U128.max_eq, i8v, i10v]; omega))
        obtain ⟨i14, m3, i14v⟩ := checked (U128.mul_spec (x := 100#u128)
          (y := core.convert.num.FromU128U64.from d)
          (by rw [U128.max_eq, dv, c100]; omega))
        rw [i8v, i10v] at i11v
        rw [dv, c100] at i14v
        have eqRun : core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
            (core.cmp.impls.OrdU128.cmp i11 i14) Ordering.eq =
            ok (decide (core.cmp.impls.OrdU128.cmp i11 i14 = Ordering.eq)) :=
          contracts.1.1.orderingEq _ _
        have get' : core.num.nonzero.NonZero.get
            U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner n = ok d := get
        cases ord with
        | lt => rfl
        | gt => rfl
        | eq =>
          simp only [lift, m1, m2, a1, get', m3, eqRun, Std.bind_ok]
          have cmpVal : core.cmp.impls.OrdU128.cmp i11 i14 =
              compare (400 * val.remainder.val + 4 * val.discarded.val) (100 * d.val) := by
            show compare i11.val i14.val = _
            rw [i11v, i14v]
          rw [cmpVal]
          unfold refineSide
          simp only [ite_true]
          by_cases inner : compare (400 * val.remainder.val + 4 * val.discarded.val)
              (100 * d.val) = Ordering.eq <;> cases hs : val.sticky <;> simp [inner]
      · obtain ⟨w0, parRun, parEq⟩ := parity root1 (by omega)
        simp only [p.word.isGt, p.word.isEq, Std.bind_ok, parRun, lift, parEq]
        exact bind_eq inc decision rfl
    obtain ⟨u, usedRun, trim⟩ := AggregateDecimalDownshift.used_correct contracts.2.1 root1
    have cmp : DivisionLimbQuotientNarrow.IterCmpPremise := by
      intro x y hx hy lx ly
      exact contracts.1.1.iterCmp x y hx hy (lx.trans ly.symm)
    have fits : round.automatic_coefficient_fits root1 inc =
        ok (decide (rounded (wordsValue root1.val) inc < 10 ^ 76)) := by
      rw [DivisionProof.automatic_coefficient_correct _ _ usedRun trim (DivisionLimbQuotientNarrow.compare_four cmp)]
      cases inc <;> simp [rounded]
    have outside := SampleRatioCompose.range_iff prepared.scale.base nearest
    have nongrid : ¬ onGrid (wordsValue s.val * 10 ^ i) (d.val * 10 ^ j) :=
      fun h => Bool.false_ne_true (onGrid_iff.mp h)
    simp only [Bool.false_eq_true, ite_false, imRun', incrementRun, fits, Std.bind_ok,
      Std.uncurry_apply_pair]
    by_cases small : rounded (wordsValue root1.val) inc < 10 ^ 76
    · obtain ⟨w, applied, stores⟩ := stored_run storage nearest
        (fun _ k nk => fits_small (lt_of_not_ge (fun large =>
          small.not_ge ((outside.mp ((SampleRatioCompose.range_iff prepared.scale.base nk).mpr
            ⟨nongrid, large⟩))).2)) tmin tmax)
      obtain ⟨w₀, wApplied, _⟩ := storage
      have eq : w₀ = w := by
        simpa only [Result.ok.injEq] using (apply_rounding wApplied).symm.trans applied
      subst w₀
      have wLength : w.val.length = rootLen.val := wApplied.2.1.trans rootLen1
      have extLength : ext.val.length = trial1.val.length := by
        rw [extVal, List.length_append, List.length_singleton, rootLen1, trialLen1]
      obtain ⟨room, prefixWords⟩ := reassemble w ext wLength extLength
      obtain ⟨out, run, near⟩ := stores ⟨back1 (w, back2 (rem1, ext))⟩ rootLen
        wLength.symm room prefixWords
      exact ⟨out, by simp only [decide_eq_true small, ite_true, applied, Std.bind_ok, run],
        fun h => (small.not_ge (outside.mp h).2).elim, fun _ => near⟩
    · exact ⟨.Err .CoefficientOverflow, by simp only [decide_eq_false small, Bool.false_eq_true, ite_false], fun _ => rfl,
        fun inside => (inside (outside.mpr ⟨nongrid, le_of_not_gt small⟩)).elim⟩

abbrev tail_run := @rounded_tail

#print axioms tail_run

end Feelite.SampleRatioScaledTail
