import TrailingZeroKernel

namespace Feelite.TrailingZeros

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DecimalNormalization Feelite.DivisionCorePremises Feelite.DivisionProof
open DecimalNormalizeExtract.decimal_factors

set_option linter.concreteInstances false

private abbrev ScalarState := U128 × U32

private def ScalarInvariant (n limit : Nat) (s : ScalarState) : Prop :=
  n = s.1.val * 10 ^ s.2.val ∧ s.2.val ≤ limit

private def ScalarFinished (n limit : Nat) (s : ScalarState) : Prop :=
  ScalarInvariant n limit s ∧ (s.2.val < limit → s.1.val % 10 ≠ 0)

private theorem scalar_count {n q k : Nat} (hn : 0 < n) (fit : n < 2 ^ 128)
    (value : n = q * 10 ^ k) : k ≤ 38 := by
  have qp : 0 < q := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at value
    omega
  by_contra! large
  have lower := Nat.pow_le_pow_right (by decide : 0 < 10) (show 39 ≤ k by omega)
  have product := Nat.le_mul_of_pos_left (10 ^ k) qp
  have tooLarge : (2 : Nat) ^ 128 ≤ 10 ^ 39 := by decide
  omega

private theorem count_add (n : U128) (count more : U32) (q : Nat) (hn : 0 < n.val)
    (value : n.val = q * 10 ^ (count.val + more.val)) :
    ∃ next, (count + more : Result U32) = .ok next ∧ next.val = count.val + more.val := by
  have bound := scalar_count hn n.hBounds value
  exact checked (U32.add_spec (x := count) (y := more) (by scalar_tac))

private theorem narrowed_strip (x : U128) (limit : U64) (small : x.val < 2 ^ 64) :
    ∃ q k, strip_u64_trailing_zeros (UScalar.cast .U64 x) limit = .ok (q, k) ∧
      x.val = q.val * 10 ^ k.val ∧ k.val ≤ limit.val ∧
      (x.val = 0 → k.val = 0) ∧
      (x.val ≠ 0 → k.val < limit.val → q.val % 10 ≠ 0) := by
  let word := UScalar.cast .U64 x
  have wordVal : word.val = x.val := by
    change x.val % (2 ^ 64) = x.val
    exact Nat.mod_eq_of_lt small
  obtain ⟨q, k, run, limitBound, _, value, zero, stopped⟩ := strip_u64_correct word limit
  dsimp only at value zero stopped
  rw [wordVal] at value zero stopped
  have same : strip_u64_trailing_zeros = feelite_decnum.decimal_factors.strip_u64_trailing_zeros := by rfl
  rw [same]
  exact ⟨q, k, run, value, limitBound, zero, stopped⟩

private theorem combine_counts {n x q k p : Nat}
    (input : n = x * 10 ^ k) (step : x = q * 10 ^ p) :
    n = q * 10 ^ (k + p) := by
  rw [input, step, Nat.add_comm k p, pow_add, Nat.mul_assoc]

set_option maxHeartbeats 800000 in
private theorem scalar_step [DecimalNormalizeExtract.ExternalFunctions]
    (tz : TrailingZerosContract) (n : U128) (limit : U64) (hn : 0 < n.val)
    (x : U128) (count : U32) (inv : ScalarInvariant n.val limit.val (x, count))
    (active : count.val < limit.val) (multiple : x.val % 10 = 0) :
    strip_u128_chunks_loop.body limit x count ⦃ cf => match cf with
      | .done s => ScalarFinished n.val limit.val s
      | .cont s => ScalarInvariant n.val limit.val s ∧ s.2.val < limit.val ∧
          s.1.val % 10 = 0 ∧ s.1.val < x.val ⦄ := by
  obtain ⟨value, bound⟩ := inv
  change n.val = x.val * 10 ^ count.val at value
  change count.val ≤ limit.val at bound
  have xpos : 0 < x.val := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at value
    omega
  let low := UScalar.cast .U64 x
  have lowVal : low.val = x.val % (2 ^ 64) := rfl
  have even : 2 ∣ low.val := by
    have h : 2 ∣ x.val := dvd_trans (by decide : 2 ∣ 10) (Nat.dvd_of_mod_eq_zero multiple)
    rw [lowVal]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    exact Nat.mod_eq_zero_of_dvd h
  obtain ⟨zeros, tzRun, _, tzVal⟩ := tz low
  have hasZero : 1 ≤ zeros.val := (tzVal 1 (by decide)).mp (by simpa using even)
  let old := core.convert.num.FromU64U32.from count
  have oldVal : old.val = count.val := core.convert.num.FromU64U32.from_val_eq _
  obtain ⟨remaining, remainingRun, remainingVal, _⟩ := checked
    (U64.sub_spec (x := limit) (y := old) (by omega))
  let chunk := core.cmp.impls.OrdU32.min zeros DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
  have chunkVal : chunk.val = min zeros.val 19 := by
    rw [core.cmp.impls.OrdU32.min_val, DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS]
    rfl
  let selected := core.cmp.impls.OrdU64.min remaining (core.convert.num.FromU64U32.from chunk)
  have selectedVal : selected.val = min (limit.val - count.val) (min zeros.val 19) := by
    rw [core.cmp.impls.OrdU64.min_val, core.convert.num.FromU64U32.from_val_eq, remainingVal,
      oldVal, chunkVal]
  let places := UScalar.cast .U32 selected
  have placesVal : places.val = selected.val := by
    change selected.val % 2 ^ 32 = selected.val
    exact Nat.mod_eq_of_lt (by omega)
  have hp : 0 < places.val := by omega
  have hp19 : places.val ≤ 19 := by omega
  have room : count.val + places.val ≤ limit.val := by omega
  obtain ⟨d, dRun, dVal⟩ := small_power10_correct places hp19
  let divisor := core.convert.num.FromU128U64.from d
  have divisorVal : divisor.val = 10 ^ places.val :=
    (core.convert.num.FromU128U64.from_val_eq d).trans dVal
  have divisorPos : 0 < divisor.val := by rw [divisorVal]; positivity
  obtain ⟨q, qRun, qVal⟩ := checked (U128.div_spec x (y := divisor) (Nat.ne_of_gt divisorPos))
  have divEq := Nat.mod_add_div x.val divisor.val
  rw [← qVal, Nat.mul_comm divisor.val, Nat.add_comm] at divEq
  have rLt : x.val % divisor.val < divisor.val := Nat.mod_lt _ divisorPos
  obtain ⟨product, productRun, productVal⟩ := checked
    (U128.mul_spec (x := q) (y := divisor) (by have := x.hBounds; scalar_tac))
  obtain ⟨rest, restRun, restVal, _⟩ := checked
    (U128.sub_spec (x := x) (y := product) (by omega))
  let r := UScalar.cast .U64 rest
  have restMod : rest.val = x.val % divisor.val := by omega
  have rVal : r.val = rest.val := by
    change rest.val % 2 ^ 64 = rest.val
    apply Nat.mod_eq_of_lt
    have vd : divisor.val = d.val := core.convert.num.FromU128U64.from_val_eq _
    have db : d.val < 2 ^ 64 := d.hBounds
    omega
  have divRem : x.val = q.val * 10 ^ places.val + r.val := by
    rw [rVal, restMod, ← divisorVal]
    exact divEq.symm
  have smallR : r.val < 10 ^ places.val := by rwa [rVal, restMod, ← divisorVal]
  unfold strip_u128_chunks_loop.body trailing_zero_chunk
  simp only [Std.lift, Std.bind_ok, remainingRun, tzRun, dRun, qRun, productRun, restRun,
    ← show old = core.convert.num.FromU64U32.from count from rfl,
    ← show low = UScalar.cast .U64 x from rfl,
    ← show chunk = core.cmp.impls.OrdU32.min zeros _ from rfl,
    ← show selected = core.cmp.impls.OrdU64.min remaining _ from rfl,
    ← show places = UScalar.cast .U32 selected from rfl,
    ← show divisor = core.convert.num.FromU128U64.from d from rfl,
    ← show r = UScalar.cast .U64 rest from rfl]
  by_cases zero : r = 0#u64
  · have exactValue : x.val = q.val * 10 ^ places.val := by simpa [zero] using divRem
    have after := combine_counts value exactValue
    obtain ⟨next, nextRun, nextVal⟩ := count_add n count places q.val hn after
    simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, nextRun, Std.bind_ok]
    let maxWord := core.convert.num.FromU128U64.from core.num.U64.MAX
    have maxVal : maxWord.val = 2 ^ 64 - 1 := core.convert.num.FromU128U64.from_val_eq _
    by_cases narrow : q ≤ maxWord
    · rw [ite_eq_left narrow]
      have narrowVal : q.val ≤ maxWord.val := narrow
      let nextWide := core.convert.num.FromU64U32.from next
      have nextWideVal : nextWide.val = next.val := core.convert.num.FromU64U32.from_val_eq _
      obtain ⟨remaining', remainRun, remainVal, _⟩ := checked
        (U64.sub_spec (x := limit) (y := nextWide) (by omega))
      obtain ⟨out, extra, stripRun, stripVal, extraBound, _, stop⟩ :=
        narrowed_strip q remaining' (by omega)
      have resultVal := combine_counts (show n.val = q.val * 10 ^ next.val by rwa [nextVal]) stripVal
      obtain ⟨total, totalRun, totalVal⟩ := count_add n next extra out.val hn resultVal
      simp only [← show nextWide = core.convert.num.FromU64U32.from next from rfl,
        remainRun, stripRun, Std.bind_ok, Std.uncurry_apply_pair, totalRun, WP.spec_ok]
      have outVal := core.convert.num.FromU128U64.from_val_eq out
      have qpos := (exact_remove_decreases exactValue xpos hp).1
      refine ⟨⟨?_, by dsimp; omega⟩, ?_⟩
      · simpa only [Prod.fst, Prod.snd, outVal, totalVal] using resultVal
      · intro below
        change total.val < limit.val at below
        rw [outVal]
        exact stop (Nat.ne_of_gt qpos) (by omega)
    · rw [ite_eq_right narrow]
      let nextWide := core.convert.num.FromU64U32.from next
      have nextWideVal : nextWide.val = next.val := core.convert.num.FromU64U32.from_val_eq _
      have ready : ScalarInvariant n.val limit.val (q, next) := ⟨by simpa only [nextVal] using after, by dsimp; omega⟩
      by_cases atLimit : nextWide = limit
      · rw [ite_eq_left atLimit, WP.spec_ok]
        exact ⟨ready, fun h => ((show ¬ next.val < limit.val by rw [← nextWideVal, atLimit]; omega) h).elim⟩
      · rw [ite_eq_right atLimit]
        have still : next.val < limit.val := by
          have ne : nextWide.val ≠ limit.val := fun e => atLimit (UScalar.eq_of_val_eq e)
          omega
        by_cases mod : q.val % 10 = 0
        · simp only [core.num.U128.is_multiple_of, UScalar.is_multiple_of, show (10#u128).val = 10 from rfl, mod,
            beq_self_eq_true, Std.bind_ok, ↓reduceIte, WP.spec_ok]
          exact ⟨ready, still, trivial, (exact_remove_decreases exactValue xpos hp).2⟩
        · simp [core.num.U128.is_multiple_of, UScalar.is_multiple_of, show (10#u128).val = 10 from rfl, mod, ready,
            ScalarFinished]
  · have rp : 0 < r.val := Nat.pos_of_ne_zero (fun value => zero (UScalar.eq_of_val_eq value))
    have hp19' := Nat.pow_le_pow_right (by decide : 0 < 10) hp19
    obtain ⟨⟨tail, removed⟩, stripRun, _, tailpos, tailclean, tailVal⟩ :=
      checked (strip_word_trailing_zeros_correct r rp (smallR.trans_le hp19'))
    have rel : r.val = tail.val * 10 ^ removed.val := tailVal.symm
    obtain ⟨less, _, clean⟩ := partial_remove divRem smallR rel tailpos tailclean
    obtain ⟨gap, gapRun, gapVal, _⟩ := checked (U32.sub_spec (x := places) (y := removed) less.le)
    obtain ⟨factor, factorRun, factorVal⟩ := small_power10_correct gap (by omega)
    let scale := core.convert.num.FromU128U64.from factor
    let tailWide := core.convert.num.FromU128U64.from tail
    have scaleVal : scale.val = 10 ^ gap.val := (core.convert.num.FromU128U64.from_val_eq _).trans factorVal
    have tailWideVal : tailWide.val = tail.val := core.convert.num.FromU128U64.from_val_eq _
    have combined : x.val = (q.val * scale.val + tailWide.val) * 10 ^ removed.val := by
      rw [Nat.add_mul, Nat.mul_assoc, scaleVal, ← pow_add,
        show gap.val + removed.val = places.val by omega, tailWideVal, ← rel]
      exact divRem
    have fits : q.val * scale.val + tailWide.val < 2 ^ 128 :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (combined ▸ x.hBounds)
    obtain ⟨scaled, scaledRun, scaledVal⟩ := checked
      (U128.mul_spec (x := q) (y := scale) (by have := U128.max_eq; omega))
    obtain ⟨out, outRun, outVal⟩ := checked
      (U128.add_spec (x := scaled) (y := tailWide) (by have := U128.max_eq; omega))
    have step : x.val = out.val * 10 ^ removed.val := by rwa [outVal, scaledVal]
    have after := combine_counts value step
    obtain ⟨next, nextRun, nextVal⟩ := count_add n count removed out.val hn after
    have outClean : out.val % 10 ≠ 0 := by
      rw [step, Nat.mul_div_cancel _ (by positivity)] at clean
      exact clean
    simp only [bne_iff_ne.mpr zero, ↓reduceIte, stripRun, Std.bind_ok, Std.uncurry_apply_pair,
      gapRun, factorRun, ← show scale = core.convert.num.FromU128U64.from factor from rfl,
      ← show tailWide = core.convert.num.FromU128U64.from tail from rfl,
      scaledRun, outRun, nextRun, WP.spec_ok]
    exact ⟨⟨by simpa only [nextVal] using after, by dsimp; omega⟩, fun _ => outClean⟩

set_option maxHeartbeats 800000 in
theorem strip_u128_correct [DecimalNormalizeExtract.ExternalFunctions] (tz : TrailingZerosContract) :
    ScalarPaddingPremise (fun n : U128 => n.val) strip_u128_trailing_zeros := by
  intro n limit
  let maxWord := core.convert.num.FromU128U64.from core.num.U64.MAX
  have maxVal : maxWord.val = 2 ^ 64 - 1 := core.convert.num.FromU128U64.from_val_eq _
  by_cases narrow : n ≤ core.convert.num.FromU128U64.from core.num.U64.MAX
  · have nv : n.val ≤ maxWord.val := narrow
    obtain ⟨q, k, run, value, bound, zero, stop⟩ := narrowed_strip n limit (by omega)
    have small : k.val ≤ 38 := by
      by_cases h : n.val = 0
      · simp [zero h]
      · exact scalar_count (Nat.pos_of_ne_zero h) n.hBounds value
    refine ⟨core.convert.num.FromU128U64.from q, k, ?_, bound, by omega, ?_, zero, ?_⟩
    · simp only [strip_u128_trailing_zeros, Std.lift, Std.bind_ok, narrow, ↓reduceIte, run,
        Std.uncurry_apply_pair]
    · change n.val = (core.convert.num.FromU128U64.from q).val * 10 ^ k.val
      rwa [core.convert.num.FromU128U64.from_val_eq]
    · simpa only [core.convert.num.FromU128U64.from_val_eq] using stop
  have hn : 0 < n.val := by
    change ¬ n.val ≤ maxWord.val at narrow
    omega
  have finish (stop : 0 < limit.val → n.val % 10 ≠ 0)
      (run : strip_u128_trailing_zeros n limit = .ok (n, 0#u32)) :
      ∃ q k, strip_u128_trailing_zeros n limit = .ok (q, k) ∧ k.val ≤ limit.val ∧
        k.val ≤ 77 ∧ n.val = q.val * 10 ^ k.val ∧
        (n.val = 0 → k.val = 0) ∧ (n.val ≠ 0 → k.val < limit.val → q.val % 10 ≠ 0) :=
    ⟨n, 0#u32, run, Nat.zero_le _, by decide, by simp, fun _ => rfl, fun _ h => stop h⟩
  by_cases noPlaces : limit = 0#u64
  · exact finish (by subst limit; exact fun h => (Nat.lt_irrefl _ h).elim)
      (by simp only [strip_u128_trailing_zeros, Std.lift, Std.bind_ok, narrow, ↓reduceIte, noPlaces])
  by_cases mod : n.val % 10 = 0
  swap
  · exact finish (fun _ => mod) (by
      simp only [strip_u128_trailing_zeros, Std.lift, Std.bind_ok, narrow, noPlaces, ↓reduceIte,
        core.num.U128.is_multiple_of, UScalar.is_multiple_of, show (10#u128).val = 10 from rfl,
        beq_iff_eq, mod])
  have loopRun : strip_u128_chunks n limit ⦃ ScalarFinished n.val limit.val ⦄ := by
    unfold strip_u128_chunks strip_u128_chunks_loop
    let invariant (s : ScalarState) :=
      ScalarInvariant n.val limit.val s ∧ s.2.val < limit.val ∧ s.1.val % 10 = 0
    apply loop.spec_decr_nat (fun s : ScalarState => s.1.val) invariant
    · rintro ⟨x, count⟩ ⟨inv, active, multiple⟩
      apply WP.spec_mono (scalar_step tz n limit hn x count inv active multiple)
      intro result
      cases result with
      | done _ => exact id
      | cont s => rintro ⟨inv', active', multiple', decreases⟩
                  exact ⟨⟨inv', active', multiple'⟩, decreases⟩
    · exact ⟨⟨by simp, Nat.zero_le _⟩,
        Nat.pos_of_ne_zero (fun e => noPlaces (UScalar.eq_of_val_eq e)), mod⟩
  obtain ⟨⟨q, k⟩, run, ⟨value, bound⟩, stopped⟩ := checked loopRun
  dsimp only [Prod.fst, Prod.snd] at value bound stopped
  have count := scalar_count hn n.hBounds value
  refine ⟨q, k, ?_, bound, by omega, value, fun h => (Nat.ne_of_gt hn h).elim, fun _ => stopped⟩
  simp only [strip_u128_trailing_zeros, Std.lift, Std.bind_ok, narrow, ↓reduceIte, noPlaces,
    core.num.U128.is_multiple_of, UScalar.is_multiple_of, show (10#u128).val = 10 from rfl, mod, beq_self_eq_true, run]

end Feelite.TrailingZeros
