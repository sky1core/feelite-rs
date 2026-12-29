import SampleRatioDigits
import MeanQuotientRunProof
import ScaledRadicandProof

namespace Feelite.SampleRatioScaledPrepare

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked Trimmed)
open ScaledRadicandSpec (Prepared Cut Division Digits)
open AggregateDecimalExpansionSpec (blocks Expansion)
open MeanQuotientSpec (Start)
open MeanQuotientRunSpec (Buffer Divisor word Premises)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

theorem workspace_run (words : Slice U64) (cap : Usize) :
    ∃ v : Buffer, workspace words cap = ok v ∧ v.val = words.val := by
  unfold workspace alloc.vec.Vec.extend_from_slice
  obtain ⟨copy, cloned, same, _⟩ := checked (List.clone_spec
    (clone := core.clone.CloneU64.clone) (l := words.val) (fun x _ => rfl))
  have fits : (alloc.vec.Vec.with_capacity U64 cap).length + words.length ≤ Usize.max := by
    simp [alloc.vec.Vec.with_capacity]
  rw [dite_eq_left fits, cloned, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val, same]
  simp [alloc.vec.Vec.with_capacity]

/-- The direction and distance that a grid stores for a numerator exponent `i`
and a denominator exponent `j`. -/
def Direction (g : ScaleDirection) (i j : Nat) : Prop :=
  match g with
  | .Down k => i < j ∧ k.val = ((j - i : Nat) : Int)
  | .Up h => j ≤ i ∧ h.val = ((i - j : Nat) : Int)

theorem scaled_run (p : Premises) (contracts : ScaledRadicandSpec.Contracts) {n : Divisor} {d : U64}
    (get : core.num.nonzero.NonZero.get word n = ok d) (s : Slice U64)
    (g : ScaleDirection) (i j : Nat) (direction : Direction g i j)
    (room : s.val.length + blocks (i - j) + 1 < Usize.max)
    (limit : i + j ≤ 2 ^ 100) :
    ∃ (val : PreparedRadicand) (k : U128) (a : Nat),
      prepare_radicand s n g = ok val ∧
      k.val = j - i ∧
      Prepared s d i j k (i - j) val.input.slice val.remainder val.discarded a
        val.sticky := by
  have drop : AggregateDecimalDownshiftSpec.Contracts := contracts.2.1
  have positive : 0 < d.val := by
    obtain ⟨v, getV, nz⟩ := p.nonzero.positive n
    rw [get] at getV
    simp only [ok.injEq] at getV
    subst getV
    exact Nat.pos_of_ne_zero nz
  have get' : core.num.nonzero.NonZero.get
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner n = ok d := get
  have finish : ∀ (k : U128) (h : Nat) (w : Slice U64) (a : Nat) (b : U64) (sticky : Bool)
      (coefficient : Buffer) (places : I128),
      k.val = j - i → h = i - j → Cut s k w a b sticky →
      coefficient.val = w.val → places.val = (h : Int) →
      ∃ (v : Buffer) (t : U64) (r : U64) (w' : Buffer),
        fixed_division.mean_quotient.divide_and_trim coefficient n = ok (r, w') ∧
        prepare_radicand_loop ⟨0#i128, places⟩ w' r (core.convert.num.FromU128U64.from d) =
          ok (v, t) ∧
        Prepared s d i j k h v.slice t b a sticky := by
    intro k h w a b sticky coefficient places down up cut same placesVal
    subst up
    obtain ⟨w', r, start⟩ := MeanQuotient.start_positive drop coefficient.slice d positive
    have divRun := MeanQuotientRun.divide_run_from_start p.buffer get start
    obtain ⟨q, used, division, usedRun, trimmed, data⟩ := start.run
    have sliceEq : coefficient.slice = w := by
      apply Slice.ext
      exact same
    rw [sliceEq] at division
    have wLen : w'.val.length ≤ s.val.length := by
      have h1 := start.width
      have h2 := cut.length
      have h3 : coefficient.slice.val.length = w.val.length := by rw [sliceEq]
      omega
    obtain ⟨v, t, grown⟩ := AggregateDecimalExpansion.expand contracts.2.2 w' r d (i - j) start.bound (fun _ => by omega)
    have loopRun := SampleRatioDigits.loop_run places grown.steps 0#i128
      (by rw [placesVal]; simp)
    have qLen : w'.val.length ≤ q.val.length := by
      rw [data, List.length_take]; exact Nat.min_le_right _ _
    have qValue : wordsValue w'.val = wordsValue q.val := by rw [data]; exact trimmed.value
    have value := grown.value
    unfold AggregateDecimalExpansionSpec.numerator at value
    have digits : Digits q r d (i - j) v t := by
      refine ⟨⟨used, w', usedRun, trimmed, data, grown⟩, ?_, ?_, grown.bound⟩
      · have := grown.length; omega
      · rw [← qValue]; exact value
    have expansion : wordsValue w.val * 10 ^ (i - j) = wordsValue v.val * d.val + t.val := by
      rw [division.pair.value, ← qValue]
      exact value
    refine ⟨v, t, r, w', divRun, loopRun,
      ⟨w, q, r, v, cut, division, digits, rfl⟩, ?_, ⟨grown.bound, cut.bound, cut.leading⟩, ?_⟩
    · have := grown.length
      change v.val.length ≤ s.val.length + blocks (i - j)
      omega
    · exact ScaledRadicand.scale _ _ _ _ _ _ _ _ _ _ positive down rfl cut.value cut.bound expansion
  unfold prepare_radicand
  unfold Direction at direction
  cases g with
  | Down kk =>
    obtain ⟨below, kkVal⟩ := direction
    have kVal : (IScalar.hcast .U128 kk).val = j - i := by
      rw [IScalar.hcast_val_eq, kkVal]
      show (((j - i : Nat) : Int) % 2 ^ 128).toNat = _
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast _
    obtain ⟨w, a, b, sticky, cut⟩ := ScaledRadicand.cut drop s (IScalar.hcast .U128 kk)
    have kNe : ¬ (IScalar.hcast .U128 kk).val = 0 := by omega
    have call := cut.call
    rw [ite_eq_right kNe] at call
    obtain ⟨out, q, discardRun, output, wVal, bEq, stickyEq⟩ := call
    obtain ⟨vec, vecRun, vecEq⟩ := checked
      (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 s (fun x _ => rfl))
    obtain ⟨coefficient3, truncRun, truncVal⟩ := p.buffer.truncate ⟨q⟩ out.used
    obtain ⟨v, t, r, w', divRun, loopRun, prepared⟩ := finish (IScalar.hcast .U128 kk)
      (i - j) w a b sticky coefficient3 0#i128 kVal rfl cut
      (by rw [truncVal, wVal]; rfl)
      (by have z : i - j = 0 := by omega
          rw [z]; rfl)
    refine ⟨⟨v, t, b, sticky⟩, IScalar.hcast .U128 kk, a, ?_, kVal, prepared⟩
    simp only [Std.bind_ok, vecRun, lift, alloc.vec.Vec.deref_mut, ← vecEq,
      discardRun, Std.uncurry_apply_pair, truncRun, divRun, get', loopRun, bEq, stickyEq]
  | Up hh =>
    obtain ⟨above, hhVal⟩ := direction
    have i128max : IScalar.max .I128 = 170141183460469231731687303715884105727 := by
      rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    have i128min : IScalar.min .I128 = -170141183460469231731687303715884105728 := by
      rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    have c18 : (18#i128).val = 18 := rfl
    have c19 : (19#i128).val = 19 := rfl
    obtain ⟨x, addRun, xVal⟩ := checked (IScalar.add_spec (x := hh) (y := 18#i128)
      (by rw [i128min, hhVal, c18]; omega) (by rw [i128max, hhVal, c18]; omega))
    rw [hhVal, c18] at xVal
    obtain ⟨y, quotRun, yVal⟩ := IScalar.div_spec (x := x) (y := 19#i128)
      (by rw [c19]; decide) (by rw [c19]; omega)
    have yBlocks : y.val = (blocks (i - j) : Nat) := by
      rw [yVal, xVal, c19, Int.tdiv_eq_ediv_of_nonneg (by omega)]
      unfold blocks
      omega
    have pw : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
      rw [Usize.max_def, Usize.numBits_def]
    have appVal : (IScalar.hcast .Usize y).val = blocks (i - j) := by
      rw [IScalar.hcast_val_eq, yBlocks]
      have small : blocks (i - j) < 2 ^ UScalarTy.Usize.numBits := by omega
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast small)]
      exact Int.toNat_natCast _
    obtain ⟨i3, i3Run, i3Val⟩ := checked (Usize.add_spec (x := Slice.len s)
      (y := IScalar.hcast .Usize y) (by
        have : (Slice.len s).val = s.val.length := rfl
        rw [this, appVal]; omega))
    obtain ⟨cap, capRun, _⟩ := checked (Usize.add_spec (x := i3) (y := 1#usize) (by
        have l : (Slice.len s).val = s.val.length := rfl
        have one : (1#usize).val = 1 := rfl
        have i3V : i3.val = (Slice.len s).val + (IScalar.hcast .Usize y).val := i3Val
        rw [i3V, l, appVal, one]; omega))
    obtain ⟨v0, workRun, v0Val⟩ := workspace_run s cap
    obtain ⟨w, a, b, sticky, cut⟩ := ScaledRadicand.cut drop s 0#u128
    have call := cut.call
    rw [ite_eq_left (show (0#u128).val = 0 from rfl)] at call
    obtain ⟨wEq, bEq, stickyEq⟩ := call
    obtain ⟨v, t, r, w', divRun, loopRun, prepared⟩ := finish 0#u128 (i - j) w a b
      sticky v0 hh (by have z : j - i = 0 := by omega
                       rw [z]; rfl) rfl cut (by rw [v0Val, wEq]) hhVal
    refine ⟨⟨v, t, b, sticky⟩, 0#u128, a, ?_,
      (by have z : j - i = 0 := by omega
          rw [z]; rfl), prepared⟩
    simp only [Std.bind_ok, addRun, quotRun, lift, i3Run, capRun, workRun,
      Std.uncurry_apply_pair, divRun, get', loopRun, bEq, stickyEq]

#print axioms scaled_run

end Feelite.SampleRatioScaledPrepare
