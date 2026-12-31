import NearestRoot
import AggregateArithmetic
import OrderedTraversal
import DecimalClassificationProved
import RepeatedSample
import BoundaryStore
import NormalizeFromLeaves

namespace Feelite.RootMidpoint

open Aeneas Aeneas.Std
open DivisionSpec (exactValue decimalValue FixedExactDecimal)
open SquareRootStorageDecisionSpec (FiniteRoot)
open SquareRootMidpointSpec (Nearest)
open DecimalStorage (Fits)
open DecimalRootCaller (Classified RootStorageResult)
open feelite.number (WideSlots)
open RestatementView (ValidSlots)
open RootCall.diagnostic (Span)
open feelite_decnum

theorem places {q : ℚ} {d s k : ℕ} (fits : Fits d q)
    (midpoint : 4 * (10 : ℚ) ^ (2*s) * q = (2 * (k : ℚ) + 1)^2) : 2*s+2 ≤ d := by
  by_contra h
  obtain ⟨n, grid⟩ := DecimalStorage.grid fits
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ 2*s+2 by omega)
  have expo : d + j + 1 = 2*s+2 := by omega
  have eq : (n : ℚ) * 10 ^ j * 10 = 25 * (2*(k : ℚ)+1)^2 := by
    rw [← grid, ← midpoint]
    calc
      _ = q * 10 ^ (d+j+1) := by rw [pow_succ, pow_add]; ring
      _ = _ := by rw [expo, pow_add]; ring
  have integer : n * 10 ^ j * 10 = 25 * (2 * (k : ℤ) + 1)^2 := by exact_mod_cast eq
  have odd : Odd ((2 * (k : ℤ) + 1)^2) := (show Odd (2 * (k : ℤ) + 1) from ⟨k, rfl⟩).pow
  obtain ⟨r, hr⟩ := odd
  rw [hr] at integer
  omega

private theorem first (s : ℕ) :
    4 * (10 : ℚ) ^ (2*s) * decimalValue 25 (-((2*s+2 : ℕ) : ℤ)) = 1 := by
  rw [DivisionProof.decimalValue_eq, zpow_neg, zpow_natCast, pow_add]
  push_cast
  field_simp
  norm_num

theorem minimum {s k : ℕ} {q : ℚ}
    (midpoint : 4 * (10 : ℚ) ^ (2*s) * q = (2 * (k : ℚ) + 1)^2) :
    decimalValue 25 (-((2*s+2 : ℕ) : ℤ)) ≤ q := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (10 : ℚ) ^ (2*s))
  rw [first, midpoint]
  nlinarith [Nat.cast_nonneg (α := ℚ) k]

theorem possible (d s : ℕ) :
    (∃ (x : ℚ) (k : ℕ), Fits d x ∧
      4 * 10 ^ (2*s) * x = (2*(k : ℚ)+1)^2) ↔ 2*s+2 ≤ d := by
  constructor
  · rintro ⟨x, k, fit, mid⟩
    exact places fit mid
  · intro h
    have large : (25 : ℤ).natAbs < (10 : ℕ)^d :=
      lt_of_lt_of_le (show (25 : ℤ).natAbs < (10 : ℕ)^2 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨_, 0, ⟨25, 2*s+2, large, h, DivisionProof.decimalValue_eq _ _⟩, by rw [first]; norm_num⟩

theorem strict {a b k s d : ℕ} {x : ℚ} (hb : 0 < b) (scale : d < 2*s+2) (valid : Fits d x)
    (ratio : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = x)
    (near : Nearest a b k) :
    4*a < b * (2*k+1)^2 ∧ (0 < k → b * (2*k-1)^2 < 4*a) := by
  have no (i : ℕ) : 4*a ≠ b * (2*i+1)^2 := by
    intro eq
    have mid : 4 * (10 : ℚ)^(2*s) * x = (2*(i : ℚ)+1)^2 := by
      rw [← ratio, zpow_neg, zpow_natCast, Nat.mul_comm 2 s, pow_mul]
      have cast : 4*(a : ℚ) = b * (2*(i : ℚ)+1)^2 := by exact_mod_cast eq
      field_simp
      linarith
    have := places valid mid
    omega
  refine ⟨lt_of_le_of_ne near.1 (no k), ?_⟩
  intro pos
  refine lt_of_le_of_ne (near.2.1 pos) ?_
  rw [show 2*k-1 = 2*(k-1)+1 by omega]
  exact Ne.symm (no (k-1))

theorem sqrt (base : AggregateArithmetic.Calls)
    (someFn : ∀ (b : Bool) (v : FixedExactDecimal),
      core.bool.Bool.then_some b v = .ok (if b then some v else none))
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) (span : Span) (op : Str)
    (x : FixedExactDecimal) (scale : DecimalScale) (hs : scale.val ≤ 38)
    {d : ℕ} (stored : d ≤ 76) (fine : d < 2 * scale.val + 2)
    (valid : Fits d (exactValue x)) (nonnegative : 0 ≤ exactValue x)
    {a b : ℕ} (hb : 0 < b)
    (square : (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = exactValue x)
    (fin : FiniteRoot a b) (slots : WideSlots) (slotsValid : ValidSlots slots) :
  ∃ k, 4*a < b * (2*k+1)^2 ∧ (0 < k → b * (2*k-1)^2 < 4*a) ∧
      (a = b * k ^ 2 ∨ k < 10 ^ 76) ∧
      ∃ input v, fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
        RootCall.eval.builtin_transcendental.sqrt span op input scale = .ok (.Ok v) ∧
        Fits 76 (exactValue v) ∧
        exactValue v = decimalValue k (-(scale.val : ℤ)) ∧
        RootStorageResult slots span op v := by
  let domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts storage
  let arithmetic := AggregateArithmetic.arithmetic base
  obtain ⟨k, ⟨near, result⟩, _⟩ := NearestRoot.sqrt arithmetic someFn domain span op x scale
    hs (valid.widen stored) nonnegative hb square fin slots slotsValid
  obtain ⟨left, right⟩ := strict hb fine valid square near
  exact ⟨k, left, right, result⟩

open DivisionNormalizeCanonical (Canonical)
open Feelite.DecimalNormalization (DistanceFits MaxExponent)
open private prefix_correct from SquareRootResultStorageProof

private theorem store_canonical (a : SampleRatioLeaves.Arithmetic)
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (v : FixedExactDecimal)
    (domain : DistanceFits e.val) (run : fixed_sqrt.store_scaled_root words used e = .ok (.Ok v)) :
    Canonical v := by
  have room : used.val ≤ words.val.length := by
    have execution := run
    unfold fixed_sqrt.store_scaled_root at execution
    obtain ⟨_, index, _⟩ := NumberStorageProof.bind_returned execution
    change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := used } words.slice =
      _ at index
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at index
    split at index
    · assumption
    · exact (fail_not_ok index).elim
  obtain ⟨front, n, data, _, width, trim, call⟩ :=
    prefix_correct (SampleRatioLeaves.premises a).prepare.1.2 words used room
  have active : words.val.take n.val = front.val.take n.val := by
    rw [data, List.take_take, min_eq_left width]
  obtain ⟨result, raw, norm, _, fields, observed, _⟩ :=
    NormalizeFromLeaves.normalize_words_stored a.shared.search a.shared.zeros a.shared.multiply
      a.shared.firstMut a.view words n e false (width.trans room) (by rw [active]; exact trim.2.2) domain
  rw [call, norm, Std.bind_ok] at run
  subst result
  cases raw with
  | Ok d =>
    have same : DivisionSpec.toFixed d = v := core.result.Result.Ok.inj (Result.ok_injective run)
    exact same ▸ observed.2
  | Err e => cases e; cases Result.ok_injective run

private theorem zero_canonical (v : FixedExactDecimal)
    (run : fixed_exact.normalized.FixedExactDecimal.from_u64 0#u64 = .ok v) : Canonical v := by
  let z : FixedExactDecimal := ⟨Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64], 0#i64, false⟩
  have zero : DivisionSpec.coefficientValue z.coefficient = 0 := by decide +kernel
  have ctor : fixed_exact.normalized.FixedExactDecimal.from_u64 0#u64 = .ok z := by
    unfold fixed_exact.normalized.FixedExactDecimal.from_u64 fixed_exact.normalized.FixedExactDecimal.from_parts
    change Std.bind (Uint256.is_zero z.coefficient) _ = .ok z
    simp only [DivisionProof.is_zero_correct, zero, decide_true, Std.bind_ok, ite_true]
    rfl
  have eq : v = z := Result.ok_injective (run.symm.trans ctor)
  subst v
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun nz => (nz rfl).elim⟩

private theorem sample_canonical (a : SampleRatioLeaves.Arithmetic)
    (words : Slice U64) (n : SampleRatioCompose.Divisor) (e : I128) (scale : DecimalScale)
    (v : FixedExactDecimal)
    (run : fixed_sqrt.sample_ratio.sample_ratio words n e scale = .ok (.Ok v)) : Canonical v := by
  unfold fixed_sqrt.sample_ratio.sample_ratio at run
  obtain ⟨used, _, run⟩ := NumberStorageProof.bind_returned run
  obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
  split at run
  · obtain ⟨zero, hz, ret⟩ := NumberStorageProof.bind_returned run
    cases Result.ok_injective ret
    exact zero_canonical _ hz
  · obtain ⟨grid, _, run⟩ := NumberStorageProof.bind_returned run
    cases grid with
    | RoundedZero =>
      obtain ⟨zero, hz, ret⟩ := NumberStorageProof.bind_returned run
      cases Result.ok_injective ret
      exact zero_canonical _ hz
    | Scaled dir =>
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨s, _, run⟩ := NumberStorageProof.bind_returned run
      simp only [Std.lift, Std.bind_ok] at run
      obtain ⟨target, htarget, run⟩ := NumberStorageProof.bind_returned run
      have range : DistanceFits target.val := by
        have neg := HNeg.hNeg.step (core.convert.num.FromI128I32.from s) (by
          intro eq
          rw [core.convert.num.FromI128I32.from_val_eq] at eq
          scalar_tac)
        rw [htarget] at neg
        have val := (WP.spec_ok _).1 neg
        unfold DistanceFits MaxExponent
        scalar_tac
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨⟨⟨_, _⟩, _⟩, _, run⟩ := NumberStorageProof.bind_returned run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨⟨⟨_, _⟩, _⟩, _, run⟩ := NumberStorageProof.bind_returned run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _⟩, _, run⟩ := NumberStorageProof.bind_returned run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
      obtain ⟨exactRoot, _, run⟩ := NumberStorageProof.bind_returned run
      cases exactRoot
      · simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := NumberStorageProof.bind_returned run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
        obtain ⟨fits, _, run⟩ := NumberStorageProof.bind_returned run
        cases fits
        · simp only [Bool.false_eq_true, ite_false] at run
          cases Result.ok_injective run
        · simp only [ite_true] at run
          obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
          exact store_canonical a _ _ target v range run
      · simp only [ite_true] at run
        exact store_canonical a _ _ target v range run

private theorem sqrt_canonical (a : SampleRatioLeaves.Arithmetic)
    (span : RootCall.diagnostic.Span) (op : Str)
    (input : FixedExactDecimal) (scale : DecimalScale) (v : FixedExactDecimal)
    (run : RootCall.eval.builtin_transcendental.sqrt span op input scale = .ok (.Ok v)) :
    Canonical v := by
  unfold RootCall.eval.builtin_transcendental.sqrt at run
  obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
  obtain ⟨out, call, run⟩ := NumberStorageProof.bind_returned run
  cases out with
  | Ok y =>
    have same : y = v := core.result.Result.Ok.inj (Result.ok_injective run)
    subst v
    unfold fixed_sqrt.decimal_sqrt at call
    simp only [Std.lift, Std.bind_ok] at call
    obtain ⟨_, _, call⟩ := NumberStorageProof.bind_returned call
    obtain ⟨_, _, call⟩ := NumberStorageProof.bind_returned call
    obtain ⟨_, _, call⟩ := NumberStorageProof.bind_returned call
    exact sample_canonical a _ _ _ scale y call
  | Err err =>
    obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
    cases Result.ok_injective run

open VariancePreparation (raw evaluate report)
open VarianceCalculate (Iteration each)
open VarianceWords (Combine)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.number (Number)
open RestatementView (stored StoredValue IsNarrow WideReads SelectsNarrow withSlots)
open DecimalRootCaller (Mapped RootStore)
open private change_ratio finite_value kernelValue from NearestRoot

private theorem midpoint_kernel (a : SampleRatioLeaves.Arithmetic)
    {xs words n divisor exponent} (encoded : DecimalVariance.Encoded xs words n divisor exponent)
    (scale : DecimalScale) (hs : scale.val ≤ 38) (d k : ℕ)
    (ties : (d = 1 ∧ k = 0) ∨ (d = 3 ∧ k = 2))
    (variance : SampleVarianceMomentSpec.variance xs =
      (d : ℚ) / 4 * d * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2) :
    ∃ v, fixed_sqrt.sample_ratio.sample_ratio words n exponent scale = .ok (.Ok v) ∧
      exactValue v = decimalValue k (-(scale.val : ℤ)) := by
  obtain ⟨pos, ratio, out, run, correct⟩ := DecimalVariance.sample a encoded scale hs
  have reference : ((d ^ 2 : ℕ) : ℚ) / 4 * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 =
      SampleVarianceMomentSpec.variance xs := by rw [variance]; push_cast; ring
  have finite : FiniteRoot (d ^ 2) 4 := ⟨1, 5*d, by ring⟩
  have expected : Nearest (d ^ 2) 4 k := by
    rcases ties with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Nearest]
  obtain ⟨finite, nearest, _⟩ := change_ratio (by decide : 0 < 4) pos reference ratio finite expected
  have small : k < 10 ^ 76 := by omega
  have inside := fun h => small.not_ge ((SampleRatioCompose.range_iff pos nearest).mp h).2
  have value := finite_value pos finite nearest (correct.2 inside)
  have fit : Fits 38 (decimalValue k (-(scale.val : ℤ))) :=
    ⟨k, scale.val, by rcases ties with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide,
      hs, DivisionProof.decimalValue_eq _ _⟩
  cases out with
  | Ok v => exact ⟨v, run, value⟩
  | Err err => cases err; exact (value (fit.widen (by decide))).elim

private theorem midpoint_variance {xs : List FixedExactDecimal} {d : ℕ} {first odd : ℚ}
    (perm : (xs.map exactValue).Perm [odd, first, first, first]) (s : ℕ)
    (sep : |odd - first| = d * (10 : ℚ) ^ (-(s : ℤ))) :
    SampleVarianceMomentSpec.variance xs = (d : ℚ) / 4 * d * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 := by
  have length : xs.length = 4 := by simpa using perm.length_eq
  rw [RepeatedSample.variance_eq (m := 3) (by decide) perm, length, ← sq_abs, sep]
  push_cast
  ring

private theorem midpoint_narrow {v : FixedExactDecimal} {s k : ℕ} (hs : s ≤ 38)
    (small : k = 0 ∨ k = 2) (value : exactValue v = decimalValue k (-(s : ℤ)))
    (canonical : DivisionNormalizeCanonical.Canonical v) : SelectsNarrow v := by
  have bounds : IScalar.min .I64 ≤ (if k = 0 then 0 else -(s : ℤ)) ∧
      (if k = 0 then 0 else -(s : ℤ)) ≤ IScalar.max .I64 := by
    split <;> scalar_tac
  let e : I64 := I64.ofIntCore (if k = 0 then 0 else -(s : ℤ)) (by scalar_tac)
  let d : FixedExactDecimal := ⟨Array.make 4#usize [U64.ofNatCore k (by rcases small with rfl | rfl <;> decide),
    0#u64, 0#u64, 0#u64], e, false⟩
  have coeff : DivisionSpec.coefficientValue d.coefficient = k := by
    simp [d, DivisionSpec.coefficientValue, U64.ofNatCore_val_eq]
  have exp : d.exponent.val = if k = 0 then 0 else -(s : ℤ) := by simp only [d, e, I64.ofInt_val_eq]
  have form : DivisionNormalizeCanonical.Canonical d := by
    constructor
    · rw [coeff, exp]
      intro zero
      simp [zero, d]
    · rw [coeff]
      intro nonzero _
      rcases small with rfl | rfl
      · exact (nonzero rfl).elim
      · exact (by decide : ¬ (10 : ℤ) ∣ 2)
  have exact : exactValue d = decimalValue k (-(s : ℤ)) := by
    rw [DivisionSpec.exactValue, coeff, exp]
    rcases small with rfl | rfl <;> simp [d, DivisionProof.decimalValue_eq]
  have eq := DivisionNormalizeCanonical.canonical_unique canonical form (value.trans exact.symm)
  rw [eq]
  exact ⟨rfl, rfl, by rw [exp]; split <;> omega, by rw [exp]; split <;> omega⟩

private theorem boundary_value (v : StoredValue) : BoundarySpec.value v = exactValue v.1 := by
  unfold BoundarySpec.value
  rw [BoundaryCommon.valueOf_eq, DivisionSpec.exactValue, DivisionProof.decimalValue_eq]
  rfl

private theorem stored_map {xs : List Number} {vs : List StoredValue}
    (fields : List.Forall₂ (fun n v => stored n = v) xs vs) : xs.map stored = vs := by
  induction fields with
  | nil => rfl
  | cons head _ tail => simp only [List.map_cons, head, tail]

private theorem observed_input {input : Slice Number} {xs : List StoredValue}
    (fields : List.Forall₂ (fun n v => stored n = v) input.val xs)
    (valid : ∀ v ∈ xs, Fits 76 (BoundarySpec.value v)) :
    (raw input).map exactValue = xs.map BoundarySpec.value ∧
      ∀ x ∈ raw input, Fits 76 (exactValue x) := by
  have list := stored_map fields
  have raw_eq : raw input = xs.map Prod.fst := by
    rw [← list, List.map_map]
    rfl
  refine ⟨?_, ?_⟩
  · rw [raw_eq, List.map_map]
    exact List.map_congr_left fun v _ => (boundary_value v).symm
  · rw [raw_eq]
    intro x hx
    obtain ⟨v, mem, rfl⟩ := List.mem_map.mp hx
    rw [← boundary_value v]
    exact valid v mem

private theorem midpoint_call (a : SampleRatioLeaves.Arithmetic)
    (mac : MulCarryContract) (combine : Combine combine_ordered) (iter : Iteration each)
    (scale : DecimalScale) (hs : scale.val ≤ 38) (input : Slice Number)
    (valid : ∀ x ∈ raw input, Fits 76 (exactValue x))
    (reads : (∀ n ∈ input.val, IsNarrow n) ∨ WideReads)
    {first odd : ℚ} (perm : ((raw input).map exactValue).Perm [odd, first, first, first])
    (d k : ℕ) (ties : (d = 1 ∧ k = 0) ∨ (d = 3 ∧ k = 2))
    (sep : |odd - first| = d * (10 : ℚ) ^ (-(scale.val : ℤ))) :
    ∃ v, report input scale = .ok (.Ok v) ∧
      exactValue v = decimalValue k (-(scale.val : ℤ)) ∧
      SelectsNarrow v ∧
      ∀ (_ : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) slots span,
        ValidSlots slots → Mapped span (toStr "stddev") slots (evaluate slots input scale span) (.Ok v) := by
  have length : input.val.length = 4 := by simpa [raw] using perm.length_eq
  obtain ⟨p, divisor, prep, ready⟩ := VariancePreparation.prepared a (by omega) valid reads
  obtain ⟨num, calculate, encoded⟩ := VarianceCaller.encoded a mac combine iter
    valid ready
  obtain ⟨v, run, exact⟩ := midpoint_kernel a encoded scale hs d k ties (midpoint_variance perm _ sep)
  have narrow := midpoint_narrow hs (ties.imp And.right And.right) exact (sample_canonical a _ _ _ _ _ run)
  refine ⟨v, ?_, exact, narrow, ?_⟩
  · simp only [report, prep, calculate, Std.bind_ok, Std.uncurry_apply_pair, run]
  · intro domain slots span validSlots
    simpa only [evaluate, prep, calculate, Std.bind_ok, Std.uncurry_apply_pair] using
      DecimalRootCaller.stddev_of_sample domain slots span (toStr "stddev") num p.denominator scale
        (.Ok v) validSlots run

theorem zero (base : AggregateArithmetic.Calls)
    (someFn : ∀ (b : Bool) (v : FixedExactDecimal),
      core.bool.Bool.then_some b v = .ok (if b then some v else none))
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) (span : Span) (op : Str) (scale : DecimalScale)
    {d : ℕ} (stored : d ≤ 76) (room : 2 * scale.val + 2 ≤ d) (slots : WideSlots) (slotsValid : ValidSlots slots) :
  ∃ x, Fits d (exactValue x) ∧ exactValue x = decimalValue 25 (-((2*scale.val+2 : ℕ) : ℤ)) ∧
      ∃ input v, fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
        RootCall.eval.builtin_transcendental.sqrt span op input scale = .ok (.Ok v) ∧
        exactValue v = 0 ∧
        RootStore slots span op v ∧
        (∀ n out, RootCall.eval.numeric.store slots span op v = .ok (.Ok n, out) →
          out = slots) := by
  let domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts storage
  let arithmetic := AggregateArithmetic.arithmetic base
  let s := scale.val
  have large : (25 : ℤ).natAbs < (10 : ℕ)^d :=
    lt_of_lt_of_le (show (25 : ℤ).natAbs < (10 : ℕ)^2 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have fit : Fits d (decimalValue 25 (-((2*s+2 : ℕ) : ℤ))) :=
    ⟨25, 2*s+2, large, room, DivisionProof.decimalValue_eq _ _⟩
  obtain ⟨x, eq⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (fit.widen stored))
  have square : (1 : ℚ) / 4 * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = exactValue x := by
    rw [eq, DivisionProof.decimalValue_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      pow_add, Nat.mul_comm 2 s, pow_mul]
    push_cast
    field_simp
    norm_num
  have positive : 0 ≤ exactValue x := by rw [← square]; positivity
  have finite : FiniteRoot 1 4 := ⟨1, 5, by decide⟩
  obtain ⟨k, ⟨near, _, input, v, make, run, _, value, result⟩, _⟩ :=
    NearestRoot.sqrt arithmetic someFn domain span op x scale (by omega)
      (eq.symm ▸ fit.widen stored) positive (a := 1) (b := 4) (by decide) square finite slots slotsValid
  have kt : k = 0 := NearestRoot.nearest_same_rational (by decide : 0 < 4) (by decide : 0 < 4)
    (by rfl) near (show Nearest 1 4 0 by norm_num [Nearest])
  have vanishes : exactValue v = 0 := by simp [value, kt, DivisionProof.decimalValue_eq]
  have narrow := midpoint_narrow (s := 0) (by decide) (Or.inl rfl)
    (by simpa [DivisionProof.decimalValue_eq] using vanishes) (sqrt_canonical arithmetic span op input scale v run)
  have storage := result (fun h => (h narrow).elim)
  obtain ⟨⟨outcome, out⟩, put⟩ := storage.2 (.inl narrow)
  obtain ⟨_, same, fields⟩ := storage.1 (outcome, out) put
  obtain ⟨n, rfl, data⟩ := fields (.inl narrow)
  exact ⟨x, eq.symm ▸ fit, eq, input, v, make, run, vanishes, ⟨n, out, put, data⟩,
    fun n out run => (storage.1 (.Ok n, out) run).2.1 narrow⟩

noncomputable def evaluateMidpoint (slots : WideSlots) (input : Slice Number)
    (scale : DecimalScale) (span : Span) : DecimalRootCaller.Evaluation := do
  let p ← VariancePreparation.prepare input
  let (v, d) ← p.calculate
  RootCall.eval.builtin_aggregate.stddev slots v d scale (toStr "stddev") span

noncomputable def midpointReport (input : Slice Number) (scale : DecimalScale) :
    Result RootOutcome.Outcome := do
  let p ← VariancePreparation.prepare input
  let (v, d) ← p.calculate
  fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent scale

def FourTarget (observes : Result RootOutcome.Outcome → DecimalRootCaller.Evaluation → ℚ → Prop) : Prop :=
  AggregateArithmetic.Calls → MulCarryContract → Iteration each →
  ∀ slots span (scale : DecimalScale) (input : Slice Number) stored first odd (d k : ℕ),
    ValidSlots slots → scale.val ≤ 38 →
    ((∀ n ∈ input.val, IsNarrow n) ∨ WideReads) → List.Forall₂ (fun n v => RestatementView.stored n = v) input.val stored →
    (∀ x ∈ stored, Fits 76 (BoundarySpec.value x)) →
    (stored.map BoundarySpec.value).Perm [odd, first, first, first] →
    ((d = 1 ∧ k = 0) ∨ (d = 3 ∧ k = 2)) →
    |odd - first| = d * (10 : ℚ) ^ (-(scale.val : ℤ)) →
    observes (midpointReport input scale) (evaluateMidpoint slots input scale span)
      (decimalValue k (-(scale.val : ℤ)))

def FourReturned (r : BoundarySpec.Outcome RootCall.value.Value) (q : ℚ) : Prop :=
  ∃ n v, r = .Ok (.Number n) ∧ RestatementView.stored n = v ∧ BoundarySpec.value v = q ∧ v.2 = .Ok ()

def FourResult : Prop :=
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  FourTarget (fun _ run q => withSlots run (fun r => FourReturned r q))

def FourSelectsNarrow : Prop :=
  FourTarget (fun report _ _ => ∀ v, report = .ok (.Ok v) → SelectsNarrow v)

theorem four : FourResult ∧ FourSelectsNarrow := by
  constructor
  · intro storage base mac iter slots span scale input xs first odd d k validSlots hs reads fields valid perm ties sep
    let a := AggregateArithmetic.arithmetic base
    have combine := OrderedTraversal.supplies base.mean.search base.carry base.borrow
    obtain ⟨values, fit⟩ := observed_input fields valid
    obtain ⟨v, _, value, narrow, mapped⟩ :=
      midpoint_call a mac combine iter scale hs input fit reads (by rwa [values]) d k ties sep
    let domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
      DecimalClassificationProved.storageContracts storage
    have checked := (mapped domain slots span validSlots).1 (by
      rw [← kernelValue, value]
      exact ⟨k, scale.val, by rcases ties with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide,
        by omega, DivisionProof.decimalValue_eq _ _⟩) (fun h => (h narrow).elim)
    obtain ⟨out, run⟩ := checked.2 (.inl narrow)
    obtain ⟨_, validOut, published⟩ := checked.1 out run
    obtain ⟨n, number, data, classified⟩ := published (.inl narrow)
    refine ⟨out.1, out.2, run, validOut, n, stored n, number, rfl, ?_, ?_⟩
    · rw [boundary_value, data, value]
    · apply classified.2.mpr
      rw [← kernelValue, data, value]
      exact ⟨k, scale.val, by rcases ties with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide,
        hs, DivisionProof.decimalValue_eq _ _⟩
  · intro base mac iter slots span scale input xs first odd d k _ hs reads fields valid perm ties sep
    let a := AggregateArithmetic.arithmetic base
    have combine := OrderedTraversal.supplies base.mean.search base.carry base.borrow
    obtain ⟨values, fit⟩ := observed_input fields valid
    obtain ⟨v, run, _, narrow, _⟩ :=
      midpoint_call a mac combine iter scale hs input fit reads (by rwa [values]) d k ties sep
    intro y hy
    have same : v = y := core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans hy))
    exact same ▸ narrow

def TranslatedValues (h : ℤ) (d : ℕ) (xs : List StoredValue) : Prop :=
  let q := (10 : ℚ) ^ (-(38 : ℤ))
  xs.length = 4 ∧
    xs.map BoundarySpec.value = [h + d*q, h, h, h] ∧
    (∀ x ∈ xs, Fits 76 (BoundarySpec.value x)) ∧
    ¬ Fits 76 (SampleVarianceMomentSpec.variance (xs.map Prod.fst))

def TranslatedKernel (xs : List StoredValue) (k : ℕ) : Prop :=
  let encoded := DecimalVariance.Encoded (xs.map Prod.fst)
  (∃ words n divisor exponent, encoded words n divisor exponent) ∧
  ∀ words n divisor exponent, encoded words n divisor exponent →
    ∃ v, fixed_sqrt.sample_ratio.sample_ratio words n exponent 38#u8 = .ok (.Ok v) ∧
      exactValue v = k * (10 : ℚ) ^ (-(38 : ℤ))

def translatedFixed : Prop :=
  SampleRatioLeaves.Arithmetic → ∀ (h : ℤ), h.natAbs < 10^38 →
  ∀ (d k : ℕ), ((d = 1 ∧ k = 0) ∨ (d = 3 ∧ k = 2)) →
    ∃ xs, TranslatedValues h d xs ∧ TranslatedKernel xs k

def translatedInputs : Prop :=
  ∀ (xs : List StoredValue), xs.length = 4 →
    ∃ input : Slice Number, List.Forall₂ (fun n v => RestatementView.stored n = v) input.val xs

theorem translated :
  AggregateArithmetic.Calls → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  MulCarryContract → Iteration each →
  ∀ span (h : ℤ), h.natAbs < 10^38 →
  ∀ (d k : ℕ), ((d = 1 ∧ k = 0) ∨ (d = 3 ∧ k = 2)) →
    ∃ (xs : List StoredValue) (input : Slice Number),
      TranslatedValues h d xs ∧ TranslatedKernel xs k ∧ List.Forall₂ (fun n v => RestatementView.stored n = v) input.val xs ∧
      ∀ slots, ValidSlots slots →
        ((∀ n ∈ input.val, IsNarrow n) ∨ WideReads) →
        withSlots (evaluateMidpoint slots input 38#u8 span)
          (fun out => FourReturned out (k * (10 : ℚ) ^ (-(38 : ℤ)))) := by
  intro base storage mac iter span h small d k ties
  let domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts storage
  let a := AggregateArithmetic.arithmetic base
  let q := (10 : ℚ) ^ (-(38 : ℤ))
  have baseFits : Fits 76 (h : ℚ) := ⟨h, 0, by omega, by decide, by simp⟩
  have offset : Fits 76 ((h : ℚ) + d*q) := by
    refine ⟨h*10^38 + d, 38, by omega, by decide, ?_⟩
    dsimp only [q]
    rw [zpow_neg, zpow_neg]
    push_cast
    field_simp
  have build {value : ℚ} (fit : Fits 76 value) :
      ∃ v : StoredValue, exactValue v.1 = value := by
    obtain ⟨x, eq⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits fit)
    have hx : Fits 76 (PublicClassificationSpec.valueOf x) := by rwa [← kernelValue, eq]
    obtain ⟨n, _, fields, _⟩ :=
      (DecimalRootCaller.build x
        ⟨domain.classification, fun _ => domain.exponent trivial, domain.branch, domain.fromResidual⟩).1 hx
    exact ⟨RestatementView.storageFields n, by rw [fields, eq]⟩
  obtain ⟨u, hu⟩ := build baseFits
  obtain ⟨v, hv⟩ := build offset
  let xs := [v, u, u, u]
  have values : xs.map BoundarySpec.value = [h + d*q, h, h, h] := by
    simp [xs, boundary_value, hu, hv]
  have rawValues : (xs.map Prod.fst).map exactValue = [h + d*q, h, h, h] := by
    simp [xs, hu, hv]
  have valid : ∀ x ∈ xs, Fits 76 (BoundarySpec.value x) := by
    intro x hx
    have mem := List.mem_map_of_mem (f := BoundarySpec.value) hx
    rw [values] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
    exact mem.elim (fun e => e.symm ▸ offset) (fun e => e.symm ▸ baseFits)
  have rawValid : ∀ x ∈ xs.map Prod.fst, Fits 76 (exactValue x) := by
    intro x hx
    obtain ⟨v, mem, rfl⟩ := List.mem_map.mp hx
    rw [← boundary_value v]
    exact valid v mem
  have perm := List.Perm.of_eq rawValues
  have sep : |((h : ℚ) + d*q) - h| = d*q := by
    rw [add_sub_cancel_left, abs_of_nonneg (by unfold q; positivity)]
  let input : Slice Number := Slice.from (xs.map RestatementView.encode)
    (by have := Usize.cMax_bound_concrete.1; simp [xs]; omega)
  have inputFields : List.Forall₂ (fun n v => stored n = v) input.val xs := by
    change List.Forall₂ _ (xs.map RestatementView.encode) xs
    simp only [xs, List.map_cons, List.map_nil]
    repeat first
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | exact NumberStorageProof.encoded_fields (domain.exponent trivial) _ _
  refine ⟨xs, input, ⟨rfl, values, valid, ?_⟩, ?_, inputFields, ?_⟩
  · intro fit
    have variance := RepeatedSample.variance_eq (m := 3) (by decide) perm
    have mid : 4 * (10 : ℚ)^(2*38) * SampleVarianceMomentSpec.variance (xs.map Prod.fst) =
        (2 * ((d/2 : ℕ) : ℚ) + 1)^2 := by
      rw [variance, add_sub_cancel_left]
      unfold q
      rcases ties with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num [xs]
    have := places fit mid
    omega
  · refine ⟨DecimalVariance.encode a _ (by simp [xs]) (by have := Usize.cMax_bound_concrete.1; simp [xs]; omega) rawValid, ?_⟩
    intro words n divisor exponent encoded
    obtain ⟨v, run, eq⟩ := midpoint_kernel a encoded 38#u8 (by decide) d k ties
      (midpoint_variance perm 38 sep)
    exact ⟨v, run, by rw [eq, DivisionProof.decimalValue_eq]; rfl⟩
  · intro slots slotsValid reads
    have result := four.1 storage base mac iter slots span 38#u8 input xs
      h (h + d*q) d k slotsValid (by decide) reads inputFields valid (List.Perm.of_eq values) ties sep
    have value : decimalValue k (-((38#u8).val : ℤ)) = (k : ℚ) * (10 : ℚ) ^ (-(38 : ℤ)) := by
      rw [DivisionProof.decimalValue_eq]
      rfl
    rw [← value]
    exact result

end Feelite.RootMidpoint

#print axioms Feelite.RootMidpoint.places
#print axioms Feelite.RootMidpoint.minimum
#print axioms Feelite.RootMidpoint.possible
#print axioms Feelite.RootMidpoint.strict
#print axioms Feelite.RootMidpoint.sqrt
#print axioms Feelite.RootMidpoint.zero
#print axioms Feelite.RootMidpoint.four
#print axioms Feelite.RootMidpoint.translated
