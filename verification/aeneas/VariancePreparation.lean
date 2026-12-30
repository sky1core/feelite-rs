import VariancePrepareCalls
import DeviationPrecision
import DecimalTextRenderingHost

namespace Feelite.VariancePreparation

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open SumGroupsSpec (Converted magnitude)
open SampleVarianceMomentSpec (Row Profile Basis nonzero)
open MeanQuotientRunSpec (word Divisor)
open DivisionProof (checked)
open DecimalStorage (Fits)
open VarianceCaller (Prepared)
open VarianceCalculate (Iteration each Decimals)
open VarianceWords (Combine)
open RootCall.number (Number)
open feelite.number (WideSlots)
open RestatementView (stored IsNarrow WideReads ValidSlots Run SelectsNarrow StoreValue)
open private read_fields from DecimalTextRenderingHost
open private classified from RootPublicationTarget
open RootCall.eval.builtin_aggregate.variance (Plan VarianceNumerator)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.diagnostic (Span)
open feelite_decnum
open private alignment logical measured from DecimalVariance
open private shift from VarianceFold

noncomputable section

abbrev raw (xs : Slice Number) : List FixedExactDecimal :=
  xs.val.map (fun n => (stored n).1)

def collect : List Number → Decimals → Result Decimals
  | [], out => .ok out
  | x :: xs, out => do
    let y ← RootCall.number.Number.logical_operand x
    let zero ← Uint256.is_zero y.coefficient
    let next ← if zero then .ok out else alloc.vec.Vec.push out y
    collect xs next

theorem collected {xs : List Number} {ys : List FixedExactDecimal} (start : Decimals)
    (conv : Converted (xs.map (fun n => (stored n).1)) ys)
    (reads : (∀ x ∈ xs, IsNarrow x) ∨ WideReads)
    (room : start.val.length + xs.length ≤ Usize.max) :
    ∃ out, collect xs start = .ok out ∧ out.val = start.val ++ nonzero ys := by
  induction xs generalizing start ys with
  | nil =>
    cases conv
    exact ⟨_, rfl, by simp [nonzero]⟩
  | cons x xs ih =>
    cases conv with
    | @cons _ y _ ys item tail =>
      have read : RootCall.number.Number.logical_operand x = .ok y := by
        unfold RootCall.number.Number.logical_operand
        have field := read_fields x fun wide =>
          reads.elim (fun narrow => (wide (narrow x List.mem_cons_self)).elim) id
        rw [field, Std.bind_ok]
        exact item.call
      have rest : (∀ x ∈ xs, IsNarrow x) ∨ WideReads :=
        reads.imp (fun narrow x hx => narrow x (List.mem_cons_of_mem _ hx)) id
      have test := item.zeroTest
      unfold magnitude at test
      rw [List.length_cons] at room
      rw [collect]
      simp only [read, test, Std.bind_ok]
      by_cases zero : coefficientValue y.coefficient = 0
      · obtain ⟨out, call, eq⟩ := ih start tail rest (by omega)
        exact ⟨out, by simpa [zero] using call, by simpa [nonzero, zero] using eq⟩
      · obtain ⟨v, pushed, data⟩ := checked (alloc.vec.Vec.push_spec start y (by omega))
        obtain ⟨out, call, eq⟩ := ih v tail rest (by rw [data, List.length_append]; simp; omega)
        exact ⟨out, by simpa [zero, pushed] using call, by simpa [nonzero, zero, data] using eq⟩

def minimum : List FixedExactDecimal → Result (Option I64)
  | [] => .ok none
  | x :: xs => do
    let e := x.exponent
    let rest ← minimum xs
    .ok (some (match rest with
      | none => e
      | some b => if e.val ≤ b.val then e else b))

private theorem least (xs : List FixedExactDecimal) :
    (xs = [] ∧ minimum xs = .ok none) ∨
      ∃ x ∈ xs, minimum xs = .ok (some x.exponent) ∧ ∀ y ∈ xs, x.exponent.val ≤ y.exponent.val := by
  induction xs with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    right
    rcases ih with ⟨rfl, _⟩ | ⟨y, mem, call, low⟩
    · exact ⟨x, List.mem_cons_self, by simp [minimum], by simp⟩
    · rw [minimum]
      simp only [call, Std.bind_ok]
      by_cases le : x.exponent.val ≤ y.exponent.val
      · refine ⟨x, List.mem_cons_self, by simp [le], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | tail
        · exact le_rfl
        · exact le.trans (low z tail)
      · refine ⟨y, List.mem_cons_of_mem x mem, by simp [le], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | tail
        · exact le_of_not_ge le
        · exact low z tail

theorem basis (ys : List FixedExactDecimal) :
    ∃ opt, minimum (nonzero ys) = .ok opt ∧ Basis ys (opt.getD 0#i64) := by
  rcases least (nonzero ys) with ⟨empty, call⟩ | ⟨x, hx, call, low⟩
  · exact ⟨none, call, by simp [empty], Or.inl ⟨empty, rfl⟩⟩
  · exact ⟨some x.exponent, call, low, Or.inr ⟨x, hx, rfl⟩⟩

def width (b : I64) (x : FixedExactDecimal) : Result U128 := do
  let u ← payload.integer_words x.coefficient.to_slice
  let words ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    x.coefficient.to_slice { «end» := u }
  let d ← RootCall.eval.builtin_aggregate.variance.Basis.sample_shift b x.exponent
  let v ← wide.mean.decimal_alignment_steps (core.convert.num.FromU128U64.from d)
  UScalar.cast .U128 words.len + v

theorem width_row {b : I64} {x : FixedExactDecimal} {k : ℕ} (row : Row b x k)
    (small : k ≤ 12) : ∃ n, width b x = .ok n ∧ n.val = k := by
  obtain ⟨u, p, v, trim, valid, _, shiftVal, steps, _, eq⟩ := row.width
  have room : u.val ≤ x.coefficient.to_slice.val.length := by
    rw [DivisionProof.slice_array_val]
    exact valid.1
  obtain ⟨words, read, data⟩ := VarianceWords.readPrefix _ _ room
  have len : words.len.val = u.val := by
    rw [Slice.len_val, Slice.length, data, List.length_take_of_le room]
  obtain ⟨d, shifted, size⟩ := shift row
  have cast : core.convert.num.FromU128U64.from d = p := by
    apply UScalar.eq_of_val_eq
    rw [core.convert.num.FromU128U64.from_val_eq, size, shiftVal]
  have w : (UScalar.cast .U128 words.len).val = u.val := by
    have h := UScalar.cast_inBounds_spec .U128 words.len (by
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq, len]; omega)
    simpa only [Std.lift, WP.spec_ok, len] using h
  obtain ⟨n, add, value⟩ := checked (U128.add_spec (x := UScalar.cast .U128 words.len)
    (y := v) (by rw [U128.max_eq, w]; omega))
  exact ⟨n, by simp only [width, trim, read, shifted, cast, steps, Std.bind_ok, add], by omega⟩

def widths (b : I64) : List FixedExactDecimal → U128 → Result U128
  | [], w => .ok w
  | x :: xs, w => do
    let n ← width b x
    widths b xs (if w.val ≤ n.val then n else w)

private theorem peak {b : I64} {xs : List FixedExactDecimal} {k : ℕ}
    (runs : ∀ x ∈ xs, ∃ n, width b x = .ok n ∧ n.val ≤ k)
    (w : U128) (bound : w.val ≤ k) :
    ∃ out, widths b xs w = .ok out ∧ out.val ≤ k ∧ w.val ≤ out.val ∧
      ∀ x ∈ xs, ∀ n, width b x = .ok n → n.val ≤ out.val := by
  induction xs generalizing w with
  | nil => exact ⟨w, rfl, bound, le_rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, run, le⟩ := runs x List.mem_cons_self
    let next := if w.val ≤ n.val then n else w
    have val : next.val = max w.val n.val := by
      unfold next
      split <;> omega
    obtain ⟨out, call, small, large, peak⟩ :=
      ih (fun y hy => runs y (List.mem_cons_of_mem _ hy)) next (by omega)
    refine ⟨out, by simp only [widths, run, Std.bind_ok]; exact call, small, by omega, ?_⟩
    intro y hy m result
    rcases List.mem_cons.mp hy with rfl | tail
    · rw [run, ok.injEq] at result
      subst m
      omega
    · exact peak y tail m result

theorem profile {ys : List FixedExactDecimal} {b : I64} {w : ℕ}
    (p : Profile ys b w) (small : w ≤ 12) :
    ∃ n, widths b (nonzero ys) 0#u128 = .ok n ∧ n.val = w := by
  have runs : ∀ x ∈ nonzero ys, ∃ n, width b x = .ok n ∧ n.val ≤ w := by
    intro x hx
    obtain ⟨k, row, le⟩ := p.1 x hx
    obtain ⟨n, run, eq⟩ := width_row row (by omega)
    exact ⟨n, run, eq.trans_le le⟩
  obtain ⟨out, call, le, _, high⟩ := peak runs 0#u128 (by simp)
  refine ⟨out, call, le_antisymm le ?_⟩
  rcases p.2 with ⟨_, rfl⟩ | ⟨x, hx, row⟩
  · exact Nat.zero_le _
  obtain ⟨n, run, eq⟩ := width_row row small
  exact eq.symm.trans_le (high x hx n run)

def denominator (samples : U64) : Result Divisor := do
  let one ← core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN
  let less ← samples - 1#u64
  let count ← samples * less
  let extra ← count - 1#u64
  let start ← core.num.nonzero.NonZero.get word one
  let den ← core.num.nonzero.NonZero.new word (UScalar.saturating_add start extra)
  core.option.Option.unwrap den

theorem denominator_count (p : MeanQuotientRunSpec.Premises) {n : U64}
    (two : 2 ≤ n.val) (size : n.val ≤ 2 ^ 20) :
    ∃ (divisor : Divisor) (d : U64), denominator n = .ok divisor ∧ 0 < d.val ∧
      d.val = n.val * (n.val - 1) ∧
      core.num.nonzero.NonZero.new word d = .ok (some divisor) ∧
      core.num.nonzero.NonZero.get word divisor = .ok d := by
  obtain ⟨one, made, read⟩ := DecimalSqrt.min_run p
  obtain ⟨less, sub, le, _⟩ := checked (U64.sub_spec (x := n) (y := 1#u64) (by simp; omega))
  have pred : less.val = n.val - 1 := by simpa using le
  have bound := Nat.mul_le_mul size (show less.val ≤ 2 ^ 20 by omega)
  obtain ⟨count, mul, num⟩ := checked (U64.mul_spec (x := n) (y := less) (by rw [U64.max_eq]; omega))
  have pos : 0 < count.val := num.symm ▸ Nat.mul_pos (by omega) (by omega)
  obtain ⟨extra, subone, value, _⟩ := checked (U64.sub_spec (x := count) (y := 1#u64) (by simp; omega))
  have inc : 1 + extra.val = count.val := by simp at value; omega
  have sat : UScalar.saturating_add 1#u64 extra = count := by
    apply UScalar.eq_of_val_eq
    change min (UScalar.max .U64) (1 + extra.val) % 2 ^ 64 = count.val
    rw [inc, UScalar.max_UScalarTy_U64_eq, U64.max_eq, min_eq_right (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨d, wrap, get⟩ := p.nonzero.wrap count pos.ne'
  refine ⟨d, count, ?_, pos, by rw [num, pred], wrap, get⟩
  simp only [denominator, made, sub, mul, subone, read, sat, wrap, Std.bind_ok,
    core.option.Option.unwrap]
  rfl

def prepare (input : Slice Number) : Result Plan := do
  let count := UScalar.cast .U64 input.len
  let den ← denominator count
  let values ← collect input.val (alloc.vec.Vec.with_capacity FixedExactDecimal input.len)
  let opt ← minimum values.val
  let base := opt.getD 0#i64
  let words ← widths base values.val 0#u128
  .ok ⟨values, words, base, count, den⟩

theorem prepared (a : SampleRatioLeaves.Arithmetic)
    {input : Slice Number} (two : 2 ≤ input.val.length) (size : input.val.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ raw input, Fits 76 (exactValue x))
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads) :
    ∃ p d, prepare input = .ok p ∧ Prepared (raw input) p d := by
  have leaves := SampleRatioLeaves.premises a
  have len : (raw input).length = input.val.length := List.length_map _
  have count : (UScalar.cast .U64 input.len).val = input.val.length := by
    have cast := UScalar.cast_inBounds_spec .U64 input.len (by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, Slice.len_val, Slice.length]; omega)
    simpa only [Std.lift, WP.spec_ok, Slice.len_val, Slice.length] using cast
  obtain ⟨divisor, d, den, pos, num, wrap, get⟩ :=
    denominator_count leaves.mean (n := UScalar.cast .U64 input.len) (by omega) (by omega)
  obtain ⟨ys, conv⟩ := SumGroups.convert SumGroups.padding (MeanGrouping.padding a.shared) (raw input)
  let start := alloc.vec.Vec.with_capacity FixedExactDecimal input.len
  have empty : start.val = [] := by simp [start, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨values, fill, data⟩ := collected (xs := input.val) start conv reads
    (by rw [empty, List.length_nil, Nat.zero_add]; exact input.property)
  rw [empty, List.nil_append] at data
  obtain ⟨opt, leastCall, base⟩ := basis ys
  obtain ⟨w, widthProof⟩ := SampleVarianceMoment.profile ⟨alignment a, leaves.prepare⟩ ys _ base
  obtain ⟨out, widthsCall, value⟩ := profile widthProof (measured conv valid base widthProof).1
  let p : Plan := ⟨values, out, opt.getD 0#i64, UScalar.cast .U64 input.len, divisor⟩
  refine ⟨p, d, ?_, ⟨ys, conv, data, base, ?_⟩, count.trans len.symm, pos, ?_, wrap, get⟩
  · unfold start at fill
    simp only [prepare, den, fill, data, leastCall, widthsCall, Std.bind_ok, p]
  · simpa only [p, value] using widthProof
  · rw [num, count, len]

open RootCall.eval.builtin_aggregate (stddev)
open DecimalRootCaller (Classified Mapped Evaluation)
open DeviationPrecision (Opposite)
open private endpoint_fits overflow_for_slots from DeviationPrecision

def report (input : Slice Number) (scale : DecimalScale) : Result RootOutcome.Outcome := do
  let p ← prepare input
  let (v, d) ← p.calculate
  fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent scale

def evaluate (slots : WideSlots) (input : Slice Number) (scale : DecimalScale) (span : Span) : Evaluation := do
  let p ← prepare input
  let (v, d) ← p.calculate
  stddev slots v d scale (toStr "stddev") span

theorem sample (a : SampleRatioLeaves.Arithmetic)
    (domain : (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) {input : Slice Number}
    (two : 2 ≤ input.val.length) (size : input.val.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ raw input, Fits 76 (exactValue x))
    (slots : WideSlots) (slotsValid : ValidSlots slots)
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads) :
  ∃ x y : ℕ, 0 < y ∧
      (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = SampleVarianceMomentSpec.variance (raw input) ∧
      ∃ out, Mapped span (toStr "stddev") slots (evaluate slots input scale span) out ∧
        SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) out := by
  obtain ⟨p, d, build, ready⟩ := prepared a two size valid reads
  obtain ⟨v, run, positive, value, out, mapped, correct⟩ :=
    (VarianceCaller.sample a domain mac combine iter span scale hs (raw input)
      (by simpa [raw] using two) (by simpa [raw] using size) valid slots slotsValid).2 p d ready
  refine ⟨_, _, positive, value, out, ?_, correct⟩
  simpa only [evaluate, build, run, Std.bind_ok, Std.uncurry_apply_pair] using mapped

private theorem reject_pair (a : SampleRatioLeaves.Arithmetic)
    (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) {input : Slice Number}
    (pair : Opposite (raw input) scale.val) (slots : WideSlots)
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads) :
  evaluate slots input scale span = DecimalRootCaller.overflow slots span (toStr "stddev") := by
  have len : input.val.length = 2 := by simpa [raw] using pair.length_eq
  have valid := DeviationPrecision.fits_pair hs pair
  obtain ⟨p, d, build, ready⟩ := prepared a (input := input) (by omega) (by omega)
    (fun x hx => (valid x hx).widen (Nat.sub_le ..)) reads
  obtain ⟨v, run, call⟩ :=
    (overflow_for_slots a mac combine iter span scale hs pair slots).2 p d ready
  simpa only [evaluate, build, run, Std.bind_ok, Std.uncurry_apply_pair] using call

theorem overflow (a : SampleRatioLeaves.Arithmetic)
    (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) {input : Slice Number}
    (pair : Opposite (raw input) scale.val) (slots : WideSlots) (_slotsValid : ValidSlots slots)
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads) :
  evaluate slots input scale span = DecimalRootCaller.overflow slots span (toStr "stddev") :=
  reject_pair a mac combine iter span scale hs pair slots reads

private theorem endpoint_number {s : ℕ} (hs : s ≤ 38)
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (negative : Bool) :
    ∃ n : Number, IsNarrow n ∧ Classified (stored n) ∧
      exactValue (stored n).1 = if negative then -DeviationPrecision.endpoint s else DeviationPrecision.endpoint s := by
  have upper : 75 - s ≤ 75 := Nat.sub_le ..
  let e : I64 := I64.ofIntCore (75 - s : ℕ) (by scalar_tac)
  let d : FixedExactDecimal :=
    ⟨Array.make 4#usize [8#u64, 0#u64, 0#u64, 0#u64], e, negative⟩
  have exponent : e.val = (75 - s : ℕ) := I64.ofInt_val_eq _
  have selection : SelectsNarrow d := by
    change some 0#u64 = some 0#u64 ∧ some 0#u64 = some 0#u64 ∧
      -(2^31 : ℤ) ≤ e.val ∧ e.val < 2^31
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [exponent] <;> omega
  have eq : exactValue d = if negative then -DeviationPrecision.endpoint s else DeviationPrecision.endpoint s := by
    unfold exactValue
    change decimalValue (if negative then -(_) else _) e.val = _
    rw [exponent, DivisionProof.decimalValue_eq, zpow_natCast]
    cases negative <;> simp [d, coefficientValue, DeviationPrecision.endpoint]
  have fit : Fits 76 (exactValue d) := by
    have positive := (endpoint_fits hs).widen (Nat.sub_le 76 s)
    rw [eq]
    cases negative
    · exact positive
    · exact DecimalStorage.neg positive
  have fit' : Fits 76 (DecimalStoredNumber.rational d) := by
    rw [exactValue, DivisionProof.decimalValue_eq] at fit
    exact fit
  have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (DecimalStoredNumber.rational d)) :=
    ⟨domain.classification, fun _ => domain.exponent trivial, domain.branch, domain.fromResidual⟩
  obtain ⟨r, allowed, _, good, _⟩ := DecimalStoredNumber.storage_selected d library
  obtain ⟨choice, _, fields, selected⟩ := good fit'
  obtain ⟨chosen, choose, _, _, width⟩ := NumberStorageProof.selected (domain.exponent trivial) d r
  obtain ⟨narrow, narrowChoice⟩ := width.mp selection
  have same := (Result.ok_injective (selected.symm.trans choose)).trans narrowChoice
  rw [same] at fields
  change stored (.Narrow narrow : Number) = (d, r) at fields
  exact ⟨.Narrow narrow, trivial, fields ▸ classified d r allowed, by rw [fields, eq]⟩

theorem calls_iff (a : SampleRatioLeaves.Arithmetic)
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) (digits : ℕ)
    (slots : WideSlots) (slotsValid : ValidSlots slots) :
  let admissible := fun (input : Slice Number) =>
    2 ≤ input.val.length ∧ input.val.length ≤ 2 ^ 20 ∧
      (∀ x ∈ input.val, Classified (stored x)) ∧
      (∀ x ∈ raw input, Fits digits (exactValue x))
  let succeeded := fun (input : Slice Number) => ∃ r : Number, ∃ out : WideSlots,
    evaluate slots input scale span = .ok (.Ok (.Number r), out) ∧
      Classified (stored r) ∧ Fits 76 (exactValue (stored r).1)
  ((∀ input, admissible input → succeeded input) → digits + scale.val ≤ 75) ∧
  (digits + scale.val ≤ 75 → ∀ input, admissible input →
    (∀ n ∈ input.val, IsNarrow n ∨ WideReads) →
    ∃ x y : ℕ, 0 < y ∧
      (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = SampleVarianceMomentSpec.variance (raw input) ∧
      ∃ v, report input scale = .ok (.Ok v) ∧
        SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) (.Ok v) ∧
        ((¬ SelectsNarrow v → StoreValue) →
          Run (DecimalRootCaller.PublicationReturns slots v) (evaluate slots input scale span)
            (fun (reply, out) => ValidSlots out ∧
              ((SelectsNarrow v ∨ StoreValue) →
                ∃ n, reply = .Ok (.Number n) ∧ Classified (stored n) ∧ Fits 76 (exactValue (stored n).1))))) := by
  constructor
  · intro all
    by_contra! wide
    obtain ⟨x, xn, xc, xv⟩ := endpoint_number hs domain false
    obtain ⟨y, yn, yc, yv⟩ := endpoint_number hs domain true
    let input : Slice Number := Slice.from [x, y] (by have := Usize.cMax_bound_concrete.1; simp; omega)
    have pair : Opposite (raw input) scale.val := by
      simp [Opposite, raw, input, xv, yv]
    have run := overflow a mac combine iter span scale hs pair slots slotsValid
      (Or.inl (by simpa [input] using And.intro xn yn))
    obtain ⟨n, out, call, _, _⟩ := all input
      ⟨by simp [input], by simp [input], by simpa [input] using And.intro xc yc,
        fun z hz => (DeviationPrecision.fits_pair hs pair z hz).widen (by omega)⟩
    exact DecimalRootCaller.overflow_ne slots span _ n out (run.symm.trans call)
  · intro space input admissible reads
    obtain ⟨two, size, _, valid⟩ := admissible
    have inputFits : ∀ x ∈ raw input, Fits 76 (exactValue x) :=
      fun x hx => (valid x hx).widen (by omega)
    have canRead : (∀ n ∈ input.val, IsNarrow n) ∨ WideReads := by
      by_cases h : WideReads
      · exact Or.inr h
      · exact Or.inl fun n hn => (reads n hn).resolve_right h
    obtain ⟨p, d, build, ready⟩ := prepared a two size inputFits canRead
    obtain ⟨v, calculate, encoded⟩ := VarianceCaller.encoded a mac combine iter
      (by simpa [raw] using size) inputFits ready
    obtain ⟨pos, value, out, call, correct⟩ := DecimalVariance.sample a encoded scale hs
    have limit := DeviationPrecision.high pos (DeviationPrecision.bounded (by simpa [raw] using two) valid) value
    have low : 2 * 10 ^ (digits + scale.val) ≤ 10 ^ 76 - 1 :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) space)).trans (by decide)
    have inside := SampleRatioCompose.below_range
      (limit.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2))) pos
    obtain ⟨r, k, rfl, _, rv, bound⟩ := DeviationPrecision.candidates hs (by omega) limit (correct.2 inside)
    refine ⟨_, _, pos, value, r, ?_, correct, ?_⟩
    · simpa only [report, build, calculate, Std.bind_ok, Std.uncurry_apply_pair] using call
    have fit : Fits 76 (exactValue r) := by rw [rv]; exact DeviationPrecision.safe hs space bound
    have mapped := DecimalRootCaller.stddev_of_sample domain slots span (toStr "stddev") v p.denominator scale _ slotsValid call
    intro content
    have checked := mapped.1 (by rw [BoundaryCommon.valueOf_eq]; rw [exactValue, DivisionProof.decimalValue_eq] at fit; exact fit) content
    simp only [evaluate, build, calculate, Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨fun ⟨reply, next⟩ returned => by
      obtain ⟨_, validNext, post⟩ := checked.1 _ returned
      exact ⟨validNext, fun h => by
        obtain ⟨n, run, fields, classified⟩ := post h
        exact ⟨n, run, classified, by rwa [fields]⟩⟩, checked.2⟩

end

end Feelite.VariancePreparation

#print axioms Feelite.VariancePreparation.collected
#print axioms Feelite.VariancePreparation.basis
#print axioms Feelite.VariancePreparation.width_row
#print axioms Feelite.VariancePreparation.profile
#print axioms Feelite.VariancePreparation.denominator_count
#print axioms Feelite.VariancePreparation.prepared
#print axioms Feelite.VariancePreparation.sample
#print axioms Feelite.VariancePreparation.overflow
#print axioms Feelite.VariancePreparation.calls_iff
