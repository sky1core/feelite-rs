import PowerDigitsProbe
import RoundedPowerExtractedSpec
import RoundedPowerDigitWriter
import RoundedPowerDecimalDigits
import TrailingZeroDigits

namespace Feelite.RoundedPowerFromWords

open Aeneas Aeneas.Std Result
open PowerDigits.feelite_decnum

noncomputable section
open Feelite.RoundedPowerExtracted (Denotes limbs)
open Feelite.RoundedPowerArithmetic (endpointValue)
open Feelite.RoundedPowerBracket (Endpoint)
open Feelite.RoundedPowerDecimalDigits
open Feelite.RoundedPowerDigitWriter (WriterResult writer_nonzero)
open Feelite.TrailingZeroDigits (trimZeros trimZeros_le rightmost rightmostModel)

private abbrev ByteIter := core.slice.iter.Iter U8
private abbrev DRange := core.ops.range.Range Usize
private abbrev DigitBuffer := Array U8 78#usize
private abbrev LocalBound := PowerStage.feelite_decnum.rounded_power.Bound

private abbrev RightmostFn := ByteIter → Result (Option Usize × ByteIter)
private abbrev MapOrFn :=
  core.ops.function.FnOnce Usize Usize Usize → Option Usize → Usize → Usize → Result Usize

private abbrev extractedRightmost : RightmostFn := fun it =>
  PowerDigits.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    fixed_decimal_coefficient.significant_digit_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
    (PowerDigits.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U8)
    (PowerDigits.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)
    it ()

private abbrev extractedMapOr : MapOrFn := fun inst o d captures =>
  PowerDigits.feelite_decnum.core.option.Option.map_or inst o d captures

structure StdContractsFor (rposition : RightmostFn) (mapOr : MapOrFn) : Prop where
  rightmostResult : ∀ s, ∃ next, rposition ⟨s, 0⟩ = .ok (rightmost s, next)
  mapOrResult : ∀ inst o d captures, mapOr inst o d captures =
    (match o with
    | none => .ok d
    | some i => inst.call_once captures i)

abbrev StdContracts := StdContractsFor extractedRightmost extractedMapOr

private def mapOrModel : MapOrFn := fun inst o d captures => match o with
  | none => .ok d
  | some i => inst.call_once captures i

theorem standardPremisesSatisfiable : ∃ r m, StdContractsFor r m :=
  ⟨rightmostModel, mapOrModel, ⟨fun _ => ⟨_, rfl⟩, fun _ _ _ _ => rfl⟩⟩

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem range_holds (std : StdContracts)
    (hw : WriterResult fixed_decimal_coefficient.coefficient_into_decimal)
    (words : Array U64 4#usize) (ascii : DigitBuffer) (hpos : 0 < limbs words.val) :
    ∃ (r : DRange) (updated : DigitBuffer),
      fixed_decimal_coefficient.significant_digit_range words ascii = .ok (r, updated) ∧
      r.start.val + (updated.val.drop r.start.val).length = 78 ∧
      (updated.val.drop r.start.val).map (·.val) =
        (Nat.digits 10 (limbs words.val)).reverse.map (48 + ·) ∧
      r.end.val = 78 - trimZeros (updated.val.drop r.start.val) := by
  obtain ⟨first, updated, hwriter, hfirst, hupdated⟩ := writer_nonzero hw words ascii hpos
  have hfirstLe : first.val ≤ 78 := by omega
  have hindex := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := first } updated.to_slice (by scalar_tac)
  obtain ⟨slice, hs, hbytes, _⟩ := checked hindex
  simp only [Array.val_to_slice] at hbytes
  have hsize : slice.val.length = 78 - first.val := by
    rw [hbytes, List.length_drop, updated.property]
    rfl
  obtain ⟨next, hposition⟩ := std.rightmostResult slice
  unfold fixed_decimal_coefficient.significant_digit_range
  rw [hwriter, Std.bind_ok]
  change ∃ r updated',
    (Std.bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index
      { start := first } updated.to_slice) _) = .ok (r, updated') ∧ _
  rw [hs, Std.bind_ok]
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ r updated', (Std.bind (extractedRightmost ⟨slice, 0⟩) _) = .ok (r, updated') ∧ _
  rw [hposition, Std.bind_ok]
  change ∃ r updated',
    (Std.bind (extractedMapOr
      fixed_decimal_coefficient.significant_digit_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
      (rightmost slice) first first) _) = .ok (r, updated') ∧ _
  rw [std.mapOrResult]
  by_cases h : trimZeros slice.val < slice.val.length
  · unfold rightmost
    rw [dite_eq_left h]
    let idx := Usize.ofNatCore (slice.val.length - trimZeros slice.val - 1) (by
      have := slice.property
      scalar_tac)
    have hidx : idx.val = slice.val.length - trimZeros slice.val - 1 := rfl
    obtain ⟨mid, hmid, hmidVal⟩ := checked
      (Usize.add_spec (x := first) (y := idx) (by scalar_tac))
    obtain ⟨last, hlast, hlastVal⟩ := checked
      (Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac))
    change ∃ r updated', Std.bind
      (Std.bind (first + idx) (fun x => x + 1#usize)) _ = .ok (r, updated') ∧ _
    rw [hmid, Std.bind_ok, hlast, Std.bind_ok]
    refine ⟨_, _, rfl, hfirst, hupdated, ?_⟩
    change mid.val = first.val + idx.val at hmidVal
    change last.val = mid.val + 1 at hlastVal
    change last.val = 78 - trimZeros (updated.val.drop first.val)
    rw [← hbytes, hlastVal, hmidVal, hidx, hsize]
    omega
  · unfold rightmost
    rw [dite_eq_right h, Std.bind_ok]
    refine ⟨_, _, rfl, hfirst, hupdated, ?_⟩
    have ht := trimZeros_le slice.val
    rw [← hbytes]
    dsimp
    omega


/-- The rejected outer body is modeled: `[0; 78]`, `range.len()`,
`ascii.len() - range.end`, `storage[..len].iter_mut().zip(ascii[range].iter().rev())`,
`*digit = byte - b'0'`, and the return of the bound and updated borrow
(`exp: i128::from(exp) + trailing as i128`). The range call and its closures are extracted;
there is no machine-checked correspondence between this outer model and the Rust body. -/
def fromWordsModel (storage : Slice U8) (words : Array U64 4#usize) (exp : I64) :
    Result (LocalBound × (LocalBound → Slice U8)) := do
  let rangeAscii ← fixed_decimal_coefficient.significant_digit_range words (Array.repeat 78#usize 0#u8)
  let r := rangeAscii.1
  let ascii := rangeAscii.2
  let len := r.end.val - r.start.val
  let trailing := 78 - r.end.val
  if h : len ≤ storage.val.length ∧ r.end.val ≤ 78 then
    let bytes := ((ascii.val.drop r.start.val).take len).reverse
    let data ← bytes.mapM (fun byte => byte - 48#u8)
    if hd : data.length = len then
      let out := Slice.from (data ++ storage.val.drop len) (by
        have hs := storage.property
        rw [List.length_append, List.length_drop, hd]
        omega)
      let used := Usize.ofNatCore len (by
        have hs := h.1.trans storage.property
        scalar_tac)
      let value := exp.val + (trailing : Int)
      let wide := I128.ofIntCore value (by
        have he := exp.hBounds
        change -9223372036854775808 ≤ exp.val ∧ exp.val < 9223372036854775808 at he
        change -170141183460469231731687303715884105728 ≤ value ∧
          value < 170141183460469231731687303715884105728
        dsimp [value, trailing]
        omega)
      ok (⟨out, used, wide⟩, fun bound => bound.digits)
    else fail .panic
  else fail .panic


private theorem decode (bytes : List U8) (h : ∀ b ∈ bytes, 48 ≤ b.val) :
    ∃ data, bytes.mapM (m := Result) (fun byte => byte - 48#u8) = .ok data ∧
      data.map (·.val) = bytes.map (fun byte => byte.val - 48) := by
  induction bytes with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons byte bytes ih =>
    have hb := h byte (by simp)
    obtain ⟨head, hhead, hv⟩ := checked
      (U8.sub_spec (x := byte) (y := 48#u8) (by scalar_tac))
    obtain ⟨tail, ht, htail⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨head :: tail, ?_, ?_⟩
    · rw [List.mapM_cons]
      change Std.bind (byte - 48#u8) (fun d =>
        Std.bind (bytes.mapM (m := Result) (fun byte => byte - 48#u8))
          (fun ds => .ok (d :: ds))) = .ok (head :: tail)
      rw [hhead, Std.bind_ok, ht, Std.bind_ok]
    · simp only [List.map_cons]
      rw [htail]
      exact congrArg (fun d => d :: bytes.map (fun b => b.val - 48)) hv.1

theorem fromWords_writes (storage : Slice U8) (words : Array U64 4#usize) (exp : I64)
    (r : DRange) (ascii : DigitBuffer)
    (hr : fixed_decimal_coefficient.significant_digit_range words (Array.repeat 78#usize 0#u8) =
      .ok (r, ascii))
    (hs : r.start.val ≤ r.end.val) (he : r.end.val ≤ 78) (hstorage : 78 ≤ storage.val.length)
    (hbytes : ∀ b ∈ ((ascii.val.drop r.start.val).take (r.end.val - r.start.val)).reverse,
      48 ≤ b.val) :
    ∃ out back,
      fromWordsModel storage words exp = .ok (out, back) ∧
      out.digits.val.length = storage.val.length ∧
      out.len.val = r.end.val - r.start.val ∧
      out.exp.val = exp.val + ((78 - r.end.val : Nat) : Int) ∧
      (BoundIncrementSpec.active out.digits out.len.val).val.map (·.val) =
        (((ascii.val.drop r.start.val).take (r.end.val - r.start.val)).reverse).map
          (fun byte => byte.val - 48) := by
  let len := r.end.val - r.start.val
  let bytes := ((ascii.val.drop r.start.val).take len).reverse
  obtain ⟨data, hdata, hval⟩ := decode bytes hbytes
  have hlen : bytes.length = len := by
    dsimp [bytes]
    rw [List.length_reverse, List.length_take, List.length_drop, ascii.property]
    change min len (78 - r.start.val) = len
    dsimp [len]
    omega
  have hd : data.length = len := by
    have h := congrArg List.length hval
    simpa only [List.length_map, hlen] using h
  have h : len ≤ storage.val.length ∧ r.end.val ≤ 78 := by
    dsimp [len]
    omega
  unfold fromWordsModel
  rw [hr, Std.bind_ok]
  dsimp only
  simp only [len, bytes] at h hd hdata
  rw [dite_eq_left h, hdata, Std.bind_ok, dite_eq_left hd]
  refine ⟨_, _, rfl, ?_, rfl, ?_, ?_⟩
  · rw [Slice.from_val, List.length_append, List.length_drop, hd]
    omega
  · simp only [I128.ofInt_val_eq]
  · unfold BoundIncrementSpec.active
    rw [Slice.from_val, Slice.from_val]
    simp only [Usize.ofNatCore_val_eq]
    simpa only [hd] using congrArg (List.map (fun d : U8 => d.val))
      (List.take_left (l₁ := data) (l₂ := storage.val.drop len)) |>.trans hval


theorem from_words_model
    (std : StdContracts)
    (writer : WriterResult fixed_decimal_coefficient.coefficient_into_decimal) :
    ∀ (storage : Slice U8) (words : Array U64 4#usize) (exp : I64),
    0 < limbs words.val → 78 ≤ storage.val.length →
    ∃ out back e, fromWordsModel storage words exp = .ok (out, back) ∧
      Denotes out e ∧ out.digits.val.length = storage.val.length ∧ out.len.val ≤ 78 ∧
      e.value = endpointValue (limbs words.val) exp.val ∧ e.coefficient ≤ limbs words.val ∧
      exp.val ≤ e.exponent ∧ e.exponent ≤ exp.val + 78 ∧ ¬ 10 ∣ e.coefficient := by
  intro storage words exp hpos hstorage
  let n := limbs words.val
  obtain ⟨r, updated, hr, hstart, hvals, hend⟩ :=
    range_holds std writer words (Array.repeat 78#usize 0#u8) hpos
  let bytes := updated.val.drop r.start.val
  let zeros := trimZeros bytes
  let kept := (bytes.take (bytes.length - zeros)).reverse.map (fun b => b.val - 48)
  change r.start.val + bytes.length = 78 at hstart
  change r.end.val = 78 - zeros at hend
  have hz := trimZeros_le bytes
  have hstartEnd : r.start.val ≤ r.end.val := by omega
  have hend78 : r.end.val ≤ 78 := by omega
  have hwindow : r.end.val - r.start.val = bytes.length - zeros := by omega
  have htrailing : 78 - r.end.val = zeros := by omega
  have hbytes : ∀ b ∈ (((updated.val.drop r.start.val).take
      (r.end.val - r.start.val)).reverse), 48 ≤ b.val := by
    intro b hb
    have hmem : b ∈ bytes := List.mem_of_mem_take (List.mem_reverse.mp hb)
    have hm := List.mem_map_of_mem (f := fun b : U8 => b.val) hmem
    change bytes.map (·.val) = (Nat.digits 10 n).reverse.map (48 + ·) at hvals
    rw [hvals] at hm
    obtain ⟨d, _, hd⟩ := List.mem_map.mp hm
    omega
  obtain ⟨out, back, hrun, houtlen, hused, hexp, hdata⟩ :=
    fromWords_writes storage words exp r updated hr hstartEnd hend78 hstorage hbytes
  rw [hwindow] at hdata
  change (BoundIncrementSpec.active out.digits out.len.val).val.map (·.val) = kept at hdata
  rw [htrailing] at hexp
  obtain ⟨head, tail, hh, hk, hdigits⟩ := ascii_kept_digits hpos hvals
  change kept = head :: tail at hk
  change Nat.digits 10 n = List.replicate zeros 0 ++ kept at hdigits
  rw [hk] at hdigits
  have proof := value_keep hdigits hh exp.val
  let e : Endpoint := ⟨Nat.ofDigits 10 (head :: tail), exp.val + (zeros : Int)⟩
  have den : Denotes out e := by
    refine ⟨?_, ?_, ?_, hexp⟩
    · have length := congrArg List.length hdata
      rw [List.length_map, hk, List.length_cons] at length
      unfold BoundIncrementSpec.active at length
      rw [Slice.from_val, List.length_take] at length
      omega
    · exact positive_of_kept _ hpos (hdigits.trans (congrArg (List.replicate zeros 0 ++ ·)
        (hdata.trans hk).symm))
    · rw [value_eq_ofDigits, hdata, hk]
  exact ⟨out, back, e, hrun, den, houtlen, by omega, proof.2.1, proof.1,
    by dsimp [e]; omega, by dsimp [e]; omega, proof.2.2⟩

#print axioms standardPremisesSatisfiable
#print axioms from_words_model

end

end Feelite.RoundedPowerFromWords
