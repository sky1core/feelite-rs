import RoundedPowerStageBoundDigitWriter
import PowerStageProbe
import PublicClassificationPremises
import TrailingZeroDigits
import Batteries.Tactic.OpenPrivate

namespace Feelite.RoundedPowerStageBoundDigits

open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open Feelite.PublicClassificationSpec (coefficientValue)
open Feelite.RoundedPowerStageBoundDigitWriter (WriterResult writer_nonzero)
open Feelite.TrailingZeroDigits (trimZeros trimZeros_le rightmost rightmostModel)

noncomputable section

def CanonicalAscii (bytes : List U8) (n : Nat) : Prop :=
  bytes.map (·.val) = (Nat.digits 10 n).reverse.map (fun d => 48 + d)

theorem decode_ascii_reverse {bytes : List U8} {n : Nat} (ascii : CanonicalAscii bytes n) :
    bytes.reverse.map (fun b => b.val - 48) = Nat.digits 10 n := by
  unfold CanonicalAscii at ascii
  calc
    _ = (bytes.reverse.map (·.val)).map (· - 48) := by simp [List.map_map, Function.comp_def]
    _ = _ := by
      rw [List.map_reverse, ascii, ← List.map_reverse, List.reverse_reverse, List.map_map]
      simp [Function.comp_def]

theorem ascii_digit_bounds {bytes : List U8} {n : Nat} {b : U8}
    (ascii : CanonicalAscii bytes n) (h : b ∈ bytes) :
    48 ≤ b.val ∧ b.val < 58 := by
  unfold CanonicalAscii at ascii
  have member := List.mem_map_of_mem (f := fun b : U8 => b.val) h
  rw [ascii] at member
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp member
  have decimal : d < 10 := Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd)
  omega

theorem ascii_trim_count (bytes : List U8) (all : ∀ b ∈ bytes, 48 ≤ b.val) :
    (bytes.takeWhile (· == 48#u8)).length =
      ((bytes.map (fun b => b.val - 48)).takeWhile (· == 0)).length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have bound := all b (by simp)
    have rest := ih (fun v hv => all v (by simp [hv]))
    by_cases z : b = 48#u8
    · subst b
      simpa using rest
    · have nz : b.val - 48 ≠ 0 := by
        intro zero
        apply z
        exact UScalar.eq_of_val_eq (by change b.val = 48; omega)
      simp [z, nz]

private abbrev ByteIter := core.slice.iter.Iter U8
private abbrev DRange := core.ops.range.Range Usize
private abbrev DigitBuffer := Array U8 78#usize

abbrev RightmostFn := ByteIter → Result (Option Usize × ByteIter)

abbrev extractedRightmost : RightmostFn := fun it =>
  feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    fixed_decimal_coefficient.significant_digit_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U8)
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)
    it ()

def RPositionFor (rposition : RightmostFn) : Prop :=
  ∀ s, ∃ next, rposition ⟨s, 0⟩ = .ok (rightmost s, next)

abbrev AnyFn := Feelite.PublicClassificationPremises.AnyFn
abbrev AnyFor := Feelite.PublicClassificationPremises.AnyPremise
abbrev extractedAny : AnyFn :=
  feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any

theorem sliceModelsSatisfy : ∃ r a, RPositionFor r ∧ AnyFor a :=
  ⟨rightmostModel, Feelite.PublicClassificationPremises.anyModel, ⟨fun _ => ⟨_, rfl⟩, fun _ _ _ _ _ rest₀ model => ⟨rest₀, model⟩⟩⟩

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem range_holds (std : RPositionFor extractedRightmost)
    (hw : WriterResult fixed_decimal_coefficient.coefficient_into_decimal)
    (words : Array U64 4#usize) (ascii : DigitBuffer) (hpos : 0 < coefficientValue words) :
    ∃ (r : DRange) (updated : DigitBuffer),
      fixed_decimal_coefficient.significant_digit_range words ascii = .ok (r, updated) ∧
      r.start.val + (updated.val.drop r.start.val).length = 78 ∧
      (updated.val.drop r.start.val).map (·.val) =
        (Nat.digits 10 (coefficientValue words)).reverse.map (48 + ·) ∧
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
  obtain ⟨next, hposition⟩ := std slice
  unfold fixed_decimal_coefficient.significant_digit_range
  rw [hwriter, Std.bind_ok]
  change ∃ r updated',
    (Std.bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index
      { start := first } updated.to_slice) _) = .ok (r, updated') ∧ _
  rw [hs, Std.bind_ok]
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ r updated', (Std.bind (extractedRightmost ⟨slice, 0⟩) _) = .ok (r, updated') ∧ _
  rw [hposition, Std.bind_ok]
  unfold feelite.core.option.Option.map_or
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
    rw [dite_eq_right h]
    change ∃ r updated', Std.bind (.ok first)
      (fun endVal => .ok (({start := first, «end» := endVal} : DRange), updated)) = .ok (r, updated') ∧ _
    rw [Std.bind_ok]
    refine ⟨_, _, rfl, hfirst, hupdated, ?_⟩
    have ht := trimZeros_le slice.val
    rw [← hbytes]
    dsimp
    omega


private theorem digits_trimmed {c t : Nat} (hs : 0 < c) (hn : ¬ 10 ∣ c) :
    let ds := Nat.digits 10 (c * 10 ^ t)
    ds.length - (ds.takeWhile (· == 0)).length = Feelite.RoundedPowerDriver.width c := by
  dsimp only
  have digits : Nat.digits 10 (c * 10 ^ t) = List.replicate t 0 ++ Nat.digits 10 c := by
    rw [Nat.mul_comm]
    exact Nat.digits_base_pow_mul (by decide) hs
  obtain ⟨a, tail, hd⟩ : ∃ a tail, Nat.digits 10 c = a :: tail := by
    cases e : Nat.digits 10 c with
    | nil => exact False.elim ((Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hs)) e)
    | cons a tail => exact ⟨a, tail, rfl⟩
  have ha : a ≠ 0 := by
    intro eq
    apply hn
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.ofDigits_digits 10 c, hd, Nat.ofDigits_mod_eq_head!]
    simp [eq]
  have take : ((List.replicate t 0 ++ a :: tail).takeWhile (· == 0)).length = t := by
    have all (x : Nat) (h : x ∈ List.replicate t 0) : (x == 0) = true := by
      have eq := List.eq_of_mem_replicate h
      simp [eq]
    rw [List.takeWhile_append_of_pos all]
    simp [ha]
  rw [digits, hd, take, List.length_append, List.length_replicate, Nat.add_sub_cancel_left,
    ← hd, Nat.length_digits 10 c (by decide) (Nat.ne_of_gt hs)]
  rfl

theorem range_width (rpos : RPositionFor extractedRightmost)
    (writer : WriterResult fixed_decimal_coefficient.coefficient_into_decimal)
    (words : feelite.feelite_decnum.Uint256) (ascii : DigitBuffer) (c t : ℕ)
    (hc : coefficientValue words = c * 10 ^ t) (hnt : ¬ 10 ∣ c) (hp : 0 < c) :
    ∃ r updated, fixed_decimal_coefficient.significant_digit_range words ascii = .ok (r, updated) ∧
      r.start.val ≤ r.end.val ∧ r.end.val ≤ 78 ∧
      r.end.val - r.start.val = Feelite.RoundedPowerDriver.width c := by
  have positive : 0 < coefficientValue words := by rw [hc]; positivity
  obtain ⟨r, updated, h, hstart, hcanonical, hend⟩ := range_holds rpos writer words ascii positive
  let bytes := updated.val.drop r.start.val
  have canonical : CanonicalAscii bytes (c * 10 ^ t) := by simpa only [CanonicalAscii, bytes, hc] using hcanonical
  have ht := trimZeros_le bytes
  change r.start.val + bytes.length = 78 at hstart
  change r.end.val = 78 - trimZeros bytes at hend
  have hlen : bytes.length = (Nat.digits 10 (c * 10 ^ t)).length := by
    simpa only [List.length_map, List.length_reverse] using congrArg List.length canonical
  have hz : trimZeros bytes = ((Nat.digits 10 (c * 10 ^ t)).takeWhile (· == 0)).length := by
    unfold trimZeros
    rw [ascii_trim_count _ (fun b h => (ascii_digit_bounds canonical (List.mem_reverse.mp h)).1),
      decode_ascii_reverse canonical]
  refine ⟨r, updated, h, by omega, by omega, ?_⟩
  rw [show r.end.val - r.start.val = bytes.length - trimZeros bytes by omega, hlen, hz]
  exact digits_trimmed hp hnt

open Feelite.PublicClassificationPremises (anyModel)

open private searchFromFront in Feelite.PublicClassificationPremises.anyModel

private theorem anyModel_ne (zero : U8) (predicate : core.ops.function.FnMut Unit U8 Bool)
    (hcall : ∀ byte, predicate.call_mut () byte = .ok (byte != zero, ()))
    (it : ByteIter) :
    ∃ rest, anyModel predicate it () =
      .ok (((it.slice.val.drop it.i).any (· != zero)), rest) := by
  unfold anyModel
  generalize hn : it.slice.val.length - it.i = n
  induction n generalizing it with
  | zero =>
    have hempty : it.slice.val.drop it.i = [] := List.drop_eq_nil_iff.mpr (by omega)
    exact ⟨it, by rw [hempty]; rfl⟩
  | succ n ih =>
    have hi : it.i < it.slice.val.length := by omega
    let rest : ByteIter := { it with i := it.i + 1 }
    have next : core.slice.iter.IteratorSliceIter.next it =
        .ok (some it.slice.val[it.i], rest) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (by simpa only [Slice.len_val] using hi)]
      rfl
    have hn' : rest.slice.val.length - rest.i = n := by
      change it.slice.val.length - (it.i + 1) = n
      omega
    rw [searchFromFront,
      List.drop_eq_getElem_cons hi]
    simp only [next, bind_ok, List.any_cons]
    change ∃ final,
      (do
        let (found, p') ← predicate.call_mut () it.slice.val[it.i]
        if found then Result.ok (true, rest) else searchFromFront predicate n rest p') =
        .ok (((it.slice.val[it.i] != zero) ||
          (it.slice.val.drop (it.i + 1)).any (· != zero)), final)
    rw [hcall, bind_tc_ok]
    change ∃ final,
      (if (it.slice.val[it.i] != zero) = true then Result.ok (true, rest)
        else searchFromFront predicate n rest ()) =
        .ok (((it.slice.val[it.i] != zero) ||
          (it.slice.val.drop (it.i + 1)).any (· != zero)), final)
    cases hb : (it.slice.val[it.i] != zero) with
    | false =>
      simpa only [hb, Bool.false_or, Bool.false_eq_true, ite_false, rest] using ih rest hn'
    | true =>
      exact ⟨rest, by simp only [Bool.true_or, ite_true]⟩

theorem any_ne_byte (zero : U8) {f : AnyFn} (hany : AnyFor f)
    (predicate : core.ops.function.FnMut Unit U8 Bool)
    (hcall : ∀ byte, predicate.call_mut () byte = .ok (byte != zero, ()))
    (s : Slice U8) :
    ∃ rest, f predicate ⟨s, 0⟩ () = .ok (s.val.any (· != zero), rest) := by
  obtain ⟨rest₀, model⟩ := anyModel_ne zero predicate hcall ⟨s, 0⟩
  rw [List.drop_zero] at model
  exact hany predicate ⟨s, 0⟩ () (Nat.zero_le _) _ rest₀ model


theorem canonical_ascii_any_nonzero {n : Nat} {s : Slice U8} (positive : 0 < n)
    (canonical : CanonicalAscii s.val n) (hany : AnyFor extractedAny) :
    ∃ next, extractedAny
      fixed_decimal_coefficient.significant_digit_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
      ⟨s, 0⟩ () = .ok (true, next) := by
  let predicate :=
    fixed_decimal_coefficient.significant_digit_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
  have nonempty : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt positive)
  let d := (Nat.digits 10 n).getLast nonempty
  have hd : d ≠ 0 := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt positive)
  have hmem : d ∈ (Nat.digits 10 n).reverse :=
    List.mem_reverse.mpr (List.getLast_mem nonempty)
  have hb : 48 + d ∈ s.val.map (·.val) := by
    rw [canonical]
    exact List.mem_map_of_mem (f := (48 + ·)) hmem
  obtain ⟨byte, hbyte, hv⟩ := List.mem_map.mp hb
  have hn : byte ≠ 48#u8 := by
    intro e
    rw [e] at hv
    change 48 = 48 + d at hv
    exact hd (by omega)
  have yes : s.val.any (· != 48#u8) = true :=
    List.any_eq_true.mpr ⟨byte, hbyte, bne_iff_ne.mpr hn⟩
  have hcall (x : U8) : predicate.call_mut () x = .ok (x != 48#u8, ()) := rfl
  obtain ⟨next, hr⟩ := any_ne_byte 48#u8 hany predicate hcall s
  rw [yes] at hr
  exact ⟨next, hr⟩

#print axioms range_width
#print axioms sliceModelsSatisfy
#print axioms canonical_ascii_any_nonzero

end

end Feelite.RoundedPowerStageBoundDigits
