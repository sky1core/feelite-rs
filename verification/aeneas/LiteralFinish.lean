import LiteralScan

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std Result ControlFlow
open DecimalStorage
open NumberInputs (checked)
open NumberConstructionSpec (literalValue prefixDigits DecimalPrefix)
open PublicClassificationSpecIndependent (valueOf)
open LiteralExtract.number.literal (digits_loop DECIMAL_DIGITS LiteralFailure)
open feelite.number.literal (DecimalDigits)

noncomputable section

variable {s : Scan} {it rest : Iter} {i f m : ℕ}

def decimal (m f : ℕ) : ℚ := valueOf m (-(f : ℤ))

private theorem asInt {n : Usize} (small : n.val ≤ 41) :
    (UScalar.hcast .I32 n).val = (n.val : Int) := by
  rw [UScalar.hcast_val_eq]
  change Int.bmod (n.val : Int) (2 ^ 32) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem kept (n : Usize) : (core.cmp.impls.OrdUsize.min n DECIMAL_DIGITS).val =
    min n.val 38 := by
  unfold core.cmp.impls.OrdUsize.min DECIMAL_DIGITS
  split
  next h => change 38 < n.val at h; exact (min_eq_right h.le).symm
  next h => change ¬ 38 < n.val at h; exact (min_eq_left (by omega)).symm

abbrev Scan.kept (s : Scan) := core.cmp.impls.OrdUsize.min s.count DECIMAL_DIGITS

def Scan.pack (s : Scan) : Result DecimalDigits := do
  let skip ← s.count - s.kept
  let exponent ← UScalar.hcast .I32 skip - UScalar.hcast .I32 s.frac
  .ok ⟨s.buf, s.kept, exponent, false⟩

theorem pack (scan : Scanned s i f m) (short : i + f ≤ 41)
    (whole : i ≤ 38) (frac : f ≤ 38) (clear : s.excess = false) :
    ∃ d, s.pack = .ok d ∧ Within d ∧ literalValue d = decimal m f := by
  have bound := scan.bound
  have right := scan.right
  have width : s.kept.val = min s.count.val 38 := kept s.count
  obtain ⟨skip, drop, shift, _⟩ := checked
    (UScalar.sub_spec (x := s.count) (y := s.kept) (by omega))
  have amount : skip.val = s.count.val - 38 := by omega
  have cast1 := asInt (n := skip) (by omega)
  have cast2 := asInt (n := s.frac) (by omega)
  obtain ⟨ex, exp, ev⟩ := checked
    (IScalar.sub_spec (x := UScalar.hcast .I32 skip) (y := UScalar.hcast .I32 s.frac)
      (by rw [IScalar.min_I32_eq]; omega) (by rw [IScalar.max_I32_eq]; omega))
  have exponent : ex.val = ((s.count.val - 38 : ℕ) : ℤ) - (f : ℤ) := by omega
  let d : DecimalDigits := ⟨s.buf, s.kept, ex, false⟩
  have saved : prefixDigits d = savedDigits s.buf s.count.val := by
    change (s.buf.val.take s.kept.val).map UScalar.val = _
    rw [width]
    rfl
  refine ⟨d, ?_, ⟨⟨?_, ?_⟩, .inr ?_⟩, ?_⟩
  · simp only [Scan.pack, drop, exp, Std.bind_ok, d]
  · change s.kept.val ≤ 38; omega
  · rw [saved]; exact scan.digits.valid
  · change -38 ≤ ex.val ∧ (s.kept.val : Int) + ex.val ≤ 38
    omega
  · unfold literalValue decimal
    rw [saved, scan.digits.stored clear]
    change (if false then (-1 : ℚ) else 1) *
      valueOf (coefficient (savedDigits s.buf s.count.val)) ex.val = _
    rw [exponent]
    simp only [Bool.false_eq_true, ite_false, one_mul, valueOf,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_sub₀ (by norm_num : (10 : ℚ) ≠ 0),
      zpow_natCast, zpow_neg, div_eq_mul_inv, mul_assoc]

def Scan.result (s : Scan) : Result Output :=
  if s.whole > DECIMAL_DIGITS then .ok (.Err .TooManyWrittenDigits)
  else if s.frac > DECIMAL_DIGITS then .ok (.Err .TooManyWrittenDigits)
  else if s.excess then .ok (.Err .OutsideNumericDomain)
  else do
    let d ← s.pack
    .ok (.Ok d)

theorem last (first dot : Bool) (scan : Scanned s i f m)
    (syntaxOk : if dot then 0 < f else 0 < i)
    (read : step it = .ok (none, rest)) :
    s.read it first dot = s.result := by
  have il := scan.left
  have fr := scan.right
  have endOfInput : s.body it first dot = (do
      let answer ← s.result
      .ok (.done answer)) := by
    unfold step at read
    unfold Scan.body
    simp only [digits_loop.body, read, Std.bind_ok, Std.uncurry_apply_pair]
    cases dot
    case' false =>
      have nonzero : s.whole ≠ 0#usize := by
        intro eq
        have : s.whole.val = 0 := eq ▸ rfl
        simp at syntaxOk
        omega
      simp only [nonzero, Bool.false_eq_true, ite_false]
    case' true =>
      have nonzero : s.frac ≠ 0#usize := by
        intro eq
        have : s.frac.val = 0 := eq ▸ rfl
        simp at syntaxOk
        omega
      simp only [nonzero, ite_false, ite_self]
    all_goals
      unfold Scan.result
      split
      · simp only [Std.bind_ok]
      split
      · simp only [Std.bind_ok]
      split
      · simp only [Std.bind_ok]
      simp only [Scan.pack, Scan.kept, Std.lift, Std.bind_assoc, Std.bind_ok]
  unfold Scan.body at endOfInput
  unfold Scan.read digits_loop
  rw [loop.eq_1]
  simp only [endOfInput, Std.bind_assoc, Std.bind_ok]
  cases s.result <;> simp

end
end Feelite.ArithmeticLiteral
