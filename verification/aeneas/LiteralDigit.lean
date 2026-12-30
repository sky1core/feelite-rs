import LiteralScan

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std Result ControlFlow
open NumberInputs (checked)
open LiteralExtract.number.literal (digits_loop)

noncomputable section

variable {s : Scan} {it rest : Iter} {b : U8} {i f m : ℕ}

def Scan.keep (s : Scan) (b : U8) : Result (Buffer × Bool) :=
  if s.count < Slice.len s.buf.to_slice then do
    let digit ← b - 48#u8
    let out ← Array.update s.buf s.count digit
    .ok (out, s.excess)
  else .ok (s.buf, s.excess || (b != 48#u8))

theorem keep (h : Scanned s i f m) (low : 48 ≤ b.val) (high : b.val ≤ 57)
    (used : s.count.val ≠ 0 ∨ b.val ≠ 48) :
    ∃ a excess, s.keep b = .ok (a, excess) ∧
      Captured a (s.count.val + 1) excess (b.val - 48 + 10 * m) := by
  have room : s.count < Slice.len s.buf.to_slice ↔ s.count.val < 38 := by
    change s.count.val < (Slice.len s.buf.to_slice).val ↔ _
    rw [Slice.len_val, Array.length_to_slice]
    rfl
  unfold Scan.keep
  split
  next space =>
    obtain ⟨d, run, value, _⟩ := checked (UScalar.sub_spec (x := b) (y := 48#u8) low)
    change d.val = b.val - 48 at value
    obtain ⟨a, save, after⟩ := h.digits.write s.count rfl (room.mp space)
      d (by omega) (by omega)
    rw [value] at after
    exact ⟨a, s.excess, by simp only [run, save, Std.bind_ok], after⟩
  next full =>
    refine ⟨s.buf, s.excess || (b != 48#u8), rfl, ?_⟩
    have same : (b != 48#u8) = decide (b.val - 48 ≠ 0) := by
      by_cases zero : b = 48#u8
      · subst b; decide
      · have other : b.val ≠ 48 := by
          intro eq
          exact zero (by scalar_tac)
        simp [zero, show b.val - 48 ≠ 0 by omega]
    rw [same]
    exact h.digits.beyond (Nat.le_of_not_lt (mt room.mpr full)) (by omega)

def Scan.tick (s : Scan) (dot : Bool) : Result (Usize × Usize) :=
  if dot then do
    let frac ← s.frac + 1#usize
    .ok (s.whole, frac)
  else do
    let whole ← s.whole + 1#usize
    .ok (whole, s.frac)

theorem increment {n : Usize} (room : n.val < 41) :
    ∃ x : Usize, (n + 1#usize : Result Usize) = .ok x ∧ x.val = n.val + 1 :=
  checked (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))

theorem tick (h : Scanned s i f m) (dot : Bool) (room : i + f < 41) :
    ∃ left right, s.tick dot = .ok (left, right) ∧
      left.val = (if dot then i else i + 1) ∧ right.val = (if dot then f + 1 else f) := by
  have il := h.left
  have fr := h.right
  cases dot
  · obtain ⟨n, inc, value⟩ := increment (n := s.whole) (by omega)
    exact ⟨n, s.frac, by simp [Scan.tick, inc], by simp [value, il], fr⟩
  · obtain ⟨n, inc, value⟩ := increment (n := s.frac) (by omega)
    exact ⟨s.whole, n, by simp [Scan.tick, inc], il, by simp [value, fr]⟩

theorem digit (lib : Library) (first dot : Bool) (h : Scanned s i f m)
    (lo : 48 ≤ b.val) (hi : b.val ≤ 57) (room : i + f < 41)
    (read : step it = .ok (some b, rest)) :
    ∃ t : Scan, Scanned t (if dot then i else i + 1) (if dot then f + 1 else f)
      (b.val - 48 + 10 * m) ∧ s.read it first dot = t.read rest false dot := by
  have present := lib.present b
  unfold step at read
  unfold compare at present
  obtain ⟨left, right, bump, lv, rv⟩ := tick h dot room
  unfold Scan.tick at bump
  have count := h.bound
  have length : (if dot then i else i + 1) + (if dot then f + 1 else f) = i + f + 1 := by
    cases dot <;> simp [Nat.add_right_comm, Nat.add_assoc]
  by_cases used : s.count.val ≠ 0 ∨ b.val ≠ 48
  · obtain ⟨a, excess, save, facts⟩ := keep h lo hi used
    obtain ⟨n, inc, nv⟩ := increment (n := s.count) (by omega)
    refine ⟨⟨a, left, right, n, excess⟩, ⟨lv, rv, ?_, ?_⟩, advance ?_⟩
    · change n.val ≤ _; omega
    · change Captured a n.val excess _
      rw [nv]; exact facts
    · unfold Scan.body
      simp only [digits_loop.body, read, present, Std.bind_ok, Std.uncurry_apply_pair,
        Bool.false_eq_true, ite_false]
      split
      · change 48 ≤ 45 at lo; omega
      · change 48 ≤ 46 at lo; omega
      · change 48 ≤ 44 at lo; omega
      · rw [ite_eq_left (show 48#u8 ≤ b from lo), ite_eq_left (show b ≤ 57#u8 from hi), bump]
        unfold Scan.keep at save
        simp only [Std.bind_ok, Std.uncurry_apply_pair, Std.lift, save, inc]
        by_cases initial : s.count = 0#usize
        · have nonzero : b ≠ 48#u8 := by
            intro blank
            exact used.elim (fun u => u (initial ▸ rfl)) (fun v => v (blank ▸ rfl))
          rw [ite_eq_right (mt bne_iff_ne.mp (not_not.mpr initial)),
            ite_eq_left (bne_iff_ne.mpr nonzero)]
          rfl
        · rw [ite_eq_left (bne_iff_ne.mpr initial)]
          rfl
  · push Not at used
    obtain ⟨nil, zero⟩ := used
    have upper := h.digits.upper
    have unchanged : b.val - 48 + 10 * m = m := by rw [nil, pow_zero] at upper; omega
    refine ⟨⟨s.buf, left, right, s.count, s.excess⟩, ⟨lv, rv, ?_, ?_⟩, advance ?_⟩
    · change s.count.val ≤ _; omega
    · rw [unchanged]; exact h.digits
    · have actual : b = 48#u8 := by scalar_tac
      have empty : s.count = 0#usize := by scalar_tac
      subst b
      unfold Scan.body
      simp only [digits_loop.body, read, present, Std.bind_ok, Std.uncurry_apply_pair,
        Bool.false_eq_true, ite_false]
      split
      · contradiction
      · contradiction
      · contradiction
      · rw [ite_eq_left (by decide : 48#u8 ≤ 48#u8), ite_eq_left (by decide : 48#u8 ≤ 57#u8), bump]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, empty, bne_self_eq_false,
          Bool.false_eq_true, ite_false, Scan.nextArgs]

end
end Feelite.ArithmeticLiteral
