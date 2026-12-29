import PowerQuantization

namespace Feelite.PowerAssign

open Aeneas Aeneas.Std Result
open DivisionProof (checked)
open feelite_decnum.rounded_power (Bound BoundSide multiply_prefix)
open RoundedPowerMultiplySpec (retain prefixOf multiplyAssign)

theorem loop_eq (ring : Slice U8) (dropped precision : Usize)
    (r : core.ops.range.Range Usize) (s : Slice U8) :
    Bound.multiply_write_loop r s ring precision dropped =
      retain ring dropped precision (r.end.val - r.start.val) r.start s := by
  generalize count : r.end.val - r.start.val = n
  induction n generalizing r s with
  | zero =>
    have h : r.end.val ≤ r.start.val := by omega
    obtain ⟨⟨o, r'⟩, run, item, unchanged⟩ := checked
      (core.iter.range.IteratorRange.next_Usize_none_spec r h)
    rw [Bound.multiply_write_loop, loop.eq_1, retain]
    simp only [Bound.multiply_write_loop.body, Std.uncurry_apply_pair, run, item, Std.bind_ok]
  | succ n ih =>
    have h : r.start.val < r.end.val := by omega
    obtain ⟨⟨o, t⟩, run, item, start, finish⟩ := checked
      (core.iter.range.IteratorRange.next_Usize_some_spec r h)
    have smaller : t.end.val - t.start.val = n := by rw [start, finish]; omega
    have one : (1#usize).val = 1 := rfl
    obtain ⟨i, step, value⟩ := checked (Usize.add_spec (x := r.start) (y := 1#usize) (by
      rw [one]
      exact Nat.le_trans h (by scalar_tac)))
    have idx : i = t.start := UScalar.eq_of_val_eq (by rw [value, one, start])
    rw [Bound.multiply_write_loop, loop.eq_1, retain]
    simp only [Bound.multiply_write_loop.body, Std.uncurry_apply_pair, run, item, Std.bind_ok,
      Std.bind_assoc, step, idx]
    have rest (v : Slice U8) := ih t v smaller
    simp only [← rest]
    rfl

theorem read (self : Bound) (rhs : Option Bound) (ring : Slice U8) :
    Bound.multiply_read self rhs ring = (do
      let other := rhs.getD self
      let exp ← self.exp + other.exp
      let left ← prefixOf self
      let right ← prefixOf other
      let ((position, lost), ring1) ← multiply_prefix left right ring
      ok ((exp, position, lost), ring1)) := by
  simp only [Bound.multiply_read, Std.lift, Std.bind_ok]
  cases rhs <;> rfl

theorem write (self : Bound) (up : Bool) (ring : Slice U8)
    (exp : I128) (position : Usize) (lost : Bool) :
    Std.bind (Bound.multiply_write self (if up then .Upper else .Lower) ring exp position lost)
        (fun p => ok (p.1, p.2.2)) = (do
      let precision := Slice.len ring
      let dropped := core.num.Usize.saturating_sub position precision
      let exp1 ← exp + UScalar.hcast .I128 dropped
      let len ← position - dropped
      let digits ← retain ring dropped precision len.val 0#usize self.digits
      let cut : Bound := { digits := digits, len := len, exp := exp1 }
      if up && lost then do
        let (carried, _) ← Bound.increment cut
        ok (carried, ring)
      else ok (cut, ring)) := by
  have start : (0#usize).val = 0 := rfl
  cases up <;> cases lost <;>
    simp only [Bound.multiply_write, Std.lift, Std.bind_ok,
      loop_eq, start, Nat.sub_zero, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
  iterate 3
    congr 1
    funext _
  congr 1
  funext ⟨_, _⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

open RoundedPowerExtracted (standalone staged)
open PowerStage.feelite_decnum.rounded_power renaming Bound → StageBound

theorem project (self : StageBound) (rhs : Option StageBound) (up : Bool) (ring : Slice U8) :
    Std.bind (PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign self rhs up ring)
        (fun p => ok (standalone p.1, p.2.2.2)) =
      multiplyAssign (standalone self) (rhs.map standalone) up ring := by
  change Std.bind
    (Std.bind (feelite_decnum.rounded_power.Bound.multiply_read
      (standalone self) (rhs.map standalone) ring) fun p =>
        Std.bind (feelite_decnum.rounded_power.Bound.multiply_write
          (standalone self) (if up then .Upper else .Lower) p.2 p.1.1 p.1.2.1 p.1.2.2) fun q =>
            ok (staged q.1, fun x => staged (q.2.1 (standalone x)), rhs, q.2.2))
    (fun p => ok (standalone p.1, p.2.2.2)) = _
  have same (b : Bound) : standalone (staged b) = b := rfl
  simp only [Std.bind_assoc, Std.bind_ok, same, write, read, multiplyAssign]
  iterate 3
    congr 1
    funext _
  congr 1
  funext ⟨⟨_, _⟩, _⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

theorem run (self : StageBound) (rhs : Option StageBound) (up : Bool)
    (ring : Slice U8) (out : Bound) (ring1 : Slice U8)
    (h : multiplyAssign (standalone self) (rhs.map standalone) up ring = .ok (out, ring1)) :
    ∃ back rhs1, PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign self rhs up ring =
      .ok (staged out, back, rhs1, ring1) := by
  rw [← project] at h
  cases step : PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign self rhs up ring with
  | ret p =>
    rcases p with ⟨res, back, rhs1, next⟩
    simp only [step, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨back, rhs1, rfl⟩
  | vis _ _ => simp [step] at h
  | div => simp [step] at h

open PowerStage.feelite_decnum (Uint256)
open PowerStage.feelite_decnum.rounded_power (RoundedEndpoint)
open RoundedPowerExtracted (Denotes limbs reciprocalModel)
open RoundedPowerBracket (Endpoint)
open RoundedPowerStageBoundDigits (AnyFor extractedAny)

theorem control (test : AnyFor extractedAny)
    (reciprocal : ∀ (b : StageBound) (e : Endpoint) (s : ℕ) (scale : I32) (limit : Uint256)
        (remainder : Slice U8) (r : RoundedEndpoint) (remainder1 : Slice U8),
      Denotes b e → s ≤ 38 → scale.val = (s : ℤ) → limbs limit.val = 10 ^ (38 + s) →
      b.len.val + 1 ≤ remainder.val.length → |e.exponent| ≤ 2 ^ 100 →
      reciprocalModel b scale limit remainder = .ok (r, remainder1) →
      ∃ remainder2, PowerStage.feelite_decnum.rounded_power.reciprocal_endpoint
          b scale limit remainder = .ok (r, remainder2) ∧
        remainder2.val.length = remainder1.val.length) :
    RoundedPowerComposition.Control :=
  PowerQuantization.control test (fun self rhs up ring _ _ out ring1 _ =>
    run self rhs up ring out ring1) reciprocal

private theorem split_ok {α β : Type} {r : Result α} {f : α → Result β} {y : β}
    (h : Std.bind r f = .ok y) : ∃ x, r = .ok x ∧ f x = .ok y := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem increment_restore (self out : Bound) (back : Bound → Bound)
    (h : Bound.increment self = .ok (out, back)) :
    back = fun x => {self with digits := x.digits} := by
  unfold Bound.increment at h
  obtain ⟨⟨s, f⟩, _, h⟩ := split_ok h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨it, g⟩, _, h⟩ := split_ok h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨s', i⟩, _, h⟩ := split_ok h
  simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

private theorem write_restore (self : Bound) (side : BoundSide) (ring : Slice U8)
    (exp : I128) (position : Usize) (lost : Bool)
    (out : Bound) (back : Bound → Bound) (ring1 : Slice U8)
    (h : Bound.multiply_write self side ring exp position lost = .ok (out, back, ring1)) :
    back = fun x => {self with digits := x.digits} := by
  simp only [Bound.multiply_write, Std.lift, Std.bind_ok] at h
  obtain ⟨exp', _, h⟩ := split_ok h
  obtain ⟨len, _, h⟩ := split_ok h
  obtain ⟨s, _, h⟩ := split_ok h
  cases side <;> cases lost <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Result.ok.injEq, Prod.mk.injEq] at h
  all_goals try exact h.2.1.symm
  obtain ⟨⟨v, f⟩, inc, h⟩ := split_ok h
  have eq := increment_restore _ v f inc
  simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq, eq] at h
  exact h.2.1.symm

theorem restore (self : StageBound) (rhs : Option StageBound) (up : Bool)
    (ring : Slice U8) (out : StageBound) (back : StageBound → StageBound)
    (rhs1 : Option StageBound) (ring1 : Slice U8)
    (h : PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign self rhs up ring =
      .ok (out, back, rhs1, ring1)) :
    back = (fun x => {self with digits := x.digits}) ∧ rhs1 = rhs := by
  unfold PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign
    PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign.bySide at h
  obtain ⟨⟨⟨exp, pos, lost⟩, buf⟩, _, h⟩ := split_ok h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨res, f, next⟩, write, h⟩ := split_ok h
  have eq := write_restore _ _ _ _ _ _ res f next write
  simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq, eq] at h
  exact ⟨h.2.1.symm, h.2.2.1.symm⟩

theorem full (self : StageBound) (rhs : Option StageBound) (up : Bool) (ring : Slice U8) :
    PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign self rhs up ring =
      Std.bind (multiplyAssign (standalone self) (rhs.map standalone) up ring) fun p =>
        ok (staged p.1, fun x => {self with digits := x.digits}, rhs, p.2) := by
  rw [← project, Std.bind_assoc]
  cases h : PowerStage.feelite_decnum.rounded_power.Bound.multiply_assign self rhs up ring with
  | ret p =>
    rcases p with ⟨out, back, rhs1, ring1⟩
    obtain ⟨rfl, rfl⟩ := restore self rhs up ring out back rhs1 ring1 h
    simp only [Std.bind_ok]
    rfl
  | vis i k =>
    cases i
    rw [Std.bind_vis]
    congr 1
    funext x
    exact x.elim
  | div => rw [Std.bind_div]

end Feelite.PowerAssign
#print axioms Feelite.PowerAssign.loop_eq
#print axioms Feelite.PowerAssign.read
#print axioms Feelite.PowerAssign.write
#print axioms Feelite.PowerAssign.project
#print axioms Feelite.PowerAssign.run
#print axioms Feelite.PowerAssign.control
#print axioms Feelite.PowerAssign.restore
#print axioms Feelite.PowerAssign.full
