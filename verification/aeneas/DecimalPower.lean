import DecimalStorage
import RoundedPowerOperationCoherence

namespace Feelite.DecimalPower

open Aeneas Aeneas.Std Result ControlFlow Lean.Order
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (stored ValidSlots IsNarrow StoreValue)
open feelite.number (WideSlots WideNumber NumberStorage)
open PowerOperation (operate OperationTarget)
open RoundedPowerDriver (Overflows Rounded drive passWith settleWith spend spend_cases LoopState)

private theorem invalid_slots_cannot_store {slots : WideSlots} {value : WideNumber}
    (invalid : ¬ ValidSlots slots) {answer} :
    feelite.number.WideSlots.store slots value ≠ .ok answer := by
  intro run
  unfold feelite.number.WideSlots.store at run
  obtain ⟨_, _, afterSlice⟩ := NumberStorageProof.bind_returned run
  obtain ⟨_, iterations, _⟩ := NumberStorageProof.bind_returned afterSlice
  unfold feelite.number.WideSlots.store_loop at iterations
  rw [loop.eq_1] at iterations
  obtain ⟨_, step, _⟩ := NumberStorageProof.bind_returned iterations
  unfold feelite.number.WideSlots.store_loop.body at step
  have outside : slots.slots.val[slots.next.val]? = none := by
    apply List.getElem?_eq_none
    rw [slots.slots.property, show (8#usize).val = 8 from rfl]
    exact Nat.le_of_not_gt invalid
  simp [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, outside] at step

private theorem fixed_from_invalid {slots out : WideSlots}
    (invalid : ¬ ValidSlots slots) {c : feelite.feelite_decnum.Uint256} {e : I64} {negative : Bool}
    {n : Number} (returned : feelite.number.Number.from_fixed slots c e negative = .ok (n, out))
    (fresh : WideSlots) :
    feelite.number.Number.from_fixed fresh c e negative = .ok (n, fresh) := by
  unfold feelite.number.Number.from_fixed at returned ⊢
  obtain ⟨d, parts, returned⟩ := NumberStorageProof.bind_returned returned
  rw [parts, Std.bind_ok]
  unfold feelite.number.Number.from_exact at returned ⊢
  obtain ⟨tag, classified, returned⟩ := NumberStorageProof.bind_returned returned
  rw [classified, Std.bind_ok]
  obtain ⟨storage, selected, returned⟩ := NumberStorageProof.bind_returned returned
  rw [selected, Std.bind_ok]
  cases storage with
  | Narrow small =>
    change Result.ok (.Narrow small, slots) = Result.ok (n, out) at returned
    cases Result.ok_injective returned
    rfl
  | Wide wide =>
    unfold NumberStorage.place at returned
    obtain ⟨_, allocated, _⟩ := NumberStorageProof.bind_returned returned
    exact False.elim (invalid_slots_cannot_store invalid allocated)

unseal Result in
private theorem drive_from_invalid {slots out : WideSlots} (invalid : ¬ ValidSlots slots)
    (fresh : WideSlots) {stops : ℕ → Bool} {span : Span} {ops : PowerOperands}
    {remaining left : Usize} {n : Number}
    (returned : drive slots stops span ops remaining = .ok ((.value n, left), out)) :
    drive fresh stops span ops remaining = .ok ((.value n, left), fresh) := by
  let body := RoundedPowerDriver.pass stops span ops
  let P (rec : LoopState → RoundedPowerDriver.DriverResult) : Prop :=
    ∀ (i : ℕ) (r p : Usize), rec (i, r, p, slots) = .ok ((.value n, left), out) →
      loop body (i, r, p, fresh) = .ok ((.value n, left), fresh)
  have adm : admissible P := by
    unfold P
    apply admissible_pi
    intro i
    apply admissible_pi
    intro r
    apply admissible_pi
    intro p
    apply admissible_apply (β := fun _ : LoopState => RoundedPowerDriver.DriverResult)
      (fun _ m => m = .ok ((.value n, left), out) →
        loop body (i, r, p, fresh) = .ok ((.value n, left), fresh)) (i, r, p, slots)
    intro chain nonempty good eq
    exact good _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem nonempty eq) rfl
  have main : P (loop body) := by
    refine loop.fixpoint_induct body P adm ?_
    intro rec ih i r p old
    have step (s : WideSlots) : body (i, r, p, s) =
        Std.bind (feelite.eval.numeric.PowerOperands.stage_bound ops p) (fun bounds =>
          Std.bind (feelite.eval.wide_work_units bounds.2) (fun blocks =>
            Std.bind (feelite.core.num.Usize.saturating_mul bounds.1 blocks) (fun units =>
              match spend (stops i) r units with
              | .inr ended => .ok (done ((ended, r), s))
              | .inl debit => RoundedPowerDriver.settle span ops i p debit s))) := rfl
    change Std.bind (body (i, r, p, slots)) _ = _ at old
    rw [step] at old
    simp only [Std.bind_assoc] at old
    obtain ⟨bounds, bound, old⟩ := NumberStorageProof.bind_returned old
    obtain ⟨blocks, blocksRun, old⟩ := NumberStorageProof.bind_returned old
    obtain ⟨units, mul, old⟩ := NumberStorageProof.bind_returned old
    rw [loop.eq_1, step, bound, Std.bind_ok, blocksRun, Std.bind_ok, mul, Std.bind_ok]
    rcases spend_cases (stops i) r units with ⟨spent, _⟩ | ⟨spent, _⟩ | ⟨debit, spent, _, _⟩
    · simp only [spent, Std.bind_ok] at old
      cases Result.ok_injective old
    · simp only [spent, Std.bind_ok] at old
      cases Result.ok_injective old
    · simp only [spent] at old ⊢
      simp only [settleWith, feelite.eval.numeric.finish_integer_power, Std.bind_assoc] at old
      obtain ⟨workspace, made, old⟩ := NumberStorageProof.bind_returned old
      obtain ⟨⟨report, rest⟩, stage, old⟩ := NumberStorageProof.bind_returned old
      simp only [Std.uncurry_apply_pair] at old
      cases report with
      | Overflow =>
        simp only [Std.bind_assoc, Std.bind_ok] at old
        obtain ⟨f, _, ret⟩ := NumberStorageProof.bind_returned old
        change Std.bind (.ok (done ((.failure f, debit), slots)) :
          Result (ControlFlow LoopState ((RoundedPowerDriver.Ended × Usize) × WideSlots))) _ = _ at ret
        rw [Std.bind_ok] at ret
        cases Result.ok_injective ret
      | Value c e =>
        simp only [Std.bind_assoc] at old
        obtain ⟨⟨number, next⟩, fixed, ret⟩ := NumberStorageProof.bind_returned old
        simp only [Std.bind_ok, Std.uncurry_apply_pair] at ret
        cases Result.ok_injective ret
        simp only [settleWith, feelite.eval.numeric.finish_integer_power, made, stage,
          fixed_from_invalid invalid fixed fresh, Std.bind_ok, Std.uncurry_apply_pair]
      | NeedsMorePrecision =>
        change Std.bind (.ok ((.Ok .Refine : BoundaryPowerSpec.Outcome PowerStage), slots)) _ = _ at old
        rw [Std.bind_ok] at old
        change Std.bind (Std.bind (feelite.feelite_decnum.rounded_power.PowerPrecision.doubled p)
          (fun next => .ok (cont (i + 1, debit, next, slots)))) _ = _ at old
        rw [Std.bind_assoc] at old
        obtain ⟨next, doubled, ret⟩ := NumberStorageProof.bind_returned old
        simp only [Std.bind_ok] at ret
        simp only [settleWith, feelite.eval.numeric.finish_integer_power, made, stage, doubled,
          Std.bind_ok, Std.uncurry_apply_pair]
        exact ih (i+1) debit next ret
  exact main 0 remaining feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL returned

private theorem store_exact_from_invalid {slots out : WideSlots} (invalid : ¬ ValidSlots slots)
    (fresh : WideSlots) {span : Span} {d : feelite.feelite_decnum.fixed_exact.normalized.NarrowDecimal}
    {n : Number}
    (returned : feelite.eval.numeric.store_exact slots span (toStr "**") (.Narrow d) = .ok (.Ok n, out)) :
    feelite.eval.numeric.store_exact fresh span (toStr "**") (.Narrow d) = .ok (.Ok n, fresh) := by
  unfold feelite.eval.numeric.store_exact at returned ⊢
  obtain ⟨_, classified, returned⟩ := NumberStorageProof.bind_returned returned
  obtain ⟨choice, chosen, returned⟩ := NumberStorageProof.bind_returned returned
  simp only [classified, chosen, Std.bind_ok]
  cases choice with
  | Err f =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at returned
    obtain ⟨result, residual, returned⟩ := NumberStorageProof.bind_returned returned
    have failure : Result.ok (.Err f : BoundaryPowerSpec.Outcome Number) = .ok result := by
      simpa only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok, Std.bind_tc_ok] using residual
    cases Result.ok_injective failure
    cases Result.ok_injective returned
  | Ok storage =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at returned ⊢
    cases storage with
    | Narrow _ =>
      simp only [NumberStorage.place, Std.bind_ok, Std.uncurry_apply_pair] at returned ⊢
      cases Result.ok_injective returned
      rfl
    | Wide wide =>
      unfold NumberStorage.place at returned
      rw [Std.bind_assoc] at returned
      obtain ⟨_, allocated, _⟩ := NumberStorageProof.bind_returned returned
      exact False.elim (invalid_slots_cannot_store invalid allocated)

private theorem refit_invalid_slots {slots out : WideSlots} (invalid : ¬ ValidSlots slots)
    (fresh : WideSlots) {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (returned : operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), out)) :
    operate fresh stops span base exponent scale remaining = .ok ((.value (some n), left), fresh) := by
  unfold operate PowerOperation.operateWith at returned ⊢
  obtain ⟨⟨request, next⟩, prepared, returned⟩ := NumberStorageProof.bind_returned returned
  simp only [Std.uncurry_apply_pair] at returned
  rcases PowerOperation.prepare_power_frame prepared with ⟨rfl, replay⟩ | ⟨d, r, req, stored, replay⟩
  · simp only [replay fresh, Std.bind_ok, Std.uncurry_apply_pair]
    cases request with
    | Err _ => cases Result.ok_injective returned
    | Ok request =>
      cases request with
      | Ready _ =>
        cases Result.ok_injective returned
        rfl
      | Certify ops =>
        have before := PowerOperation.lifted_number returned
        have drive := drive_from_invalid invalid fresh before
        simp only [PowerOperation.lifted, drive, Std.bind_ok, Std.uncurry_apply_pair, PowerOperation.ended]
  · subst request
    cases r with
    | Err _ => cases Result.ok_injective returned
    | Ok _ =>
      cases Result.ok_injective returned
      simp only [replay fresh fresh (store_exact_from_invalid invalid fresh stored),
        PowerOperation.directRequest, Std.bind_ok, Std.uncurry_apply_pair]

open DecimalStorage (Fits)
open BoundaryPowerSpec (numberValue)

theorem rounded_fits {s : ℕ} {q r : ℚ}
    (scale : s ≤ 38) (within : ¬ Overflows s q) (rounded : Rounded s q r) : Fits 76 r := by
  have mag : |r| < 10 ^ 38 := lt_of_not_ge fun ge => within (.inr ⟨r, rounded, ge⟩)
  obtain ⟨n, _, rfl⟩ := rounded
  rw [abs_div, abs_of_pos (show (0 : ℚ) < 10 ^ s by positivity)] at mag
  have lt := (div_lt_iff₀ (show (0 : ℚ) < 10 ^ s by positivity)).mp mag
  rw [← pow_add] at lt
  have bound : |n| < (10 : ℤ) ^ 76 := by
    have lim : (10 : ℚ) ^ (38 + s) ≤ 10 ^ 76 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast lt.trans_le lim
  refine ⟨n, s, ?_, by omega, by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]⟩
  exact_mod_cast (show (↑n.natAbs : ℤ) < 10 ^ 76 by simpa using bound)

def StoredResults : Prop :=
  ∀ slots stops span base exponent scale remaining left n out,
    scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), out) →
    let v := RestatementView.stored n
    Fits 76 (numberValue v) ∧
      PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue v.1.coefficient) v.1.exponent.val v.2

def StoredExecutionResults : Prop :=
  ∀ slots stops span base exponent scale remaining left n out,
    ValidSlots slots → scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), out) →
    (IsNarrow n ∨ StoreValue) →
    let v := RestatementView.stored n
    Fits 76 (numberValue v) ∧
      PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue v.1.coefficient) v.1.exponent.val v.2 ∧
      ValidSlots out

theorem stored : OperationTarget → StoredResults := by
  intro target slots stops span base exponent scale remaining left n out hs hr run
  have finish {rs os : WideSlots} (valid : ValidSlots rs)
      (returned : operate rs stops span base exponent scale remaining = .ok ((.value (some n), left), os)) :
      Fits 76 (numberValue (RestatementView.stored n)) ∧ Classified (RestatementView.stored n) := by
    obtain ⟨_, _, rfl, _, _, _, _, _, _, _, _, _, _, _, _, rounds, within, classified⟩ :=
      PowerOperation.operate_returned_number target hs hr valid returned
    exact ⟨rounded_fits hs within rounds, classified⟩
  by_cases valid : ValidSlots slots
  · exact finish valid run
  · let fresh : WideSlots := { slots with next := 0#usize }
    have freshValid : ValidSlots fresh := by
      change (0 : Nat) < 8
      decide
    exact finish freshValid (refit_invalid_slots valid fresh run)

#print axioms stored

end Feelite.DecimalPower
