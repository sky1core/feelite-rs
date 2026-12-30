import RoundedPowerOperationReturned
import PowerOperationProof
import PowerPreparationFrame

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std Result ControlFlow
open BoundaryPowerSpec (Number Span DecimalScale Failure)
open BoundarySpec (value Classified)
open RoundedPowerDriver (Overflows)
open RestatementView (StoredValue stored ValidSlots IsNarrow WideReads StoreValue)
open feelite.number (WideSlots)
open Lean.Order
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (IsNarrow SelectsNarrow)
open RoundedPowerDriver hiding Ended
open PublicClassificationSpec (coefficientValue)
open BoundaryCommon (coefficient_lt)
open private wide_work_lower_bound workspace_returns next_precision_bounds before_charge placed_slots from RoundedPowerDriverProof
open feelite.feelite_decnum.rounded_power (PowerWorkspace PowerPrecision.doubled)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.number (NumberStorage)
open private rejection_not_number from RoundedPowerOperationReturned


theorem lifted_failure {run : RoundedPowerDriver.DriverResult} {f : Failure} {left : Usize} {out : WideSlots}
    (returned : lifted run = .ok ((.failure f, left), out)) :
  run = .ok ((.failure f, left), out) := by
  unfold lifted at returned
  change Std.bind run _ = .ok _ at returned
  obtain ⟨⟨⟨outcome, rest⟩, slots⟩, ran, ret⟩ := NumberStorageProof.bind_returned returned
  have same : ((ended outcome, rest), slots) = ((.failure f, left), out) :=
    Result.ok_injective ret
  cases outcome <;> simp [ended] at same
  case failure =>
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact ran

theorem operate_returned_equal (target : OperationTarget)
    {slots₁ slots₂ : WideSlots}
    {stops₁ stops₂ : ℕ → Bool} {span₁ span₂ : Span} {scale₁ scale₂ : DecimalScale}
    {initial₁ initial₂ left₁ left₂ : Usize}
    {b₁ b₂ e₁ e₂ n₁ n₂ : Number}
    {b₁View : StoredValue} (read_b₁ : RestatementView.stored b₁ = b₁View)
    {b₂View : StoredValue} (read_b₂ : RestatementView.stored b₂ = b₂View)
    {e₁View : StoredValue} (read_e₁ : RestatementView.stored e₁ = e₁View)
    {e₂View : StoredValue} (read_e₂ : RestatementView.stored e₂ = e₂View)
    (hs₁ : scale₁.val ≤ 38) (hs₂ : scale₂.val ≤ 38)
    (hr₁ : initial₁.val ≤ 2 ^ 20) (hr₂ : initial₂.val ≤ 2 ^ 20)
    (scale : scale₁.val = scale₂.val) (base : value b₁View = value b₂View)
    (exponent : value e₁View = value e₂View)
    {out₁ out₂ : WideSlots}
    (validSlots₁ : ValidSlots slots₁)
    (validSlots₂ : ValidSlots slots₂)
    (first : operate slots₁ stops₁ span₁ (some b₁) (some e₁) scale₁ initial₁ =
      .ok ((.value (some n₁), left₁), out₁))
    (second : operate slots₂ stops₂ span₂ (some b₂) (some e₂) scale₂ initial₂ =
      .ok ((.value (some n₂), left₂), out₂)) :
  ValidSlots out₁ ∧ ValidSlots out₂ ∧ (∃ v w, RestatementView.stored n₁ = v ∧ RestatementView.stored n₂ = w ∧ value v = value w) := by
  obtain ⟨outValid₁, v, hv, b, e, bv, ev, k, hb, he, hbr, her, integral₁, _, _, round₁, _, _⟩ :=
    operate_returned_number target hs₁ hr₁ validSlots₁ first
  obtain ⟨outValid₂, w, hw, b', e', bv', ev', k', hb', he', hbr', her', integral₂, _, _, round₂, _, _⟩ :=
    operate_returned_number target hs₂ hr₂ validSlots₂ second
  cases Option.some.inj hb
  cases Option.some.inj he
  cases Option.some.inj hb'
  cases Option.some.inj he'
  rw [read_b₁] at hbr
  rw [read_b₂] at hbr'
  rw [read_e₁] at her
  rw [read_e₂] at her'
  subst bv
  subst bv'
  subst ev
  subst ev'
  have eq : (k : ℚ) = (k' : ℚ) := integral₁.symm.trans (exponent.trans integral₂)
  have same : k = k' := by exact_mod_cast eq
  change BoundarySpec.value b₁View = BoundarySpec.value b₂View at base
  rw [base, scale, same] at round₁
  exact ⟨outValid₁, outValid₂, v, w, hv, hw, RoundedPowerDriver.rounded_unique round₁ round₂⟩

theorem direct_returned_failure {run slots span remaining s q out left f}
    (direct : DirectOperation run slots span remaining s q)
    (returned : run = .ok ((.failure f, left), out)) :
    out = slots ∧ Overflows s q ∧
      feelite.eval.numeric.range_overflow span (toStr "**") = .ok f := by
  rcases direct.2 with ⟨over, rejected⟩ | ⟨_, _, ready, _⟩
  · obtain ⟨_, diagnostic, eq⟩ := NumberStorageProof.bind_returned (rejected.symm.trans returned)
    cases Result.ok_injective eq
    exact ⟨rfl, over, diagnostic⟩
  · cases Result.ok_injective (ready.symm.trans returned)

theorem operate_allowed_failure (target : OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {scale : DecimalScale} {initial left : Usize}
    {f : Failure} {b e : Number} {k : ℤ}
    {bView : StoredValue} (read_b : RestatementView.stored b = bView)
    {eView : StoredValue} (read_e : RestatementView.stored e = eView)
    (hs : scale.val ≤ 38) (hr : initial.val ≤ 2 ^ 20)
    (integer : value eView = (k : ℚ)) (inRange : |k| ≤ 999999999)
    (valid : value bView ≠ 0 ∨ 0 < k)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (returned : operate slots stops span (some b) (some e) scale initial = .ok ((.failure f, left), out)) :
  ValidSlots out ∧ (Overflows scale.val (value bView ^ k) ∧
      feelite.eval.numeric.range_overflow span (toStr "**") = .ok f) := by
  have casesAll := target slots stops span (some b) (some e) scale initial hs hr
  obtain ⟨_, _, domain⟩ := casesAll.2 e rfl trivial
  obtain ⟨_, values⟩ := domain k (by rwa [read_e]) inRange
  obtain ⟨_, _, zeroPos, one, general⟩ := values b rfl trivial
  rw [← read_b] at valid ⊢
  by_cases zero : value (stored b) = 0
  · have pos : 0 < k := valid.resolve_left (fun notzero => notzero zero)
    obtain ⟨_, run, _⟩ := zeroPos zero pos
    cases Result.ok_injective (run.symm.trans returned)
  · by_cases kzero : k = 0
    · obtain ⟨_, run, _⟩ := one zero kzero
      cases Result.ok_injective (run.symm.trans returned)
    · rcases general zero kzero with ⟨operands, _, run, ends⟩ | ⟨_, direct⟩
      · have driverRun := lifted_failure (run.symm.trans returned)
        have observed := ends validSlots
        dsimp only at observed
        rw [driverRun] at observed
        exact ⟨RoundedPowerDriver.drive_preserves_slots validSlots driverRun,
          RoundedPowerDriver.ends_returned_failure observed⟩
      · obtain ⟨rfl, over, diagnostic⟩ := direct_returned_failure direct returned
        exact ⟨validSlots, over, diagnostic⟩

private theorem returned_narrow_from_fixed (convert : PublicClassificationSpec.I64ToI32Contract)
    {slots out : WideSlots} {c : feelite.feelite_decnum.Uint256} {e : I64} {negative : Bool}
    {n : Number} (ret : feelite.number.Number.from_fixed slots c e negative = .ok (n, out))
    (narrow : IsNarrow n) : AllNarrow negative (.Value c e) := by
  intro d parts
  unfold feelite.number.Number.from_fixed at ret
  rw [parts, Std.bind_ok] at ret
  unfold feelite.number.Number.from_exact at ret
  obtain ⟨classification, _, placed⟩ := NumberStorageProof.bind_returned ret
  obtain ⟨storage, selected, _, _, width⟩ := NumberStorageProof.selected convert d classification
  rw [selected, Std.bind_ok] at placed
  apply width.mpr
  cases storage with
  | Narrow low => exact ⟨low, rfl⟩
  | Wide wide =>
    unfold NumberStorage.place at placed
    obtain ⟨⟨pointer, updated⟩, _, result⟩ := NumberStorageProof.bind_returned placed
    cases Result.ok_injective result
    exact False.elim narrow

private theorem before_storage_step (kernel : Stage) (stops : ℕ → Bool) (operands : PowerOperands)
    (index : ℕ) (rem : Usize) (precision : PowerPrecision) :
    passBeforeStorage kernel stops operands (index, rem, precision) =
      Std.bind (feelite.eval.numeric.PowerOperands.stage_bound operands precision) (fun bounds =>
        Std.bind (feelite.eval.wide_work_units bounds.2) (fun blocks =>
          Std.bind (feelite.core.num.Usize.saturating_mul bounds.1 blocks) (fun units =>
            match spend (stops index) rem units with
            | .inr .stopped => .ok (done (.stopped, rem))
            | .inr _ => .ok (done (.limit, rem))
            | .inl left => Std.bind (PowerWorkspace.new precision) (fun w =>
              Std.bind (kernel operands.base operands.power operands.scale operands.inverse w)
                (fun report => match report.1 with
                  | .NeedsMorePrecision => Std.bind (PowerPrecision.doubled precision)
                      (fun next => .ok (cont (index + 1, left, next)))
                  | _ => .ok (done (.stage report.1, left))))))) := by
  unfold passBeforeStorage
  refine congrArg (Std.bind _) ?_
  funext bounds
  refine congrArg (Std.bind _) ?_
  funext blocks
  refine congrArg (Std.bind _) ?_
  funext units
  exact before_charge (stops index) rem units _ _ _

unseal Result in
private theorem returned_after_stage {kernel : Stage} {finish : Finish}
    (finishBody : ∀ slots span request precision, finish slots span request precision =
      Std.bind (PowerWorkspace.new precision) (fun workspace =>
        Std.bind (kernel request.base request.power request.scale request.inverse workspace)
          (fun (report, _) =>
            match report with
            | .Value coefficient exponent =>
              Std.bind (feelite.number.Number.from_fixed slots coefficient exponent request.negative)
                (fun (n, out) => .ok (.Ok (.Complete n), out))
            | .Overflow =>
              Std.bind (feelite.eval.numeric.range_overflow span (toStr "**"))
                (fun f => .ok (.Err f, slots))
            | .NeedsMorePrecision => .ok (.Ok .Refine, slots))))
    {slots out : WideSlots} {stops : ℕ → Bool} {span : Span}
    {operands : PowerOperands} {remaining left : Usize} {ending : RoundedPowerDriver.Ended}
    (run : driveWith finish slots stops span operands remaining = .ok ((ending, left), out))
    {report beforeLeft}
    (beforeRun : driveBeforeStorage kernel
      stops operands remaining = .ok (report, beforeLeft)) :
    match report with
    | .stage (.Value c e) =>
      ∃ n, ending = .value n ∧ feelite.number.Number.from_fixed slots c e operands.negative = .ok (n, out)
    | .stage .Overflow =>
      ∃ f, ending = .failure f ∧ feelite.eval.numeric.range_overflow span (toStr "**") = .ok f
    | .stage .NeedsMorePrecision => False
    | .stopped => ending = .stopped
    | .limit => ending = .limit := by
  let before := passBeforeStorage kernel stops operands
  let actual := passWith finish stops span operands
  let observed (original : WideSlots) (report : BeforeStorage) : Prop :=
    match report with
    | .stage (.Value c e) =>
      ∃ n, ending = .value n ∧ feelite.number.Number.from_fixed original c e operands.negative = .ok (n, out)
    | .stage .Overflow =>
      ∃ f, ending = .failure f ∧ feelite.eval.numeric.range_overflow span (toStr "**") = .ok f
    | .stage .NeedsMorePrecision => False
    | .stopped => ending = .stopped
    | .limit => ending = .limit
  let P (rec : (ℕ × Usize × PowerPrecision) → Result (BeforeStorage × Usize)) : Prop :=
    ∀ state report rem, rec state = .ok (report, rem) →
      ∀ slots, loop actual (state.1, state.2.1, state.2.2, slots) = .ok ((ending, left), out) →
        observed slots report
  have adm : admissible P := by
    unfold P
    apply admissible_pi
    intro state
    apply admissible_apply (β := fun _ : ℕ × Usize × PowerPrecision => Result (BeforeStorage × Usize))
      (fun _ m => ∀ report rem, m = .ok (report, rem) →
        ∀ slots, loop actual (state.1, state.2.1, state.2.2, slots) = .ok ((ending, left), out) →
          observed slots report) state
    intro chain nonempty holds report rem eq initial returned
    exact holds _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem nonempty eq) report rem rfl initial returned
  have fact : P (loop before) := by
    refine loop.fixpoint_induct before P adm ?_
    rintro rec ih ⟨index, rem, precision⟩ report remaining beforeRun slots actualRun
    change Std.bind (passBeforeStorage kernel stops operands (index, rem, precision)) _ = _ at beforeRun
    rw [before_storage_step] at beforeRun
    simp only [Std.bind_assoc] at beforeRun
    obtain ⟨⟨operations, wide⟩, bound, beforeRun⟩ := NumberStorageProof.bind_returned beforeRun
    obtain ⟨blocks, wideUnits, beforeRun⟩ := NumberStorageProof.bind_returned beforeRun
    obtain ⟨units, mul, beforeRun⟩ := NumberStorageProof.bind_returned beforeRun
    rw [loop.eq_1] at actualRun
    change Std.bind (passWith finish stops span operands (index, rem, precision, slots)) _ = _ at actualRun
    simp only [passWith, bound, wideUnits, mul, Std.bind_ok, Std.uncurry_apply_pair] at actualRun
    rcases spend_cases (stops index) rem units with ⟨spent, _⟩ | ⟨spent, _⟩ | ⟨debit, spent, _, _⟩
    · simp only [spent, Std.bind_ok] at beforeRun actualRun
      cases Result.ok_injective beforeRun
      cases Result.ok_injective actualRun
      rfl
    · simp only [spent, Std.bind_ok] at beforeRun actualRun
      cases Result.ok_injective beforeRun
      cases Result.ok_injective actualRun
      rfl
    · simp only [spent, Std.bind_assoc] at beforeRun
      obtain ⟨workspace, made, beforeRun⟩ := NumberStorageProof.bind_returned beforeRun
      obtain ⟨⟨stageReport, rest⟩, stage, beforeRun⟩ := NumberStorageProof.bind_returned beforeRun
      change kernel operands.base operands.power operands.scale operands.inverse workspace = _ at stage
      simp only [spent, Std.bind_ok, settleWith, finishBody, made, stage] at actualRun
      cases stageReport with
      | Overflow =>
        simp only [Std.bind_ok] at beforeRun
        cases Result.ok_injective beforeRun
        simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair] at actualRun
        obtain ⟨f, diagnostic, returned⟩ := NumberStorageProof.bind_returned actualRun
        cases Result.ok_injective returned
        exact ⟨f, rfl, diagnostic⟩
      | Value c e =>
        simp only [Std.bind_ok] at beforeRun
        cases Result.ok_injective beforeRun
        simp only [Std.bind_assoc] at actualRun
        obtain ⟨⟨n, out'⟩, fixed, returned⟩ := NumberStorageProof.bind_returned actualRun
        change Std.bind (.ok ((.Ok (.Complete n) : BoundaryPowerSpec.Outcome PowerStage), out')) _ =
          .ok ((ending, left), out) at returned
        rw [Std.bind_ok] at returned
        change Std.bind (.ok (done ((.value n, remaining), out') :
          ControlFlow LoopState ((RoundedPowerDriver.Ended × Usize) × WideSlots))) _ =
          .ok ((ending, left), out) at returned
        rw [Std.bind_ok] at returned
        cases Result.ok_injective returned
        exact ⟨n, rfl, fixed⟩
      | NeedsMorePrecision =>
        simp only [Std.bind_assoc] at beforeRun
        obtain ⟨next, doubled, nextRun⟩ := NumberStorageProof.bind_returned beforeRun
        simp only [Std.bind_ok] at nextRun
        simp only [doubled, Std.bind_ok] at actualRun
        change Std.bind (.ok (cont (index + 1, debit, next, slots) :
          ControlFlow LoopState ((RoundedPowerDriver.Ended × Usize) × WideSlots))) _ =
          .ok ((ending, left), out) at actualRun
        rw [Std.bind_ok] at actualRun
        exact ih (index + 1, debit, next) report remaining nextRun slots actualRun
  cases report <;> first | exact fact _ _ _ beforeRun slots run |
    (rename_i stageReport; cases stageReport <;> exact fact _ _ _ beforeRun slots run)

set_option backward.isDefEq.respectTransparency false in
private theorem before_storage_overflow (kernel : KernelStage) (bound : StageBound) (std : CoreUnits)
    {stops : ℕ → Bool} {operands : PowerOperands} {q : ℚ} {scale : DecimalScale} {remaining : Usize}
    (req : Requests operands q scale) (hs : scale.val ≤ 38) (hrem : remaining.val ≤ 2 ^ 20) :
    ∃ report left,
      driveBeforeStorage feelite.feelite_decnum.rounded_power.fixed_integer_power_stage
        stops operands remaining = .ok (report, left) ∧
      (report = .stage .Overflow → Overflows scale.val q) := by
  obtain ⟨cpos, qeq⟩ := request_facts req
  obtain ⟨-, npos, -, scaleEq, -⟩ := req
  obtain ⟨t, c, bare, split⟩ := Nat.exists_eq_pow_mul_and_not_dvd cpos.ne' 10 (by norm_num)
  have split' : coefficientValue operands.base.coefficient = c * 10 ^ t := by rw [split, mul_comm]
  have cPos : 0 < c := by
    by_contra! zero
    have : c = 0 := by omega
    exact bare (this ▸ dvd_zero 10)
  have width78 : width c ≤ 78 := by
    apply width_le c cPos
    have le : c ≤ coefficientValue operands.base.coefficient := by
      rw [split']
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    exact lt_of_le_of_lt le (coefficient_lt operands.base)
  have usize := usize_ge
  have u64 : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have main : ∀ (fuel index : ℕ) (rem p : Usize),
      131328 - p.val ≤ fuel → rem.val ≤ remaining.val → 308 ≤ p.val → p.val < 131328 →
      (p.val = 308 ∨ ∃ p0, p.val = 2 * p0 ∧ p0 < width c * operands.power.val ∧ p0 < 65664) →
      let before := loop (passBeforeStorage feelite.feelite_decnum.rounded_power.fixed_integer_power_stage
        stops operands) (index, rem, p)
      ∃ report left, before = .ok (report, left) ∧
        (report = .stage .Overflow → Overflows scale.val q) := by
    intro fuel
    induction fuel with
    | zero =>
      intro index rem p hf _ _ high
      omega
    | succ fuel ih =>
      intro index rem p hf within low high inv
      obtain ⟨operations, wide, hb, wv, ops4⟩ := bound operands p c t split' bare cPos (by omega)
      obtain ⟨blocks, hw, bv⟩ := wide_work_lower_bound std wide
      obtain ⟨units, hm, uv⟩ := std.mul operations blocks
      have charge : Charged operands p units := ⟨operations, wide, blocks, hb, hw, hm⟩
      have small : (units.val = 0 ∨ units.val ≤ rem.val) → p.val < 65664 := by
        intro charged
        rcases inv with first | ⟨p0, double, more, -⟩
        · omega
        · by_contra big
          have large : 65664 ≤ 2 * wide.val := by rw [wv]; omega
          have blocksLarge := bv large
          have power2 : 2 ≤ operands.power.val := by
            by_contra one
            have one' : operands.power.val = 1 := by omega
            rw [one'] at more
            omega
          have exceeds := blocksLarge.trans_le (Nat.mul_le_mul_right blocks.val (ops4 power2))
          omega
      dsimp only
      rw [loop.eq_1, before_storage_step]
      simp only [hb, hw, hm, Std.bind_ok]
      rcases spend_cases (stops index) rem units with ⟨spent, _⟩ | ⟨spent, _⟩ |
          ⟨left, spent, deducted, _⟩
      · simp only [spent, Std.bind_ok]
        exact ⟨_, _, rfl, fun h => by cases h⟩
      · simp only [spent, Std.bind_ok]
        exact ⟨_, _, rfl, fun h => by cases h⟩
      · simp only [spent]
        have pSmall := small (by omega)
        obtain ⟨w, hnew, wp, wlen⟩ := workspace_returns p (by omega)
        obtain ⟨rp, rest, hk, meets, complete⟩ := kernel operands.base operands.power
          operands.scale operands.inverse w cpos (by omega) (by rwa [scaleEq])
          (by rw [wp]; omega) (by rw [wp, u64]; omega) (by rw [wlen, wp])
        rw [wp] at complete
        rw [scaleEq] at meets
        cases rp with
        | Value cf x =>
          simp only [hnew, hk, Std.bind_ok]
          exact ⟨_, _, rfl, fun h => by cases h⟩
        | Overflow =>
          simp only [hnew, hk, Std.bind_ok]
          refine ⟨_, _, rfl, fun _ => ?_⟩
          rw [qeq]
          cases operands.negative
          · simpa only [Bool.false_eq_true, ite_false, one_mul, Meets] using meets
          · simpa only [ite_true, neg_one_mul] using overflows_neg meets
        | NeedsMorePrecision =>
          have more : p.val < width c * operands.power.val := by
            by_contra! enough
            exact complete c t split' bare enough rfl
          have two : (2#usize).val = 2 := rfl
          obtain ⟨next, hnext, nv⟩ := checked (Usize.mul_spec (x := p) (y := 2#usize)
            (by rw [two]; omega))
          rw [two] at nv
          simp only [hnew, hk, feelite.feelite_decnum.rounded_power.PowerPrecision.doubled,
            hnext, Std.bind_ok]
          obtain ⟨fuelLe, nextLow, nextHigh⟩ := next_precision_bounds hf low pSmall nv
          have leftLe : left.val ≤ remaining.val := by omega
          exact ih (index + 1) left next fuelLe leftLe nextLow nextHigh
            (Or.inr ⟨p.val, nv.trans (Nat.mul_comm _ _), more, pSmall⟩)
  unfold driveBeforeStorage feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL
  exact main 131328 0 remaining 308#usize (by omega) le_rfl (by decide) (by decide)
    (Or.inl rfl)

theorem store_exact_preserves_slots {slots next : WideSlots} {span : Span}
    {d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal} {operation : Str}
    {result : BoundaryPowerSpec.Outcome Number}
    (valid : ValidSlots slots)
    (run : feelite.eval.numeric.store_exact slots span operation d = .ok (result, next)) :
    ValidSlots next := by
  unfold feelite.eval.numeric.store_exact at run
  obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
  obtain ⟨r, _, run⟩ := NumberStorageProof.bind_returned run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, _, run⟩ := NumberStorageProof.bind_returned run
    cases Result.ok_injective run
    exact valid
  | Ok stored =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨⟨_, out⟩, placed, run⟩ := NumberStorageProof.bind_returned run
    cases Result.ok_injective run
    exact placed_slots stored slots valid placed

theorem prepare_power_preserves_slots {slots next : WideSlots} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {result : BoundaryPowerSpec.Outcome PowerRequest}
    (valid : ValidSlots slots)
    (run : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (result, next)) :
    ValidSlots next := by
  rcases prepare_power_frame run with ⟨rfl, _⟩ | ⟨_, _, _, stored, _⟩
  · exact valid
  · exact store_exact_preserves_slots valid stored

theorem operate_with_preserves_slots {finish : Finish}
    (validDrive : ∀ {slots stops span operands remaining result out},
      ValidSlots slots → driveWith finish slots stops span operands remaining =
        .ok (result, out) → ValidSlots out)
    {slots out : WideSlots} {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {outcome : Ended}
    (valid : ValidSlots slots)
    (observed : operateWith finish slots stops span base exponent scale remaining = .ok ((outcome, left), out)) :
    ValidSlots out := by
  unfold operateWith at observed
  obtain ⟨⟨request, next⟩, prepared, observed⟩ := NumberStorageProof.bind_returned observed
  simp only [Std.uncurry_apply_pair] at observed
  have validNext := prepare_power_preserves_slots valid prepared
  cases request with
  | Err f =>
    cases Result.ok_injective observed
    exact validNext
  | Ok request =>
    cases request with
    | Ready v =>
      cases Result.ok_injective observed
      exact validNext
    | Certify operands =>
      unfold lifted at observed
      obtain ⟨⟨⟨_, _⟩, _⟩, returned, liftedRun⟩ := NumberStorageProof.bind_returned observed
      cases Result.ok_injective liftedRun
      exact validDrive validNext returned

theorem operate_preserves_slots
    {slots out : WideSlots} {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {outcome : Ended}
    (valid : ValidSlots slots)
    (observed : operate slots stops span base exponent scale remaining = .ok ((outcome, left), out)) :
    ValidSlots out :=
  operate_with_preserves_slots (fun {_ _ _ _ _ _ _} valid run => drive_preserves_slots valid run) valid observed

theorem operate_proved_returned_number
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : RoundedPowerDriver.KernelStage)
    (bound : RoundedPowerDriver.StageBound) (std : RoundedPowerDriver.CoreUnits)
    (domain : (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract))
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (ret : operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), out)) :
  ((∀ n, base = some n ∨ exponent = some n → IsNarrow n) ∨ WideReads) →
  (IsNarrow n ∨ StoreValue) →
  ValidSlots out ∧ (∃ nv, RestatementView.stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧
      RoundedPowerDriver.Rounded scale.val (value bv ^ k) (value nv) ∧
      ¬ Overflows scale.val (value bv ^ k) ∧
      PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue nv.1.coefficient) nv.1.exponent.val nv.2) := by
  intro reads outputContent
  obtain ⟨null, casesExponent⟩ := (operation_holds integers exponents lib kernel bound std domain) slots stops span base exponent scale remaining hs hr
  cases exponent with
  | none =>
    have same := Result.ok_injective ((null rfl).symm.trans ret)
    cases same
  | some e =>
    obtain ⟨fraction, large, domainCases⟩ := casesExponent e rfl (reads.imp (fun narrow => narrow e (Or.inr rfl)) id)
    by_cases isInteger : ∃ k : ℤ, value (stored e) = (k : ℚ)
    · obtain ⟨k, integral⟩ := isInteger
      by_cases inRange : |k| ≤ 999999999
      · obtain ⟨nullBase, casesBase⟩ := domainCases k integral inRange
        cases base with
        | none =>
          have same := Result.ok_injective ((nullBase rfl).symm.trans ret)
          cases same
        | some b =>
          obtain ⟨zerozero, zeroNeg, zeroPos, exponentZero, general⟩ := casesBase b rfl (reads.imp (fun narrow => narrow b (Or.inl rfl)) id)
          by_cases zero : value (stored b) = 0
          · rcases lt_trichotomy k 0 with neg | kzero | pos
            · exact False.elim (rejection_not_number span .ZeroNegative remaining left n slots out
                ((zeroNeg zero neg).symm.trans ret))
            · exact False.elim (rejection_not_number span .ZeroZero remaining left n slots out
                ((zerozero zero kzero).symm.trans ret))
            · obtain ⟨num, run, holds⟩ := zeroPos zero pos
              have same := Result.ok_injective (run.symm.trans ret)
              cases same
              have p : value (stored b) ^ k = 0 := by rw [zero, zero_zpow k (by omega)]
              have rounded : Rounded scale.val 0 0 := by simpa using rounded_exact_integer scale.val 0
              have eq : value (stored n) = 0 := holds.1
              refine ⟨validSlots, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                integral, inRange, Or.inr pos, ?_, ?_, holds.2⟩
              · simpa only [p, eq] using rounded
              · rw [p, RoundedPowerDriver.operation_overflow_iff_of_rounded rounded]
                norm_num
          · by_cases kzero : k = 0
            · obtain ⟨num, run, holds⟩ := exponentZero zero kzero
              have same := Result.ok_injective (run.symm.trans ret)
              cases same
              have p : value (stored b) ^ k = 1 := by rw [kzero, zpow_zero]
              have rounded : Rounded scale.val 1 1 := by simpa using rounded_exact_integer scale.val 1
              have eq : value (stored n) = 1 := holds.1
              refine ⟨validSlots, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                integral, inRange, Or.inl zero, ?_, ?_, holds.2⟩
              · simpa only [p, eq] using rounded
              · rw [p, RoundedPowerDriver.operation_overflow_iff_of_rounded rounded]
                norm_num
            · rcases general zero kzero with ⟨operands, _, run, certified⟩ | ⟨_, direct⟩
              · have driverRun := lifted_number (run.symm.trans ret)
                have content : NoWideStorage
                    (driveBeforeStorage feelite.feelite_decnum.rounded_power.fixed_integer_power_stage stops operands remaining)
                      operands.negative ∨ StoreValue := by
                  rcases outputContent with narrow | store
                  · left
                    intro c exp beforeLeft beforeRun
                    obtain ⟨number, eq, fixed⟩ := returned_after_stage (fun _ _ _ _ => rfl) driverRun beforeRun
                    cases RoundedPowerDriver.Ended.value.inj eq
                    exact returned_narrow_from_fixed domain.2 fixed narrow
                  · exact Or.inr store
                obtain ⟨validOut, _, r, fits, rounds, holds⟩ :=
                  (certified validSlots content).1 ((.value n), left) out driverRun
                refine ⟨validOut, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                  integral, inRange, Or.inl zero, ?_, fits, holds.2⟩
                change Rounded scale.val (numberValue (stored b) ^ k) (numberValue (stored n))
                rwa [holds.1]
              · obtain ⟨rfl, rounds, within, holds⟩ := direct_returned_number direct ret
                exact ⟨validSlots, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                  integral, inRange, Or.inl zero, rounds, within, holds.2⟩
      · exact False.elim (rejection_not_number span .InvalidExponent remaining left n slots out
          ((large k integral (by omega)).symm.trans ret))
    · exact False.elim (rejection_not_number span .InvalidExponent remaining left n slots out
        ((fraction (fun k eq => isInteger ⟨k, eq⟩)).symm.trans ret))

theorem operate_proved_returned_equal
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : RoundedPowerDriver.KernelStage)
    (bound : RoundedPowerDriver.StageBound) (std : RoundedPowerDriver.CoreUnits)
    (domain : (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract))
    {slots₁ slots₂ : WideSlots}
    {stops₁ stops₂ : ℕ → Bool} {span₁ span₂ : Span} {scale₁ scale₂ : DecimalScale}
    {initial₁ initial₂ left₁ left₂ : Usize}
    {b₁ b₂ e₁ e₂ n₁ n₂ : Number}
    {b₁View : StoredValue} (read_b₁ : RestatementView.stored b₁ = b₁View)
    {b₂View : StoredValue} (read_b₂ : RestatementView.stored b₂ = b₂View)
    {e₁View : StoredValue} (read_e₁ : RestatementView.stored e₁ = e₁View)
    {e₂View : StoredValue} (read_e₂ : RestatementView.stored e₂ = e₂View)
    (hs₁ : scale₁.val ≤ 38) (hs₂ : scale₂.val ≤ 38)
    (hr₁ : initial₁.val ≤ 2 ^ 20) (hr₂ : initial₂.val ≤ 2 ^ 20)
    (scale : scale₁.val = scale₂.val) (base : value b₁View = value b₂View)
    (exponent : value e₁View = value e₂View)
    {out₁ out₂ : WideSlots}
    (validSlots₁ : ValidSlots slots₁)
    (validSlots₂ : ValidSlots slots₂)
    (first : operate slots₁ stops₁ span₁ (some b₁) (some e₁) scale₁ initial₁ =
      .ok ((.value (some n₁), left₁), out₁))
    (second : operate slots₂ stops₂ span₂ (some b₂) (some e₂) scale₂ initial₂ =
      .ok ((.value (some n₂), left₂), out₂)) :
  ((IsNarrow b₁ ∧ IsNarrow b₂ ∧ IsNarrow e₁ ∧ IsNarrow e₂) ∨ WideReads) →
  ((IsNarrow n₁ ∧ IsNarrow n₂) ∨ StoreValue) →
  ValidSlots out₁ ∧ ValidSlots out₂ ∧ (∃ v w, RestatementView.stored n₁ = v ∧ RestatementView.stored n₂ = w ∧ value v = value w) := by
  intro reads content
  have reads₁ : (∀ n, some b₁ = some n ∨ some e₁ = some n → IsNarrow n) ∨ WideReads :=
    reads.imp (fun h n eq => by
      rcases eq with hbase | hexp
      · exact Option.some.inj hbase ▸ h.1
      · exact Option.some.inj hexp ▸ h.2.2.1) id
  have reads₂ : (∀ n, some b₂ = some n ∨ some e₂ = some n → IsNarrow n) ∨ WideReads :=
    reads.imp (fun h n eq => by
      rcases eq with hbase | hexp
      · exact Option.some.inj hbase ▸ h.2.1
      · exact Option.some.inj hexp ▸ h.2.2.2) id
  obtain ⟨outValid₁, v, hv, b, e, bv, ev, k, hb, he, hbr, her, integral₁, _, _, round₁, _, _⟩ :=
    operate_proved_returned_number integers exponents lib kernel bound std domain hs₁ hr₁
      validSlots₁ first reads₁ (content.imp And.left id)
  obtain ⟨outValid₂, w, hw, b', e', bv', ev', k', hb', he', hbr', her', integral₂, _, _, round₂, _, _⟩ :=
    operate_proved_returned_number integers exponents lib kernel bound std domain hs₂ hr₂
      validSlots₂ second reads₂ (content.imp And.right id)
  cases Option.some.inj hb
  cases Option.some.inj he
  cases Option.some.inj hb'
  cases Option.some.inj he'
  cases hbr.symm.trans read_b₁
  cases hbr'.symm.trans read_b₂
  cases her.symm.trans read_e₁
  cases her'.symm.trans read_e₂
  have eq : (k : ℚ) = (k' : ℚ) := integral₁.symm.trans (exponent.trans integral₂)
  have same : k = k' := by exact_mod_cast eq
  rw [base, scale, same] at round₁
  exact ⟨outValid₁, outValid₂, v, w, hv, hw, RoundedPowerDriver.rounded_unique round₁ round₂⟩

theorem operate_proved_allowed_failure
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : RoundedPowerDriver.KernelStage)
    (bound : RoundedPowerDriver.StageBound) (std : RoundedPowerDriver.CoreUnits)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {scale : DecimalScale} {initial left : Usize}
    {f : Failure} {b e : Number} {k : ℤ}
    {bView : StoredValue} (read_b : RestatementView.stored b = bView)
    {eView : StoredValue} (read_e : RestatementView.stored e = eView)
    (hs : scale.val ≤ 38) (hr : initial.val ≤ 2 ^ 20)
    (integer : value eView = (k : ℚ)) (inRange : |k| ≤ 999999999)
    (valid : value bView ≠ 0 ∨ 0 < k)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (returned : operate slots stops span (some b) (some e) scale initial = .ok ((.failure f, left), out)) :
  ((IsNarrow b ∧ IsNarrow e) ∨ WideReads) →
  ValidSlots out ∧ (Overflows scale.val (value bView ^ k) ∧
      feelite.eval.numeric.range_overflow span (toStr "**") = .ok f) := by
  intro reads
  have prep := BoundaryPowerProof.holds integers exponents lib slots span (some b) (some e) scale
  obtain ⟨_, _, domainCases⟩ := prep.2 e rfl (reads.imp And.right id)
  obtain ⟨_, values⟩ := domainCases k (by rwa [read_e]) inRange
  obtain ⟨_, _, zeroPos, one, general⟩ := values b rfl (reads.imp And.left id)
  rw [← read_b] at valid ⊢
  have ready {v} (eq : feelite.eval.numeric.prepare_power slots span (some b) (some e) scale =
      .ok (.Ok (.Ready v), slots)) : operate slots stops span (some b) (some e) scale initial =
        .ok ((.value v, initial), slots) := by simp only [operateWith, eq, Std.bind_ok, Std.uncurry_apply_pair]
  by_cases zero : value (stored b) = 0
  · obtain ⟨_, run, _⟩ := zeroPos zero (valid.resolve_left (fun notzero => notzero zero))
    cases Result.ok_injective ((ready run).symm.trans returned)
  · by_cases kzero : k = 0
    · obtain ⟨_, run, _⟩ := one zero kzero
      cases Result.ok_injective ((ready run).symm.trans returned)
    · rcases general zero kzero hs with ⟨operands, prepared, requests⟩ | ⟨_, rounded, rejected | success⟩
      · have operating : operate slots stops span (some b) (some e) scale initial =
            lifted (drive slots stops span operands initial) := by simp only [operateWith, prepared, Std.bind_ok, Std.uncurry_apply_pair]
        have driverRun := lifted_failure (operating.symm.trans returned)
        obtain ⟨report, _, beforeRun, overflow⟩ := before_storage_overflow kernel bound std requests hs hr
        have shape := returned_after_stage (fun _ _ _ _ => rfl) driverRun beforeRun
        cases report with
        | stopped => cases shape
        | limit => cases shape
        | stage result =>
          cases result with
          | Value _ _ =>
            obtain ⟨_, eq, _⟩ := shape
            cases eq
          | NeedsMorePrecision => exact shape.elim
          | Overflow =>
            obtain ⟨_, eq, diagnostic⟩ := shape
            cases RoundedPowerDriver.Ended.failure.inj eq
            exact ⟨drive_preserves_slots validSlots driverRun, overflow rfl, diagnostic⟩
      · have ran : feelite.eval.numeric.prepare_power slots span (some b) (some e) scale =
            Std.bind (feelite.eval.numeric.range_overflow span (toStr "**")) (fun f => .ok (.Err f, slots)) :=
          rejected.2
        have eq : operate slots stops span (some b) (some e) scale initial = (do
            let f ← feelite.eval.numeric.range_overflow span (toStr "**")
            .ok ((.failure f, initial), slots)) := by
          unfold operate operateWith
          rw [ran]
          simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
        obtain ⟨rfl, over, diagnostic⟩ :=
          direct_returned_failure ⟨rounded, Or.inl ⟨rejected.1, eq⟩⟩ returned
        exact ⟨validSlots, over, diagnostic⟩
      · obtain ⟨_, _, run, _⟩ := success
        cases Result.ok_injective ((ready run).symm.trans returned)

#print axioms operate_proved_returned_number
#print axioms lifted_failure
#print axioms operate_returned_equal
#print axioms operate_allowed_failure
#print axioms operate_proved_returned_equal
#print axioms operate_proved_allowed_failure

end Feelite.PowerOperation
