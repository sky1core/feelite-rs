import ExactDecimalArithmeticSpec
import ExactDecimalArithmeticSpecIndependent
import Mathlib.Tactic.Ring

open Aeneas Aeneas.Std feelite_decnum

namespace Feelite.ExactDecimalArithmeticSpecEquivalence

open ExactDecimalArithmeticSpecIndependent (Decimal Operation Storable exactValue)

def independentDecimal (d : fixed_exact.normalized.FixedExactDecimal) :
    ExactDecimalArithmeticSpecIndependent.Decimal :=
  ⟨d.coefficient, d.exponent, d.negative⟩

def coreDecimal (d : ExactDecimalArithmeticSpecIndependent.Decimal) :
    fixed_exact.normalized.FixedExactDecimal :=
  ⟨d.coefficient, d.exponent, d.negative⟩

def independentKernel (f : ExactDecimalArithmeticSpec.Kernel) : ExactDecimalArithmeticSpecIndependent.Kernel := fun op a b => do
  let coreOp := match op with
    | .Add => fixed_exact.normalized.FixedExactOperation.Add
    | .Subtract => .Subtract
    | .Multiply => .Multiply
  let result ← f coreOp (coreDecimal a) (coreDecimal b)
  match result with
  | .Ok d => .ok (.Ok (independentDecimal d))
  | .Err .Unrepresentable => .ok (.Err .Unrepresentable)

def value (d : fixed_exact.normalized.FixedExactDecimal) : ℚ :=
  ExactDecimalArithmeticSpecIndependent.value (independentDecimal d)

theorem independentKernel_eq (kernel : ExactDecimalArithmeticSpec.Kernel) :
    independentKernel kernel = kernel := by
  have same : (fun r : ExactDecimalArithmeticSpec.ArithmeticResult =>
      match r with
      | .Ok d => Result.ok (.Ok (independentDecimal d))
      | .Err .Unrepresentable => Result.ok (.Err .Unrepresentable)) = Result.ok := by
    funext r
    cases r with
    | Ok d => rfl
    | Err e => cases e; rfl
  funext op a b
  cases op <;> (simp only [independentKernel, coreDecimal]; rw [same, Std.bind_pure])

private theorem foldr_eq_four (l : List Std.U64) (h : l.length = 4) :
    l.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 =
      (l[0]'(by omega)).val + (l[1]'(by omega)).val * 2 ^ 64
        + (l[2]'(by omega)).val * 2 ^ 128 + (l[3]'(by omega)).val * 2 ^ 192 := by
  obtain ⟨_, l1, rfl, h1⟩ := (List.length_eq_succ_iff (n := 3)).mp h
  obtain ⟨_, l2, rfl, h2⟩ := (List.length_eq_succ_iff (n := 2)).mp h1
  obtain ⟨_, l3, rfl, h3⟩ := (List.length_eq_succ_iff (n := 1)).mp h2
  obtain ⟨_, l4, rfl, h4⟩ := (List.length_eq_succ_iff (n := 0)).mp h3
  have hnil := List.length_eq_zero_iff.mp h4
  subst l4
  simp only [List.foldr_cons, List.foldr_nil, List.getElem_cons_zero, List.getElem_cons_succ]
  ring

private theorem value_eq (d : Decimal) : ExactDecimalArithmeticSpec.exactValue d = value d := by
  unfold ExactDecimalArithmeticSpec.exactValue ExactDecimalArithmeticSpec.decimalValue ExactDecimalArithmeticSpec.coefficientValue value
    independentDecimal ExactDecimalArithmeticSpecIndependent.value ExactDecimalArithmeticSpecIndependent.coefficientValue
  rw [foldr_eq_four d.coefficient.val d.coefficient.property]
  cases d.negative <;> simp

private abbrev radix : ℕ := 2 ^ 64

private theorem radix_pos : 0 < radix := by decide

private theorem foldr_lt (l : List Std.U64) :
    l.foldr (fun word higher => word.val + radix * higher) 0 < radix ^ l.length := by
  induction l with
  | nil => simp
  | cons word tail ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ, Nat.mul_comm (radix ^ tail.length)]
    have hword : word.val < radix := BitVec.toNat_lt_twoPow_of_le (by decide)
    calc
      _ < radix + radix * tail.foldr (fun word higher => word.val + radix * higher) 0 :=
        Nat.add_lt_add_right hword _
      _ = radix * (tail.foldr (fun word higher => word.val + radix * higher) 0 + 1) := by
        rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

private theorem exists_words (length n : ℕ) (h : n < radix ^ length) :
    ∃ l : List Std.U64, l.length = length ∧
      l.foldr (fun word higher => word.val + radix * higher) 0 = n := by
  induction length generalizing n with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨[], rfl, by simpa only [List.foldr_nil] using (Nat.lt_one_iff.mp h).symm⟩
  | succ length ih =>
    have hdiv : n / radix < radix ^ length :=
      (Nat.div_lt_iff_lt_mul radix_pos).2 (by simpa only [pow_succ] using h)
    obtain ⟨l, hl, hv⟩ := ih (n / radix) hdiv
    let bound := Nat.mod_lt n radix_pos
    refine ⟨Std.U64.ofNatCore (n % radix) bound :: l, by simp [hl], ?_⟩
    rw [List.foldr_cons, Std.U64.ofNatCore_val_eq, hv, Nat.mod_add_div]

private theorem fitsStorage_iff (q : ℚ) : ExactDecimalArithmeticSpec.FitsStorage q ↔ Storable q := by
  constructor
  · rintro ⟨c, e, hc, hlo, hhi, hq⟩
    obtain ⟨l, hl, hv⟩ := exists_words 4 c.natAbs hc
    let words : Uint256 := Aeneas.Std.Array.from l hl
    have hwords : ExactDecimalArithmeticSpec.coefficientValue words = c.natAbs := by
      unfold ExactDecimalArithmeticSpec.coefficientValue words
      rw [Aeneas.Std.Array.from_val]
      exact hv
    let exponent := Std.I64.ofIntCore e ⟨hlo, hhi⟩
    refine ⟨⟨words, exponent, decide (c < 0)⟩, ?_⟩
    change value ⟨words, exponent, decide (c < 0)⟩ = q
    rw [← value_eq, ← hq]
    unfold ExactDecimalArithmeticSpec.exactValue
    change ExactDecimalArithmeticSpec.decimalValue (if decide (c < 0) then -(ExactDecimalArithmeticSpec.coefficientValue words : ℤ)
      else ExactDecimalArithmeticSpec.coefficientValue words) exponent.val = ExactDecimalArithmeticSpec.decimalValue c e
    rw [hwords, Std.I64.ofInt_val_eq]
    by_cases h : c < 0
    · simp [h, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]
    · simp [h, Int.natAbs_of_nonneg (Int.le_of_not_gt h)]
  · rintro ⟨d, hd⟩
    let m := ExactDecimalArithmeticSpec.coefficientValue d.coefficient
    let c : ℤ := if d.negative then -(m : ℤ) else m
    have hc : c.natAbs = m := by
      cases h : d.negative <;> simp [c, h]
    refine ⟨c, d.exponent.val, ?_, BitVec.le_toInt d.exponent.bv, BitVec.toInt_lt, ?_⟩
    · rw [hc]
      have h := foldr_lt d.coefficient.val
      rw [d.coefficient.property] at h
      exact h
    · exact (value_eq d).trans hd

private theorem requiredValue_eq (op : Operation) (a b : Decimal) :
    ExactDecimalArithmeticSpec.requiredValue op a b = exactValue op (value a) (value b) := by
  cases op <;> simp only [ExactDecimalArithmeticSpec.requiredValue, exactValue, value_eq]

private theorem allowedResult_iff (q : ℚ) (r : ExactDecimalArithmeticSpec.ArithmeticResult) :
    ExactDecimalArithmeticSpec.AllowedResult q r ↔ match r with
      | .Ok d => value d = q
      | .Err .Unrepresentable => ¬ Storable q := by
  cases r with
  | Ok d => simp only [ExactDecimalArithmeticSpec.AllowedResult, value_eq]
  | Err err => cases err; simp only [ExactDecimalArithmeticSpec.AllowedResult, fitsStorage_iff]

theorem target_iff :
    ∀ kernel : ExactDecimalArithmeticSpec.Kernel, ExactDecimalArithmeticSpec.Target kernel ↔ ExactDecimalArithmeticSpecIndependent.target (independentKernel kernel) := by
  intro kernel
  rw [independentKernel_eq]
  simp only [ExactDecimalArithmeticSpec.Target, ExactDecimalArithmeticSpecIndependent.target, requiredValue_eq, allowedResult_iff]
  rfl

private theorem success_contract {kernel : ExactDecimalArithmeticSpec.Kernel} (h : ExactDecimalArithmeticSpecIndependent.target kernel)
    (op : Operation) (a b : Decimal) :
    let q := exactValue op (value a) (value b)
    ((∃ d, kernel op a b = .ok (.Ok d)) ↔ Storable q) ∧
      (∀ d, kernel op a b = .ok (.Ok d) → value d = q) := by
  obtain ⟨r, hr, valid⟩ := h op a b
  dsimp only
  rw [hr]
  cases r with
  | Ok stored =>
    refine ⟨⟨fun _ => ⟨stored, valid⟩, fun _ => ⟨stored, rfl⟩⟩, ?_⟩
    intro d hd
    cases Result.ok_injective hd
    exact valid
  | Err err =>
    cases err
    refine ⟨⟨?_, fun hs => False.elim (valid hs)⟩, ?_⟩
    · rintro ⟨d, hd⟩
      cases Result.ok_injective hd
    · intro d hd
      cases Result.ok_injective hd

theorem equivalent_inputs :
    ∀ (kernel : ExactDecimalArithmeticSpec.Kernel), ExactDecimalArithmeticSpecIndependent.target (independentKernel kernel) →
      ∀ op a a' b b', value a = value a' →
        value b = value b' →
        ((∃ d, kernel op a b = .ok (.Ok d)) ↔ (∃ d', kernel op a' b' = .ok (.Ok d'))) ∧
        (∀ d d', kernel op a b = .ok (.Ok d) → kernel op a' b' = .ok (.Ok d') →
          value d = value d') := by
  intro kernel h op a a' b b' ha hb
  rw [independentKernel_eq] at h
  obtain ⟨hs, hv⟩ := success_contract h op a b
  obtain ⟨hs', hv'⟩ := success_contract h op a' b'
  rw [ha, hb] at hs hv
  exact ⟨hs.trans hs'.symm, fun d d' hd hd' => (hv d hd).trans (hv' d' hd').symm⟩

end Feelite.ExactDecimalArithmeticSpecEquivalence
