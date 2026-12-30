import TranscendentalIntervalBasic
import DecimalPadding

namespace Feelite.RoundedIntervalStore

open Aeneas Aeneas.Std
open DivisionCorePremises (capacity radix wordsValue)
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionProof (checked is_zero_correct words_cons)
open TranscendentalIntervalKernelSpec (V)
open DecimalPadding (RemovesZeros)
open feelite_decnum feelite_decnum.fixed_exp_log

private theorem four_prefix {N : Usize} (w : Array U64 N) (hwidth : 4 ≤ N.val) :
    ∃ (a b c d : U64) (tail : List U64), w.val = a :: b :: c :: d :: tail := by
  have hl : w.val.length = N.val := w.property
  have h : 4 ≤ w.val.length := by omega
  generalize w.val = xs at h
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ := xs
  all_goals simp_all

/-- The stored decimal of a value that fits four words. -/
theorem stored_correct {N : Usize} (w : Array U64 N) (s : I32) (negative : Bool)
    (hwidth : 4 ≤ N.val) (hfit : V w < capacity) :
    ∃ y, store_rounded_interval w s negative = .ok y ∧
      coefficientValue y.coefficient = V w ∧
      y.exponent.val = (if V w = 0 then 0 else -s.val) ∧
      y.negative = (decide (V w ≠ 0) && negative) := by
  obtain ⟨a, b, c, d, tail, hw⟩ := four_prefix w hwidth
  have hV : V w = wordsValue (a :: b :: c :: d :: tail) := by rw [V, hw]
  let top : Uint256 := Array.make 4#usize [a, b, c, d]
  have htop : coefficientValue top = V w := by
    have hlt := hfit
    rw [hV] at hlt ⊢
    simp only [words_cons, radix, capacity] at hlt ⊢
    change a.val + 2 ^ 64 * (b.val + 2 ^ 64 * (c.val + 2 ^ 64 * (d.val + 2 ^ 64 * 0))) = _
    omega
  unfold store_rounded_interval
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hw,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.lift, Std.bind_ok]
  change ∃ y, Std.bind (Uint256.is_zero top) _ = .ok y ∧ _
  rw [is_zero_correct, Std.bind_ok, htop]
  by_cases hz : V w = 0
  · simp only [hz, decide_true, ite_true, Std.bind_ok]
    exact ⟨_, rfl, by simpa [hz] using htop, rfl, by simp⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    let wide := core.convert.num.FromI64I32.from s
    have hwide : wide.val = s.val := core.convert.num.FromI64I32.from_val_eq s
    have safe : wide.val ≠ IScalar.min .I64 := by scalar_tac
    obtain ⟨n, hn, hnv⟩ := checked (IScalar.neg_step wide safe)
    change n.val = -wide.val at hnv
    change ∃ y, Std.bind (IScalar.neg wide) _ = .ok y ∧ _
    rw [hn, Std.bind_ok]
    refine ⟨_, rfl, htop, ?_, by simp [hz]⟩
    rw [hnv, hwide]

theorem stored_value (x : FixedExactDecimal) (tick : ℕ) (scale : I32) (negative : Bool)
    (coeff : coefficientValue x.coefficient = tick)
    (exponent : x.exponent.val = (if tick = 0 then 0 else -scale.val))
    (sign : x.negative = (decide (tick ≠ 0) && negative)) :
    exactValue x = decimalValue (if negative then -(tick : ℤ) else (tick : ℤ)) (-scale.val) := by
  rw [exactValue, coeff, exponent, sign]
  by_cases zero : tick = 0
  · simp [zero, DivisionProof.decimalValue_eq]
  · simp [zero]

/-- Contracts assumed for functions whose bodies are not part of the extracted model. -/
structure Premises : Prop where
  padding : RemovesZeros coefficientValue decimal_factors.Uint256.remove_decimal_padding
  absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : ℤ)
theorem padding_correct (p : Premises) (y : FixedExactDecimal)
    (hlo : -38 ≤ y.exponent.val)
    (hhi : y.exponent.val ≤ 0) :
    ∃ (m : Uint256) (r : ℕ) (e : I64),
      fixed_exact.normalized.FixedExactDecimal.without_padding y = .ok ⟨m, e, y.negative⟩ ∧
      coefficientValue y.coefficient = coefficientValue m * 10 ^ r ∧
      (coefficientValue y.coefficient ≠ 0 → coefficientValue m % 10 ≠ 0) ∧ e.val = y.exponent.val + r ∧ r ≤ 77 := by
  unfold fixed_exact.normalized.FixedExactDecimal.without_padding
  let ceiling := core.num.I64.MAX
  obtain ⟨gap, hdiff, hgap⟩ := p.absDiff ceiling y.exponent
  obtain ⟨q, removed, hremove, _, hr77, hvalue, _, hmax⟩ :=
    p.padding y.coefficient gap
  obtain ⟨increment, hfrom, hinc⟩ := p.fromU32 removed
  change coefficientValue y.coefficient = coefficientValue q * 10 ^ removed.val at hvalue
  have hceiling : ceiling.val = 9223372036854775807 := by
    simp only [ceiling, core.num.I64.MAX, IScalar.ofInt, IScalar.ofInt_val_eq]
    rfl
  have hgapv : (gap.val : ℤ) = ceiling.val - y.exponent.val := by
    rw [hgap]
    exact Int.natAbs_of_nonneg (by omega)
  have hmod : coefficientValue y.coefficient ≠ 0 → coefficientValue q % 10 ≠ 0 :=
    fun nonzero => hmax nonzero (by omega)
  obtain ⟨e, hadd, hev⟩ := checked (I64.add_spec (x := y.exponent) (y := increment)
    (by scalar_tac) (by scalar_tac))
  rw [hdiff, Std.bind_ok, hremove, Std.bind_ok]
  change ∃ m r e, Std.bind (I64.Insts.CoreConvertFromU32.from removed)
    (fun delta => Std.bind (y.exponent + delta)
      (fun exponent => .ok ({ y with coefficient := q, exponent := exponent } :
        FixedExactDecimal))) = _ ∧ _
  rw [hfrom, Std.bind_ok, hadd, Std.bind_ok]
  exact ⟨q, removed.val, e, rfl, hvalue, hmod, by rw [hev, hinc], hr77⟩

#print axioms stored_correct
#print axioms stored_value
#print axioms padding_correct

end Feelite.RoundedIntervalStore
