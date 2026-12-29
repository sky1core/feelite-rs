import NumberInputs
import NumberConstructionFinalStatementTypes
import DecimalTextRenderingChecks

namespace Feelite.NumberConstructionChecks

open Aeneas.Std
open RestatementView (stored withSlots ValidSlots)
open PublicClassificationSpecIndependent NumberConstructionSpec
open feelite.number (Number WideSlots)
open feelite.number.literal (DecimalDigits)

private theorem single_value {q r : ℚ} {action : Build}
    (a : Stores q action) (b : Stores r action) : q = r := by
  obtain ⟨n, hn, hv, _⟩ := a
  obtain ⟨m, hm, hw, _⟩ := b
  rw [Result.ok_injective (hn.symm.trans hm)] at hv
  exact hv.symm.trans hw

theorem integers_reject_constant (a : Build) (u : U64 → Build) :
    ¬ Integers (fun _ => a) u := by
  intro h
  have he := single_value (h.1 (-1)#i64) (h.1 1#i64)
  exact (by decide +kernel : ((-1)#i64.val : ℚ) ≠ (1#i64.val : ℚ)) he

theorem integers_reject_unsigned_failure (i : I64 → Build) :
    ¬ Integers i (fun _ => .fail .integerOverflow) := by
  intro h
  obtain ⟨_, impossible, _⟩ := h.2 0#u64
  exact fail_not_ok impossible

private def unitDecimal (e : I64) (neg : Bool) : Decimal :=
  ⟨Aeneas.Std.Array.from [1#u64, 0#u64, 0#u64, 0#u64] rfl, e, neg⟩

private def emptySlots : WideSlots :=
  ⟨Array.repeat 8#usize none, 0#usize⟩

private theorem emptySlotsValid : ValidSlots emptySlots := by change 0 < 8; decide

private def observed (d : Decimal) (classification : RestatementView.Classification) : Number :=
  .Wide ⟨⟨d, classification⟩⟩

theorem fixed_rejects_unchecked_classification :
    ¬ Fixed (fun slots c e sign => .ok (observed ⟨c, e, sign⟩ (.Ok ()), slots)) := by
  intro h
  obtain ⟨_, _, hn, _, _, ha⟩ := h emptySlots (unitDecimal 38#i64 false) emptySlotsValid
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
  have hq : signedValue (unitDecimal 38#i64 false) = (10 : ℚ) ^ (38 : Int) := by decide +kernel
  change Publishable _ at ha
  rw [hq] at ha
  rcases ha with hz | ⟨⟨_, lt⟩, _⟩
  · exact ten_zpow_ne _ hz
  · exact (not_lt_of_ge (le_abs_self _)) lt

private theorem unit_public (neg : Bool) : Publishable (signedValue (unitDecimal 0#i64 neg)) := by
  have hp : Publishable (1 : ℚ) := by simpa using NumberInputs.small 1 (by decide)
  cases neg
  · rwa [show signedValue (unitDecimal 0#i64 false) = 1 by decide +kernel]
  · rwa [show signedValue (unitDecimal 0#i64 true) = -1 by decide +kernel, publishable_neg]

theorem parsed_requires_sign (f : U128 → I32 → Build) :
    ¬ Parsed (fun c e _ => f c e) := by
  intro h
  have pos : Publishable (parsedValue 1#u128 0#i32 false) := unit_public false
  have neg : Publishable (parsedValue 1#u128 0#i32 true) := unit_public true
  have he := single_value (h 1#u128 0#i32 false pos) (h 1#u128 0#i32 true neg)
  exact (by decide +kernel : parsedValue 1#u128 0#i32 false ≠
    parsedValue 1#u128 0#i32 true) he

private def pair (a b : U8) : DecimalDigits :=
  ⟨Aeneas.Std.Array.from (a :: b :: List.replicate 36 255#u8) rfl, 2#usize, (-1)#i32, true⟩

private theorem paired {a b : U8} (ha : a.val < 10) (hb : b.val < 10) :
    DecimalPrefix (pair a b) ∧ Publishable (literalValue (pair a b)) := by
  have hd : DecimalPrefix (pair a b) := by
    change (2#usize).val ≤ 38 ∧ ∀ c ∈ [a.val, b.val], c < 10
    exact ⟨by decide, by simp [ha, hb]⟩
  exact ⟨hd, NumberInputs.literalBounds _ hd (Or.inr (by
    change (-38 : Int) ≤ -1 ∧ (2 : Int) + -1 ≤ 38
    decide))⟩

theorem literal_requires_order (convert : DecimalDigits → Build) (h : Literal convert) :
    convert (pair 1#u8 2#u8) ≠ convert (pair 2#u8 1#u8) := by
  intro e
  obtain ⟨h12, hp12⟩ := paired (a := 1#u8) (b := 2#u8) (by decide) (by decide)
  obtain ⟨h21, hp21⟩ := paired (a := 2#u8) (b := 1#u8) (by decide) (by decide)
  have h1 := h _ h12 hp12
  rw [e] at h1
  have he := single_value h1 (h _ h21 hp21)
  rw [show literalValue (pair 1#u8 2#u8) = -12 / 10 by decide +kernel,
    show literalValue (pair 2#u8 1#u8) = -21 / 10 by decide +kernel] at he
  norm_num at he

theorem signs_reject_identity :
    (¬ Unary (fun slots n => .ok (n, slots)) (fun q => -q)) ∧
    (¬ Unary (fun slots n => .ok (n, slots)) (fun q => |q|)) := by
  constructor
  · intro h
    obtain ⟨_, _, hn, _, hv, _⟩ := h emptySlots (observed (unitDecimal 0#i64 false) (.Ok ())) emptySlotsValid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
    exact (by decide +kernel : signedValue (unitDecimal 0#i64 false) ≠
      -signedValue (unitDecimal 0#i64 false)) hv
  · intro h
    obtain ⟨_, _, hn, _, hv, _⟩ := h emptySlots (observed (unitDecimal 0#i64 true) (.Ok ())) emptySlotsValid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
    exact (by decide +kernel : signedValue (unitDecimal 0#i64 true) ≠
      |signedValue (unitDecimal 0#i64 true)|) hv

theorem unary_rejects_false_overflow :
    ¬ Unary (fun slots n => .ok (observed (stored n).1 (.Err .Overflow), slots)) (fun q => |q|) := by
  intro h
  obtain ⟨_, _, hr, _, _, hd⟩ := h emptySlots
    (observed (unitDecimal 0#i64 false) (.Ok ())) emptySlotsValid
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
  have hp := unit_public false
  have bad := hd hp
  change ¬ Publishable |signedValue (unitDecimal 0#i64 false)| at bad
  rw [show signedValue (unitDecimal 0#i64 false) = 1 by decide +kernel] at bad hp
  exact bad (by simpa only [abs_one] using hp)

open NumberConstructionFinalStatementTypes

theorem output_requires_zero (i u f p l n a render)
    (h : PrintPaths i u f p l n a render) :
    ∃ value, u 0#u64 = .ok value ∧ render value = .ok (.Ok "0") := by
  obtain ⟨v, hv, _, r, hr, h0⟩ := h.2.1 0#u64
  change DecimalTextRenderingFinalStatementTypes.published 0 r at h0
  have hz : r = .Ok "0" := (DecimalTextRenderingChecks.allowedText_zero r).mp h0
  exact ⟨v, hv, hz ▸ hr⟩

#print axioms integers_reject_constant
#print axioms integers_reject_unsigned_failure
#print axioms fixed_rejects_unchecked_classification
#print axioms parsed_requires_sign
#print axioms literal_requires_order
#print axioms signs_reject_identity
#print axioms unary_rejects_false_overflow
#print axioms output_requires_zero

end Feelite.NumberConstructionChecks
