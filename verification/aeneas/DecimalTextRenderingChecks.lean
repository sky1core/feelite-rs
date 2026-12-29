import DecimalTextRenderingMath
import DecimalTextRenderingFinalStatementTypes

namespace Feelite.DecimalTextRenderingChecks

open Aeneas.Std
open PublicClassificationSpecIndependent
open DecimalTextRenderingSpec DecimalTextRenderingFinalStatementTypes
open feelite.number (Number)

private theorem normal_ne_zero {q : ℚ} {m t : ℤ} (h : IsNormalForm q m t) : q ≠ 0 := by
  rw [h.2]
  exact mul_ne_zero (by exact_mod_cast (fun hm : m = 0 => h.1 (hm ▸ dvd_zero 10)))
    (ten_zpow_ne t)

theorem plain_zero (codes : List Nat) : Plain 0 codes ↔ codes = [48] := by
  constructor
  · rintro (⟨_, rfl⟩ | ⟨m, t, h, _⟩)
    · rfl
    · exact (normal_ne_zero h rfl).elim
  · exact fun h => Or.inl ⟨rfl, h⟩

private theorem plain_normal {q : ℚ} {m t : ℤ} (h : IsNormalForm q m t)
    (codes : List Nat) : Plain q codes ↔ codes = normalCodes m t := by
  constructor
  · rintro (⟨hq, _⟩ | ⟨m', t', h', hc⟩)
    · exact (normal_ne_zero h hq).elim
    · obtain ⟨rfl, rfl⟩ := normalForm_unique h h'
      exact hc
  · exact fun hc => Or.inr ⟨m, t, h, hc⟩

private theorem publishable_normal {q : ℚ} {m t : ℤ} (h : IsNormalForm q m t) :
    Publishable q ↔ MagnitudeInRange q ∧ m.natAbs < 10 ^ publicDigits ∧
      |q| < (10 : ℚ) ^ (38 : ℤ) ∧ -(publicDigits : ℤ) ≤ t := by
  simp only [Publishable, normal_ne_zero h, false_or, significantExceeds_iff h,
    fractionalExceeds_iff h, integerPartExceeds_iff, not_le, not_lt, neg_le]

private theorem allowedText_canonical {q : ℚ} {codes : List Nat} {s : String}
    (hp : Publishable q) (hplain : ∀ cs, Plain q cs ↔ cs = codes)
    (hs : String.ofList (codes.map Char.ofNat) = s) (result : DecimalText) :
    published q result ↔ result = .Ok s := by
  have length := (DecimalTextRenderingMath.plain_length hp ((hplain codes).mpr rfl)).2
  cases result with
  | Ok text => simp [published, hp, hplain, hs, length]
  | Err err => cases err <;> simp [published, Allowed, hp]

theorem allowedText_zero (result : DecimalText) :
    published 0 result ↔ result = .Ok "0" :=
  allowedText_canonical (Or.inl rfl) plain_zero rfl result

private theorem six_normal : IsNormalForm 6 6 0 := by
  norm_num [IsNormalForm]

private theorem six_publishable : Publishable 6 := by
  rw [publishable_normal six_normal]
  norm_num [MagnitudeInRange, publicDigits]

theorem allowedText_six (result : DecimalText) :
    published 6 result ↔ result = .Ok "6" := by
  have hc : normalCodes 6 0 = [54] := by decide +kernel
  exact allowedText_canonical six_publishable
    (fun cs => by rw [plain_normal six_normal, hc]) rfl result

theorem allowedText_negative_minimum :
    let text := "-0.00000000000000000000000000000000000001"
    text.utf8ByteSize = 41 ∧ ∀ result,
      published (-(10 : ℚ) ^ (-38 : ℤ)) result ↔ result = .Ok text := by
  have hn : IsNormalForm (-(10 : ℚ) ^ (-38 : ℤ)) (-1) (-38) := by
    norm_num [IsNormalForm]
  have hp : Publishable (-(10 : ℚ) ^ (-38 : ℤ)) := by
    rw [publishable_normal hn]
    norm_num [MagnitudeInRange, publicDigits]
  refine ⟨by decide +kernel, fun result => ?_⟩
  exact allowedText_canonical hp (plain_normal hn) (by decide +kernel) result

private theorem allowedText_unpublishable {q : ℚ} (hp : ¬ Publishable q)
    (result : DecimalText) :
    published q result ↔ result = .Err .Overflow ∨
      (result = .Err .Precision ∧ SignificantExceeds q) ∨
      (result = .Err .FractionalPrecision ∧ FractionalExceeds q) := by
  cases result with
  | Ok text => simp [published, hp]
  | Err err => cases err <;> simp [published, Allowed, hp]

theorem allowedText_significant_only :
    let q := 2 - (10 : ℚ) ^ (-38 : ℤ)
    MagnitudeInRange q ∧ ∀ result, published q result ↔
      result = .Err .Overflow ∨ result = .Err .Precision := by
  have hn : IsNormalForm (2 - (10 : ℚ) ^ (-38 : ℤ)) (2 * 10 ^ 38 - 1) (-38) := by
    norm_num [IsNormalForm]
  have hp : ¬ Publishable (2 - (10 : ℚ) ^ (-38 : ℤ)) := by
    rw [publishable_normal hn]
    norm_num [publicDigits]
  refine ⟨by norm_num [MagnitudeInRange], fun result => ?_⟩
  rw [allowedText_unpublishable hp, significantExceeds_iff hn, fractionalExceeds_iff hn]
  norm_num [publicDigits]

theorem allowedText_fractional_only :
    let q := 11 * (10 : ℚ) ^ (-39 : ℤ)
    MagnitudeInRange q ∧ ∀ result, published q result ↔
      result = .Err .Overflow ∨ result = .Err .FractionalPrecision := by
  have hn : IsNormalForm (11 * (10 : ℚ) ^ (-39 : ℤ)) 11 (-39) := by
    norm_num [IsNormalForm]
  have hp : ¬ Publishable (11 * (10 : ℚ) ^ (-39 : ℤ)) := by
    rw [publishable_normal hn]
    norm_num [publicDigits]
  refine ⟨by norm_num [MagnitudeInRange], fun result => ?_⟩
  rw [allowedText_unpublishable hp, significantExceeds_iff hn, fractionalExceeds_iff hn]
  norm_num [publicDigits]

theorem allowedText_success_size {q : ℚ} {text : String}
    (h : published q (.Ok text)) : 1 ≤ text.utf8ByteSize ∧ text.utf8ByteSize ≤ 41 := by
  obtain ⟨hp, codes, hplain, _, rfl⟩ := h
  rw [show (String.ofList (codes.map Char.ofNat)).utf8ByteSize = codes.length from
    DecimalTextRenderingMath.plain_utf8_size hplain]
  exact DecimalTextRenderingMath.plain_length hp hplain

private def decimal (c : Nat) (e : I64) (negative : Bool) : Decimal :=
  let word (shift : Nat) := U64.ofNatCore (c / 2 ^ shift % 2 ^ 64) (Nat.mod_lt _ (by decide))
  ⟨Aeneas.Std.Array.from [word 0, word 64, word 128, word 192] rfl, e, negative⟩

private def paddedSix : Decimal := decimal (6 * 10 ^ 76) (-76)#i64 false

private theorem paddedSix_value : signedValue paddedSix = 6 := by decide +kernel

private theorem zero_value (e : I64) (negative : Bool) :
    signedValue (decimal 0 e negative) = 0 := by
  have hc : coefficientValue (decimal 0 0#i64 false).coefficient = 0 := by decide +kernel
  have hz : coefficientValue (decimal 0 e negative).coefficient = 0 := hc
  simp only [signedValue, exactValue, hz, valueOf, Nat.cast_zero, zero_mul, mul_zero]

private def observed (d : Decimal) : Number := .Wide ⟨⟨d, .Ok ()⟩⟩

private theorem targets_require_text {store : Store} {format : Render} {d : Decimal}
    {q : ℚ} {expected : DecimalText} (hv : signedValue d = q)
    (hp : Publishable q) (hr : ∀ r, published q r ↔ r = expected) :
    (StoredPrinting format → format (observed d) = .ok expected) ∧
    (FullPrinting store format → ∀ slots, RestatementView.ValidSlots slots →
      RestatementView.withSlots (store slots d) (fun n =>
        signedValue (RestatementView.stored n).1 = q ∧
        (RestatementView.stored n).2 = .Ok () ∧ format n = .ok expected)) := by
  constructor
  · intro h
    obtain ⟨result, hf, ha⟩ := h (observed d)
      (by simpa only [observed, RestatementView.stored, Allowed, hv] using hp)
    change published (signedValue d) result at ha
    rw [hv, hr] at ha
    rw [hf, ha]
  · intro h slots valid
    obtain ⟨n, out, hs, validOut, result, hn, hd, hf, ha⟩ := h slots d valid
    rw [hv] at hn hd ha
    exact ⟨n, out, hs, validOut, hn, allowed_publishable _ _ hp hd,
      hf.trans (congrArg Result.ok ((hr _).mp ha))⟩

theorem targets_require_padded_six {store : Store} {format : Render} :
    let expected : DecimalText := .Ok "6"
    (StoredPrinting format → format (observed paddedSix) = .ok expected) ∧
    (FullPrinting store format → ∀ slots, RestatementView.ValidSlots slots →
      RestatementView.withSlots (store slots paddedSix) (fun n =>
        signedValue (RestatementView.stored n).1 = 6 ∧
        (RestatementView.stored n).2 = .Ok () ∧ format n = .ok expected)) :=
  targets_require_text paddedSix_value six_publishable allowedText_six

theorem targets_require_zero_at_any_exponent {store : Store} {format : Render}
    (e : I64) (negative : Bool) :
    let d := decimal 0 e negative
    let expected : DecimalText := .Ok "0"
    (StoredPrinting format → format (observed d) = .ok expected) ∧
    (FullPrinting store format → ∀ slots, RestatementView.ValidSlots slots →
      RestatementView.withSlots (store slots d) (fun n =>
        signedValue (RestatementView.stored n).1 = 0 ∧
        (RestatementView.stored n).2 = .Ok () ∧ format n = .ok expected)) :=
  targets_require_text (zero_value e negative) (Or.inl rfl) allowedText_zero

private def emptySlots : feelite.number.WideSlots :=
  ⟨Array.repeat 8#usize none, 0#usize⟩

private theorem emptySlotsValid : RestatementView.ValidSlots emptySlots := by change 0 < 8; decide

theorem targets_reject_value_independent_formatter (render : Result DecimalText) :
    (¬ StoredPrinting (fun _ => render)) ∧
    (∀ store, ¬ FullPrinting store (fun _ => render)) := by
  have incompatible (h0 : render = .ok (.Ok "0"))
      (h6 : render = .ok (.Ok "6")) : False := by
    have h := Result.ok_injective (h0.symm.trans h6)
    injection h with he
    exact (by decide : ("0" : String) ≠ "6") he
  constructor
  · intro h
    exact incompatible
      ((targets_require_zero_at_any_exponent (store := fun s _ => .ok (observed paddedSix, s))
        0#i64 false).1 h)
      ((targets_require_padded_six (store := fun s _ => .ok (observed paddedSix, s))).1 h)
  · intro store h
    obtain ⟨_, _, _, _, _, _, h0⟩ :=
      (targets_require_zero_at_any_exponent 0#i64 false).2 h emptySlots emptySlotsValid
    obtain ⟨_, _, _, _, _, _, h6⟩ := targets_require_padded_six.2 h emptySlots emptySlotsValid
    exact incompatible h0 h6

theorem targets_reject_failed_format (format : Render)
    (fails : ∀ n text, format n ≠ .ok (.Ok text)) :
    (¬ StoredPrinting format) ∧ (∀ store, ¬ FullPrinting store format) := by
  constructor
  · intro h
    exact fails _ _ ((targets_require_padded_six
      (store := fun s _ => .ok (observed paddedSix, s))).1 h)
  · intro store h
    obtain ⟨_, _, _, _, _, _, printed⟩ := targets_require_padded_six.2 h emptySlots emptySlotsValid
    exact fails _ _ printed

theorem target_rejects_constant_store (result : Result (Number × feelite.number.WideSlots)) (format : Render) :
    ¬ FullPrinting (fun _ _ => result) format := by
  intro h
  obtain ⟨n0, _, hs0, _, hv0, _, _⟩ := (targets_require_zero_at_any_exponent
    (I64.ofIntCore (-(2 ^ 63)) (by decide)) true).2 h emptySlots emptySlotsValid
  obtain ⟨n6, _, hs6, _, hv6, _, _⟩ := targets_require_padded_six.2 h emptySlots emptySlotsValid
  have hn := congrArg Prod.fst (Result.ok_injective (hs0.symm.trans hs6))
  change n0 = n6 at hn
  rw [hn, hv6] at hv0
  norm_num at hv0

#print axioms allowedText_zero
#print axioms allowedText_six
#print axioms allowedText_negative_minimum
#print axioms allowedText_significant_only
#print axioms allowedText_fractional_only
#print axioms allowedText_success_size
#print axioms targets_require_padded_six
#print axioms targets_require_zero_at_any_exponent
#print axioms targets_reject_value_independent_formatter
#print axioms targets_reject_failed_format
#print axioms target_rejects_constant_store

end Feelite.DecimalTextRenderingChecks
