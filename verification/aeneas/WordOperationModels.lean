import DivisionCorePremises
import Mathlib.Data.Finset.Max

namespace Feelite.DecimalNormalization
open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises

def powersDividing (w : U64) : Finset Nat :=
  (Finset.range 65).filter (fun k => 2 ^ k ∣ w.val)

theorem powersNonempty (w : U64) : (powersDividing w).Nonempty :=
  ⟨0, by simp [powersDividing]⟩

def trailingNat (w : U64) : Nat := (powersDividing w).max' (powersNonempty w)

theorem trailing_mem (w : U64) : trailingNat w ≤ 64 ∧ 2 ^ trailingNat w ∣ w.val := by
  have h := Finset.max'_mem _ (powersNonempty w)
  simpa [powersDividing, trailingNat, Nat.lt_succ_iff] using h

def trailingModel (w : U64) : U32 :=
  U32.ofNatCore (trailingNat w) (by have h := (trailing_mem w).1; scalar_tac)

theorem trailing_correct (w : U64) : (trailingModel w).val ≤ 64 ∧
    ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ (trailingModel w).val := by
  simp only [trailingModel]
  refine ⟨(trailing_mem w).1, ?_⟩
  intro k hk
  constructor
  · intro hd
    have h : k ∈ powersDividing w := by simp [powersDividing, Nat.lt_succ_iff, hk, hd]
    exact Finset.le_max' _ _ h
  · intro he
    exact dvd_trans (pow_dvd_pow (2 : Nat) he) (trailing_mem w).2

def quotient (w : Slice U64) (d : U64) : Slice U64 :=
  Slice.from (encodeWords w.val.length (wordsValue w.val / d.val))
    (by simpa only [encodeWords_length] using w.property)

def remainder (w : Slice U64) (d : U64) (hd : 0 < d.val) : U64 :=
  U64.ofNatCore (wordsValue w.val % d.val) ((Nat.mod_lt _ hd).trans (U64.lt_succ_max d))

def writeQuotient (w q : Slice U64) (h : q.val.length ≤ w.val.length) : Slice U64 :=
  Slice.from (q.val ++ w.val.drop q.val.length) (by
    rw [List.length_append, List.length_drop]
    exact (Nat.add_sub_of_le h).trans_le w.property)

theorem quotientLen (w : Slice U64) (d : U64) : (quotient w d).val.length = w.val.length := by
  simp [quotient, encodeWords_length]

theorem quotientValue (w : Slice U64) (d : U64) :
    wordsValue (quotient w d).val = wordsValue w.val / d.val := by
  simp only [quotient, Slice.from_val]
  exact wordsValue_encode _ _ ((Nat.div_le_self ..).trans_lt (wordsValue_lt w.val))

def divInPlace (w : Slice U64) (d : U64) : Result (U64 × Slice U64) :=
  if hd : 0 < d.val then .ok (remainder w d hd, quotient w d)
  else .fail .divisionByZero

def divSeparate (w : Slice U64) (d : U64) (out : Slice U64) : Result (U64 × Slice U64) :=
  if hd : 0 < d.val then
    if h : (quotient w d).val.length ≤ out.val.length then
      .ok (remainder w d hd, writeQuotient out (quotient w d) h)
    else .fail .assertionFailure
  else .fail .divisionByZero

theorem div_relation (w : Slice U64) (d : U64) (h : 0 < d.val) :
    wordsValue w.val = wordsValue (quotient w d).val * d.val + (remainder w d h).val ∧
    (remainder w d h).val < d.val := by
  rw [quotientValue]
  simp only [remainder]
  constructor
  · rw [Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_add_div ..).symm
  · exact Nat.mod_lt _ h

theorem decimal_pos {d : U64} (decimal : ∃ k : Nat, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k) :
    0 < d.val := by
  obtain ⟨k, _, _, power⟩ := decimal
  rw [power]
  exact pow_pos (by decide) _

theorem divInPlace_correct (w : Slice U64) (d : U64) (pos : 0 < d.val) :
    ∃ r q, divInPlace w d = .ok (r, q) ∧ q.val.length = w.val.length ∧
      wordsValue w.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val :=
  ⟨remainder w d pos, quotient w d, by simp [divInPlace, pos], quotientLen w d,
    div_relation w d pos⟩

theorem divSeparate_correct (w out : Slice U64) (d : U64) (pos : 0 < d.val)
    (room : w.val.length ≤ out.val.length) :
    ∃ r written, divSeparate w d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧
      wordsValue w.val = wordsValue (written.val.take w.val.length) * d.val + r.val ∧
      r.val < d.val := by
  have len := quotientLen w d
  have fits : (quotient w d).val.length ≤ out.val.length := len ▸ room
  refine ⟨remainder w d pos, writeQuotient out (quotient w d) fits, ?_, ?_, ?_⟩
  · simp [divSeparate, pos, fits]
  · simp only [writeQuotient, Slice.from_val]
    rw [List.length_append, List.length_drop, Nat.add_sub_of_le fits]
  · have written : (writeQuotient out (quotient w d) fits).val.take w.val.length =
        (quotient w d).val := by
      simp only [writeQuotient, Slice.from_val]
      rw [← len]
      exact List.take_left
    rw [written]
    exact div_relation w d pos

end Feelite.DecimalNormalization
