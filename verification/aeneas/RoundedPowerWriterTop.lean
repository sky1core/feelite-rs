import PowerWriterProbe
import RoundedPowerDigitWriter

namespace Feelite.RoundedPowerWriterTop

open Aeneas Aeneas.Std Result ControlFlow
open PowerWriter.feelite_decnum.fixed_decimal_coefficient
open Feelite.RoundedPowerDigitWriter (topDigits)

abbrev Buffer := Array U8 78#usize

def ascii (ds : List Nat) : List Nat := ds.reverse.map (48 + ·)

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem ascii_head (n : Nat) :
    ascii (topDigits n) =
      (if n / 10 = 0 then [] else ascii (topDigits (n / 10))) ++ [48 + n % 10] := by
  rw [topDigits]
  unfold ascii
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  split <;> rfl

private theorem loop_unfold (out : Buffer) (first : Usize) (top : U64) :
    coefficient_into_decimal_loop out first top =
      Std.bind (coefficient_into_decimal_loop.body out first top) (fun r =>
        match r with
        | .done result => .ok result
        | .cont (next, i, q) => coefficient_into_decimal_loop next i q) := by
  conv => lhs; unfold coefficient_into_decimal_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with (⟨a,b,c⟩|v) <;> rfl

theorem top_ascii_correct (out : Buffer) (first : Usize) (top : U64)
    (hspace : (topDigits top.val).length ≤ first.val) (hfirst : first.val ≤ 78) :
    ∃ cursor updated,
      coefficient_into_decimal_loop out first top = .ok (cursor, updated) ∧
      cursor.val + (topDigits top.val).length = first.val ∧
      updated.val.take cursor.val = out.val.take cursor.val ∧
      (updated.val.drop cursor.val).map (·.val) =
        ascii (topDigits top.val) ++ (out.val.drop first.val).map (·.val) := by
  have hlen : 0 < (topDigits top.val).length := by rw [topDigits]; simp
  obtain ⟨i, hi, hival, _⟩ := checked
    (Usize.sub_spec (x := first) (y := 1#usize) (by scalar_tac))
  obtain ⟨r, hr, hrv⟩ := checked (U64.rem_spec (x := top) (y := 10#u64) (by decide))
  obtain ⟨q, hq, hqv⟩ := checked (U64.div_spec (x := top) (y := 10#u64) (by decide))
  change i.val = first.val - 1 at hival
  change r.val = top.val % 10 at hrv
  change q.val = top.val / 10 at hqv
  let b := UScalar.cast .U8 r
  have hb : b.val = r.val := by
    unfold b
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    change r.val < 256
    omega
  obtain ⟨c, hc, hcv⟩ := checked
    (U8.add_spec (x := 48#u8) (y := b) (by scalar_tac))
  change c.val = 48 + b.val at hcv
  have hiBound : i.val < out.val.length := by
    rw [out.property]
    change i.val < 78
    omega
  rw [loop_unfold]
  simp only [coefficient_into_decimal_loop.body, hi, hr, hq, Std.bind_ok, Std.lift]
  dsimp only [b] at hc
  simp only [Std.bind_assoc, hc, Std.bind_ok]
  have hbound : i.val < out.length := by scalar_tac
  obtain ⟨⟨_, back⟩, hset, _, hback⟩ := checked (Array.index_mut_usize_spec out i hbound)
  simp only [hset, Std.bind_ok, hback]
  let a := out.set i c
  have harray : a.val = out.val.take i.val ++ c :: out.val.drop first.val := by
    unfold a
    rw [Array.set_val_eq, List.set_eq_take_append_cons_drop, ite_eq_left hiBound]
    rw [show i.val + 1 = first.val by omega]
  have htake : (out.val.take i.val).length = i.val := by
    rw [List.length_take, out.property]
    change min i.val 78 = i.val
    omega
  have haTake : a.val.take i.val = out.val.take i.val := by
    rw [harray]
    simpa only [htake] using (List.take_left (l₁ := out.val.take i.val) (l₂ := c :: out.val.drop first.val))
  have haDrop : a.val.drop i.val = c :: out.val.drop first.val := by
    rw [harray]
    simpa only [htake] using (List.drop_left (l₁ := out.val.take i.val) (l₂ := c :: out.val.drop first.val))
  by_cases hz : q = 0#u64
  · have ht : top.val / 10 = 0 := by simpa [hz] using hqv.symm
    have hh : (topDigits top.val).length = 1 := by rw [topDigits]; simp [ht]
    simp only [hz, ite_true]
    change ∃ k u, Std.bind (ok (done (i, a)) : Result
      (ControlFlow (Buffer × Usize × U64) (Usize × Buffer)))
      (fun r => match r with
        | .done result => ok result
        | .cont (w, i, q) => coefficient_into_decimal_loop w i q) = .ok (k, u) ∧ _
    rw [Std.bind_ok]
    refine ⟨i, a, rfl, by omega, haTake, ?_⟩
    rw [haDrop, List.map_cons, ascii_head]
    simp [ht, hcv, hb, hrv]
  · have ht : top.val / 10 ≠ 0 := by
      intro eq
      apply hz
      exact UScalar.eq_of_val_eq (by simpa [eq] using hqv)
    have hh : (topDigits top.val).length = (topDigits q.val).length + 1 := by
      rw [topDigits]
      simp [ht, hqv]
    have hrel : q.val < top.val := by omega
    simp only [hz, ite_false]
    change ∃ k u, Std.bind (ok (cont (a, i, q)) : Result
      (ControlFlow (Buffer × Usize × U64) (Usize × Buffer)))
      (fun r => match r with
        | .done result => ok result
        | .cont (w, i, q) => coefficient_into_decimal_loop w i q) = .ok (k, u) ∧ _
    rw [Std.bind_ok]
    obtain ⟨j, u, hu, hj, hpre, hsuf⟩ := top_ascii_correct a i q (by omega) (by omega)
    change ∃ k v, coefficient_into_decimal_loop a i q = .ok (k,v) ∧ _
    refine ⟨j, u, hu, by omega, ?_, ?_⟩
    · have hji : j.val ≤ i.val := by omega
      rw [hpre]
      have hsame := congrArg (List.take j.val) haTake
      simpa only [List.take_take, Nat.min_eq_left hji] using hsame
    · rw [hsuf, haDrop, List.map_cons, ascii_head top.val]
      simp [ht, hqv, hcv, hb, hrv]
termination_by top.val
decreasing_by exact hrel

#print axioms top_ascii_correct

end Feelite.RoundedPowerWriterTop
