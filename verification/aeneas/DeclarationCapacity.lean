import InputRow
import PrepareInputProbe

namespace Feelite.PrepareInput

open Aeneas Aeneas.Std Result
open PrepareInputExtract PrepareInputExtract.environment

noncomputable section

private theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem byte_limit :
    ∃ limit : Usize, limits.MAX_HOST_BYTES = .ok limit ∧ limit.val ≤ U32.max := by
  obtain ⟨limit, run, value, _⟩ := checked (Usize.ShiftLeft_IScalar_spec 1#usize 20#i32
    (by decide) (by
      change (20 : Int) < (System.Platform.numBits : Int)
      have := System.Platform.numBits_eq
      omega))
  unfold limits.MAX_HOST_BYTES
  change limit.val = (1 * (2 : Nat)^20) % Usize.size at value
  exact ⟨limit, run, value.le.trans ((Nat.mod_le _ _).trans (by scalar_tac))⟩

theorem declaration_charge {limit before len cost overhead after : Usize}
    (bytes : limits.MAX_HOST_BYTES = .ok limit) (room : before.val ≤ limit.val)
    (extra : (1#usize + cost : Result Usize) = .ok overhead)
    (run : check_binding_size before len overhead = .ok (.Ok (), after)) :
    before.val + 1 ≤ after.val ∧ after.val ≤ limit.val := by
  obtain ⟨remaining, sub, rem, _⟩ := checked (Usize.sub_spec (x := limit) (y := before) room)
  simp only [check_binding_size, bytes, Std.bind_ok, sub] at run
  split at run
  · have bad := congrArg Prod.fst (Result.ok_injective run)
    cases bad
  rename_i lenFits
  change ¬ remaining.val < len.val at lenFits
  obtain ⟨left, subLen, hl, _⟩ :=
    checked (Usize.sub_spec (x := remaining) (y := len) (by omega))
  simp only [subLen, Std.bind_ok] at run
  split at run
  · have bad := congrArg Prod.fst (Result.ok_injective run)
    cases bad
  rename_i costFits
  change ¬ left.val < overhead.val at costFits
  have cap : limit.val ≤ Usize.max := by scalar_tac
  obtain ⟨total, add, sum⟩ := checked (Usize.add_spec (x := len) (y := overhead) (by omega))
  obtain ⟨used, addTotal, result⟩ :=
    checked (Usize.add_spec (x := before) (y := total) (by omega))
  simp only [add, addTotal, Std.bind_ok] at run
  have same := congrArg Prod.snd (Result.ok_injective run)
  change used = after at same
  rw [← same]
  have charge := UScalar.add_equiv 1#usize cost
  rw [extra] at charge
  have positive : 1 ≤ overhead.val := by
    have value := charge.2.1
    scalar_tac
  constructor <;> omega

inductive DeclarationEnumeration {Name : Type} : List Name → Usize → Prop where
  | empty : DeclarationEnumeration [] 0#usize
  | insert {names : List Name} {before len cost overhead after : Usize} {key : Name}
      (trace : DeclarationEnumeration names before)
      (extra : (1#usize + cost : Result Usize) = .ok overhead)
      (run : check_binding_size before len overhead = .ok (.Ok (), after)) :
      DeclarationEnumeration (key :: names) after

private theorem enumeration_bound {Name : Type} {names : List Name} {used limit : Usize}
    (bytes : limits.MAX_HOST_BYTES = .ok limit) (run : DeclarationEnumeration names used) :
    names.length ≤ used.val ∧ used.val ≤ limit.val := by
  induction run with
  | empty => simp
  | insert _ extra step ih =>
    obtain ⟨growth, room⟩ := declaration_charge bytes ih.2 extra step
    exact ⟨by simp only [List.length_cons]; omega, room⟩

theorem constructed_names_fit {env : Environment} (ctx : Lookup env)
    {names : List (alloc.rcs.arc.Arc Str)} {used : Usize}
    (enumerated : DeclarationEnumeration names used)
    (packed : ctx.names.val.Perm names) :
    ctx.names.val.length ≤ U32.max := by
  obtain ⟨limit, bytes, fits⟩ := byte_limit
  obtain ⟨count, room⟩ := enumeration_bound bytes enumerated
  rw [packed.length_eq]
  exact count.trans (room.trans fits)

end
end Feelite.PrepareInput

#print axioms Feelite.PrepareInput.declaration_charge
#print axioms Feelite.PrepareInput.constructed_names_fit
