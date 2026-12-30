import FindProbe

open Aeneas Aeneas.Std Result ControlFlow

namespace Feelite.OrderedName
open HostLookup

abbrev Search := core.result.Result Usize Usize

private def inv (count slot : Usize) (p : Usize × Usize) : Prop :=
  p.1.val ≤ slot.val ∧ slot.val < p.2.val ∧ p.2.val ≤ count.val

private def width (p : Usize × Usize) : Nat := p.2.val - p.1.val

private theorem atOk {α : Type _} {m : Aeneas.Std.Result α} {a : α}
    (h : WP.spec m (fun b => b = a)) : m = .ok a := by
  cases m using Aeneas.Std.Result.cases with
  | ret b => exact congrArg Aeneas.Std.Result.ok ((WP.spec_ok b).mp h)
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem find_ordered_name_loop_hit {T0 : Type _}
    (fn : core.ops.function.Fn T0 Usize Ordering) (state : T0)
    (count slot left right : Usize)
    (hleft : left.val ≤ slot.val) (hright : slot.val < right.val)
    (hcount : right.val ≤ count.val)
    (hcall : ∀ mid : Usize, mid.val < count.val →
      fn.call state mid = .ok (compare mid.val slot.val)) :
    «syntax».parser.find_ordered_name_loop fn state left right = .ok (.Ok slot) := by
  apply atOk
  unfold «syntax».parser.find_ordered_name_loop
  refine loop.spec_decr_nat width (inv count slot) (fun out : Search => out = .Ok slot)
    _ (left, right) ?_ ⟨hleft, hright, hcount⟩
  rintro ⟨lo, hi⟩ ⟨hlo, hslot, hhi⟩
  dsimp only at hlo hslot hhi
  have hlt : lo.val < hi.val := by omega
  have hlt' : lo < hi := hlt
  have hmax : hi.val ≤ Usize.max := by
    have hb := UScalar.hBounds hi
    rw [← UScalar.max_USize_eq, UScalar.max]
    omega
  unfold «syntax».parser.find_ordered_name_loop.body
  simp only [ite_eq_left hlt']
  apply WP.spec_bind (Usize.sub_spec (x := hi) (y := lo) (Nat.le_of_lt hlt))
  rintro gap ⟨hgap, _⟩
  have two : (2#usize : Usize).val = 2 := by simp
  apply WP.spec_bind (Usize.div_spec gap (y := 2#usize) (by simp [two]))
  intro half hhalf
  change half.val = gap.val / (2#usize : Usize).val at hhalf
  rw [two, hgap] at hhalf
  have midBefore : lo.val + half.val < hi.val := by omega
  apply WP.spec_bind (Usize.add_spec (x := lo) (y := half) (by omega))
  intro mid hmid
  change mid.val = lo.val + half.val at hmid
  have midLo : lo.val ≤ mid.val := by omega
  have midHi : mid.val < hi.val := by omega
  rw [hcall mid (by omega), Aeneas.Std.bind_ok]
  cases hc : compare mid.val slot.val with
  | lt =>
    have hms := Nat.compare_eq_lt.mp hc
    have one : (1#usize : Usize).val = 1 := by simp
    apply WP.spec_bind (Usize.add_spec (x := mid) (y := 1#usize) (by rw [one]; omega))
    intro newLo hn
    change newLo.val = mid.val + (1#usize : Usize).val at hn
    rw [one] at hn
    simp only [WP.spec_ok, inv, width]
    refine ⟨⟨?_, hslot, hhi⟩, ?_⟩ <;> omega
  | eq =>
    have hm : mid = slot := UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp hc)
    simp only [WP.spec_ok, hm]
  | gt =>
    have hsm := Nat.compare_eq_gt.mp hc
    simp only [WP.spec_ok, inv, width]
    refine ⟨⟨hlo, hsm, ?_⟩, ?_⟩ <;> omega

theorem find_ordered_name_hit {T0 : Type _}
    (fn : core.ops.function.Fn T0 Usize Ordering) (state : T0) (count slot : Usize)
    (valid : slot.val < count.val)
    (hcall : ∀ mid : Usize, mid.val < count.val →
      fn.call state mid = .ok (compare mid.val slot.val)) :
    «syntax».parser.find_ordered_name fn count state = .ok (.Ok slot) := by
  unfold «syntax».parser.find_ordered_name
  exact find_ordered_name_loop_hit fn state count slot 0#usize count
    (by simp)
    valid (Nat.le_refl _) hcall

end Feelite.OrderedName
