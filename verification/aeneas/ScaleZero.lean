import ScaleBase

namespace Feelite.NumberScale
open Aeneas Aeneas.Std Result
open feelite.feelite_decnum

theorem zero_array_value :
    V (Array.repeat 4#usize (0#u64)).val = 0 := by rfl

private theorem u64_or_zero_iff (a b : U64) :
    (a ||| b) = 0#u64 ↔ a = 0#u64 ∧ b = 0#u64 := by
  simp only [UScalar.eq_equiv_bv_eq]
  exact BitVec.or_eq_zero_iff

theorem is_zero_exact (x : Uint256) :
    Uint256.is_zero x = .ok (decide (V x.val = 0)) := by
  obtain ⟨a,b,c,d,hw⟩ := four_as_list x.val (x : Array U64 4#usize).property
  unfold Uint256.is_zero
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hw]
  simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply congrArg Result.ok
  simp only [V_four_zero, u64_or_zero_iff, and_assoc]

#print axioms zero_array_value
#print axioms u64_or_zero_iff
#print axioms is_zero_exact

end Feelite.NumberScale
