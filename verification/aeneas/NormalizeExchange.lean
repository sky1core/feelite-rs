import Aeneas

namespace Feelite.NormalizeExchange
open Aeneas.Std

abbrev Words := Slice U64
abbrev Swap := Words → Words → Words × Words × (Words × Words → Words × Words)

def Exchanges (swap : Swap) : Prop :=
  ∀ a b, (swap a b).1 = b ∧ (swap a b).2.1 = a ∧
    ∀ l r, (swap a b).2.2 (l, r) = (r, l)

theorem identifies (swap : Swap) :
    Exchanges swap ↔ swap = fun a b => (b, a, Prod.swap) := by
  constructor
  · intro h
    funext a b
    obtain ⟨ha, hb, back⟩ := h a b
    refine Prod.ext ha (Prod.ext hb ?_)
    funext ⟨l, r⟩
    exact back l r
  · rintro rfl a b
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem available : ∃ swap, Exchanges swap :=
  ⟨_, (identifies _).mpr rfl⟩

class Library where
  swap : Swap

end Feelite.NormalizeExchange

#print axioms Feelite.NormalizeExchange.available
