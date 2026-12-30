import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalDownshift

open Aeneas Aeneas.Std
open DivisionCorePremises (rPositionModel mapOrModel wordsValue wordsValue_encode wordsValue_lt
  encodeWords_length)
open private divWordModel from DivisionCorePremises
open AggregateDecimalDownshiftSpec

theorem satisfiable : Satisfiable := by
  refine ⟨rPositionModel, mapOrModel, divWordModel,
    fun _ _ _ rest h => ⟨rest, h⟩, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
  rintro words divisor _ ⟨k, _, _, hk⟩
  have positive : 0 < divisor.val := by rw [hk]; positivity
  rw [divWordModel, dite_eq_left positive]
  refine ⟨_, _, rfl, ?_, ?_, Nat.mod_lt _ positive⟩
  · rw [Slice.from_val, encodeWords_length]
  · rw [Slice.from_val, wordsValue_encode]
    · let n := wordsValue words.val
      change n = n / divisor.val * divisor.val + n % divisor.val
      rw [Nat.mul_comm (_ / divisor.val) divisor.val, Nat.add_comm, Nat.mod_add_div]
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (wordsValue_lt words.val)

end Feelite.AggregateDecimalDownshift
