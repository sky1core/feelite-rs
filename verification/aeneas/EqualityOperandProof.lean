import EqualityOperandWitness
import EqualityOperandPairs
import EqualityOperandMap
import DecimalOrderSign

namespace Feelite.EqualityOperand

open Aeneas Aeneas.Std EqualityOperandSpec

theorem accepted : Accepted := by
  intro h a b x y hp s op
  exact direct_pair h s op a b hp.1

theorem rejected : Rejected := by
  intro h a b hp s op
  have hd : ¬direct a b := fun hv => hp ⟨a, b, hv, rfl, rfl⟩
  rw [check_domain h, ite_eq_right hd]

theorem number_result : NumberResult := by
  intro h s op x y
  exact ⟨direct_pair h s op (.Number x) (.Number y) (Or.inr (Or.inr rfl)),
    fun hc reads => DecimalOrder.scalar_equality hc x y reads⟩

#print axioms feelite.eval.builtin_collection_equal.check_operands
#print axioms satisfiable
#print axioms accepted
#print axioms rejected
#print axioms number_result
#print axioms null_result

end Feelite.EqualityOperand
