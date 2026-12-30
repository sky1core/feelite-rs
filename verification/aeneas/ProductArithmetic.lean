import AggregateDivision
import DivisionExtractedWords.ActiveLimbMultiplyActual
import ExactProductSpec
import LogIntervalKernelSpec
import WordDivisionTraversal

namespace Feelite.ProductReader

structure WordArithmetic : Prop extends AggregateDivision.Common where
  multiply : feelite_decnum.MulCarryContract
  absolute : LogIntervalKernelSpec.UnsignedAbs feelite_decnum.core.num.I128.unsigned_abs

structure Arithmetic : Prop extends WordArithmetic where
  iterators : ExactProductSpec.IteratorContracts

theorem arithmeticPremises (c : WordArithmetic) : ExactProductSpec.ArithmeticPremises :=
  ⟨DivisionWordSearch.premise c.search, c.multiply, c.zeros, WordDivisionTraversal.divide,
    AggregateDivision.separate, c.first, c.absolute⟩

theorem premises (c : Arithmetic) : ExactProductSpec.Premises :=
  ⟨arithmeticPremises c.toWordArithmetic, c.iterators⟩

end Feelite.ProductReader
