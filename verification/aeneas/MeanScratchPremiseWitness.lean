import MeanKernelModel

namespace Feelite.MeanScratchPremiseWitness

open Aeneas Aeneas.Std

theorem scratch_iff : MeanFinish.Scratch ↔
    DivisionExtractedWordProof.WordsViewFor (feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global) := Iff.rfl

def Satisfiable : Prop :=
  ∃ view : DivisionExtractedWordProof.WordsSliceFn,
    MeanKernelSpec.Satisfiable ∧ DivisionExtractedWordProof.WordsViewFor view

theorem satisfiable : Satisfiable := MeanKernelModel.satisfiable_with_view

#print axioms scratch_iff
#print axioms satisfiable

end Feelite.MeanScratchPremiseWitness
