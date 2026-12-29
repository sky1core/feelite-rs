import DivisionLimbQuotientNarrow
import SampleRatioLeaves

namespace Feelite.TranscendentalInputs

open Aeneas Aeneas.Std
open feelite_decnum

theorem scans (a : SampleRatioLeaves.Arithmetic) : DivisionLimbQuotientNarrow.CmpRPosition where
  iterCmp := fun x y hx hy lx ly => a.iterCmp x y hx hy (lx.trans ly.symm)
  rPosition := fun it start _ => a.shared.search it start

theorem roots (a : SampleRatioLeaves.Arithmetic) :
    DecimalSqrt.targetAtScale fixed_sqrt.decimal_sqrt ∧
    SampleRatioCompose.targetAtScale fixed_sqrt.sample_ratio.sample_ratio :=
  ⟨SampleRatioLeaves.decimal_sqrt a, SampleRatioLeaves.sample_ratio a⟩

end Feelite.TranscendentalInputs

#print axioms Feelite.TranscendentalInputs.scans
#print axioms Feelite.TranscendentalInputs.roots
