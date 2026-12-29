import RoundedPowerDriverSpec
import RoundedPowerExtractedSpec

namespace Feelite.RoundedPowerKernelBridge

open Aeneas.Std
open RoundedPowerDriver (PositiveDecimal PowerWorkspace)

def base (b : PositiveDecimal) : PowerStage.feelite_decnum.positive_decimal.PositiveDecimal :=
  ⟨b.coefficient, b.exponent, b.negative⟩

def buffer (w : PowerWorkspace) : PowerStage.feelite_decnum.rounded_power.PowerWorkspace :=
  ⟨w.precision, w.storage⟩

def report : PowerStage.feelite_decnum.rounded_power.RoundedPower → feelite.feelite_decnum.rounded_power.RoundedPower
  | .Value c e => .Value c e
  | .Overflow => .Overflow
  | .NeedsMorePrecision => .NeedsMorePrecision

end Feelite.RoundedPowerKernelBridge

namespace Feelite.PowerStageLink

open Aeneas Aeneas.Std
open RoundedPowerKernelBridge (base buffer report)
open RoundedPowerDriver (PositiveDecimal PowerWorkspace)
open feelite.feelite_decnum.rounded_power (RoundedPower)

def workspace (w : PowerStage.feelite_decnum.rounded_power.PowerWorkspace) : PowerWorkspace :=
  ⟨w.precision, w.storage⟩

noncomputable def stage (b : PositiveDecimal) (n : U32) (s : U8) (inv : Bool)
    (w : PowerWorkspace) : Result (RoundedPower × PowerWorkspace) := do
  let (outcome, rest) ← PowerStage.feelite_decnum.rounded_power.fixed_integer_power_stage
    (base b) n s inv (buffer w)
  .ok (report outcome, workspace rest)

def result : RoundedPower → PowerStage.feelite_decnum.rounded_power.RoundedPower
  | .Value c e => .Value c e
  | .Overflow => .Overflow
  | .NeedsMorePrecision => .NeedsMorePrecision

theorem fields (b : PositiveDecimal) (w : PowerWorkspace)
    (outcome : PowerStage.feelite_decnum.rounded_power.RoundedPower)
    (rest : PowerStage.feelite_decnum.rounded_power.PowerWorkspace) :
    (base b).coefficient = b.coefficient ∧ (base b).exponent = b.exponent ∧
    (base b).negative = b.negative ∧ workspace (buffer w) = w ∧
    buffer (workspace rest) = rest ∧ result (report outcome) = outcome := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases outcome <;> rfl

theorem stage_ok (b : PositiveDecimal) (n : U32) (s : U8) (inv : Bool) (w : PowerWorkspace)
    (outcome : PowerStage.feelite_decnum.rounded_power.RoundedPower)
    (rest : PowerStage.feelite_decnum.rounded_power.PowerWorkspace)
    (run : PowerStage.feelite_decnum.rounded_power.fixed_integer_power_stage
      (base b) n s inv (buffer w) = .ok (outcome, rest)) :
    stage b n s inv w = .ok (report outcome, workspace rest) := by
  simp only [stage, run, Std.bind_ok, Std.uncurry_apply_pair]

end Feelite.PowerStageLink
