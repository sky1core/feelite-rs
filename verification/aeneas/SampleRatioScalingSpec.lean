import SampleRatioProbe
import MeanQuotientRunSpec

namespace Feelite.SampleRatioScalingSpec

open Aeneas Aeneas.Std
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

/-- Decimal exponent of the squared ratio measured in squared quanta. -/
def shift (e : I128) (scale : DecimalScale) : Int := e.val + 2 * (scale.val : Int)

def gained (z : Int) : Nat := z.toNat
def lost (z : Int) : Nat := (-z).toNat

/-- The squared ratio in squared quanta is `numerator / denominator`. -/
def numerator (n : Nat) (z : Int) : Nat := n * 10 ^ gained z
def denominator (d : Nat) (z : Int) : Nat := d * 10 ^ lost z

def Chosen (s : Slice U64) (z : Int) (out : RatioScaling) : Prop :=
  let w : Int := s.val.length
  match out with
  | .RoundedZero => z < -(20 * w + 2)
  | .Scaled g => -(20 * w + 2) ≤ z ∧ match g with
    | .Down k => z < 0 ∧ k.val = -z
    | .Up h => 0 ≤ z ∧ h.val = z

def Target (kernel : Slice U64 → I128 → DecimalScale → Result RatioScaling) : Prop :=
  ∀ (s : Slice U64) (e : I128) (scale : DecimalScale), scale.val ≤ 38 → |e.val| ≤ 2 ^ 64 →
    ∃ out, kernel s e scale = .ok out ∧ Chosen s (shift e scale) out

end Feelite.SampleRatioScalingSpec
