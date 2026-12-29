import NumberProbe

noncomputable section

namespace Feelite.OrderRestatementView

open Aeneas.Std feelite.number
open feelite.feelite_decnum.fixed_exact.normalized

abbrev Classification := core.result.Result Unit render_segments.DigitDomain
abbrev StoredValue := FixedExactDecimal × Classification
abbrev Pointer := feelite.alloc.rcs.arc.Arc WideNumber

def deref : Pointer → Result WideNumber :=
  feelite.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global

def narrowNegative : NarrowFlags → Bool
  | .Positive | .PositiveOverflow | .PositiveFractionalPrecision | .PositivePrecision => false
  | .Negative | .NegativeOverflow | .NegativeFractionalPrecision | .NegativePrecision => true

def narrowDomain : NarrowFlags → Classification
  | .Positive | .Negative => .Ok ()
  | .PositiveOverflow | .NegativeOverflow => .Err .Overflow
  | .PositiveFractionalPrecision | .NegativeFractionalPrecision => .Err .FractionalPrecision
  | .PositivePrecision | .NegativePrecision => .Err .Precision

def narrowFields (n : NarrowNumber) : StoredValue :=
  ( { coefficient := Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])
      exponent := ⟨BitVec.ofInt 64 n.exponent.val⟩
      negative := narrowNegative n.flags }, narrowDomain n.flags )

def stored : Number → StoredValue
  | .Narrow n => narrowFields n
  | .Wide p => (p.val.numeric, p.val.public_domain)

def IsNarrow : Number → Prop
  | .Narrow _ => True
  | .Wide _ => False

def WideReads : Prop := ∀ p : Pointer, deref p = .ok p.val

def operand (d : FixedExactDecimal) : Result ExactDecimalRef :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative

end Feelite.OrderRestatementView
