import NumberDomainProbe
import Mathlib.Algebra.Order.Field.Rat

noncomputable section

namespace Feelite.RestatementView

open Aeneas Aeneas.Std
open feelite.number
open feelite.feelite_decnum.fixed_exact.normalized

abbrev Classification := core.result.Result Unit render_segments.DigitDomain
abbrev StoredValue := FixedExactDecimal × Classification
abbrev Pointer := feelite.alloc.rcs.arc.Arc WideNumber

def deref : Pointer → Result WideNumber :=
  feelite.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global

def newWide : WideNumber → Result Pointer := feelite.alloc.rcs.arc.Arc.new

def cloneWide : Pointer → Result Pointer :=
  feelite.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
    feelite.alloc.alloc.Global.Insts.CoreAllocAllocatorClone

def getMut : Pointer → Result (Option WideNumber × (Option WideNumber → Pointer)) :=
  feelite.alloc.rcs.arc.Arc.get_mut alloc.alloc.Global

def toFixed : ExactDecimal → FixedExactDecimal
  | .Narrow n =>
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 (n.coefficient.val % 2^64)⟩,
         ⟨BitVec.ofNat 64 (n.coefficient.val / 2^64)⟩, 0#u64, 0#u64]
      exponent := n.exponent
      negative := n.negative }
  | .Wide d => d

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

def storageFields : NumberStorage → StoredValue
  | .Narrow n => narrowFields n
  | .Wide w => (w.numeric, w.public_domain)

def stored : Number → StoredValue
  | .Narrow n => narrowFields n
  | .Wide p => (p.val.numeric, p.val.public_domain)

def Reads (n : Number) (v : StoredValue) : Prop := stored n = v

def IsNarrow : Number → Prop
  | .Narrow _ => True
  | .Wide _ => False

def ValidSlots (s : WideSlots) : Prop := s.next.val < 8

def coefficientValue (d : FixedExactDecimal) : Nat :=
  d.coefficient.val.foldr (fun word higher => word.val + 2^64 * higher) 0

def value (d : FixedExactDecimal) : ℚ :=
  (if d.negative then -1 else 1) * (coefficientValue d : ℚ) * (10 : ℚ)^d.exponent.val

def SelectsNarrow (f : FixedExactDecimal) : Prop :=
  f.coefficient.val[2]? = some 0#u64 ∧ f.coefficient.val[3]? = some 0#u64 ∧
    -(2^31 : Int) ≤ f.exponent.val ∧ f.exponent.val < 2^31

def narrowFlags (negative : Bool) : Classification → NarrowFlags
  | .Ok _ => if negative then .Negative else .Positive
  | .Err .Overflow => if negative then .NegativeOverflow else .PositiveOverflow
  | .Err .FractionalPrecision =>
    if negative then .NegativeFractionalPrecision else .PositiveFractionalPrecision
  | .Err .Precision => if negative then .NegativePrecision else .PositivePrecision

open Classical in
noncomputable def encode (v : StoredValue) : Number :=
  if SelectsNarrow v.1 then
    .Narrow {
      flags := narrowFlags v.1.negative v.2
      exponent := ⟨BitVec.ofInt 32 v.1.exponent.val⟩
      coefficient := Array.make 2#usize (v.1.coefficient.val.take 2) }
  else .Wide ⟨⟨v.1, v.2⟩⟩

def Run (returns : Prop) (m : Result α) (post : α → Prop) : Prop :=
  (∀ r, m = .ok r → post r) ∧ (returns → ∃ r, m = .ok r)

def WideReads : Prop := ∀ p : Pointer, deref p = .ok p.val
def WideCopyValue : Prop := ∀ p q : Pointer, cloneWide p = .ok q → q = p
def WideNewValue : Prop := ∀ (w : WideNumber) (a : Pointer), newWide w = .ok a → a = ⟨w⟩
def WideGetMut : Prop := ∀ p : Pointer, ∃ out, getMut p = .ok out ∧
  ∀ w back, out = (some w, back) → w = p.val ∧ ∀ w', back (some w') = ⟨w'⟩
def StoreValue : Prop := WideGetMut ∧ WideNewValue ∧ WideCopyValue

def CloneReturns (p : Pointer) : Prop := ∃ q, cloneWide p = .ok q

def NumberCloneReturns : Number → Prop
  | .Narrow _ => True
  | .Wide p => CloneReturns p
def NewReturns (w : WideNumber) : Prop := ∃ a, newWide w = .ok a
def StoreReturnsFor (w : WideNumber) : Prop := NewReturns w ∧ CloneReturns ⟨w⟩
def StoreReturns : Prop := (∀ w, NewReturns w) ∧ (∀ p, CloneReturns p)

def Reusable (slots : WideSlots) : Prop :=
  let cycle := slots.slots.val.drop slots.next.val ++ slots.slots.val.take slots.next.val
  ∃ (i : Nat) (p : Pointer) (w : WideNumber) (back : Option WideNumber → Pointer), cycle[i]? = some (some p) ∧
    (∀ j < i, ∃ q, cycle[j]? = some (some q)) ∧ getMut p = .ok (some w, back)

def StoreReturnsAt (s : WideSlots) (w : WideNumber) : Prop :=
  CloneReturns ⟨w⟩ ∧ (¬ Reusable s → NewReturns w)

theorem StoreReturnsAt.of_for {s : WideSlots} {w : WideNumber} : StoreReturnsFor w → StoreReturnsAt s w :=
  fun h => ⟨h.2, fun _ => h.1⟩

def operand (d : FixedExactDecimal) : Result ExactDecimalRef :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative

def withSlots {α : Type} (run : Result (α × WideSlots)) (p : α → Prop) : Prop :=
  ∃ result slots, run = .ok (result, slots) ∧ ValidSlots slots ∧ p result

def resultView {ε : Type} : core.result.Result ExactDecimal ε →
    core.result.Result FixedExactDecimal ε
  | .Ok d => .Ok (toFixed d)
  | .Err e => .Err e

end Feelite.RestatementView
