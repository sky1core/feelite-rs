import NormalizeExtractedBridge

namespace Feelite.NormalizeExtractedBridge
open Aeneas Aeneas.Std

open feelite_decnum.fixed_exact.normalized (ExactDecimal StoredCoefficient)

def convertDecimal : DecimalNormalizeExtract.fixed_exact.normalized.ExactDecimal → ExactDecimal
  | .Narrow d => .Narrow ⟨d.coefficient, d.exponent, d.negative⟩
  | .Wide d => .Wide ⟨d.coefficient, d.exponent, d.negative⟩

def mapReturn {α β : Type} (f : α → β) (r : Result α) : Result β :=
  Std.bind r (fun v => .ok (f v))

theorem mapReturn_ok {α β : Type} (f : α → β) (v : α) :
    mapReturn f (.ok v) = .ok (f v) := Std.bind_ok v _

def convertStoredCoefficient : DecimalNormalizeExtract.fixed_exact.normalized.StoredCoefficient → StoredCoefficient
  | .Narrow n => .Narrow n
  | .Wide n => .Wide n

theorem storedDecimalSame (c : DecimalNormalizeExtract.fixed_exact.normalized.StoredCoefficient) (e : I64) (negative : Bool) :
    mapReturn convertDecimal (DecimalNormalizeExtract.fixed_exact.normalized.StoredCoefficient.decimal c e negative) =
      StoredCoefficient.decimal (convertStoredCoefficient c) e negative := by
  cases c with
  | Narrow n =>
    simp only [DecimalNormalizeExtract.fixed_exact.normalized.StoredCoefficient.decimal, StoredCoefficient.decimal,
      convertStoredCoefficient]
    split
    · rw [mapReturn_ok, DecimalNormalizeExtract.fixed_exact.normalized.ExactDecimal.ZERO, ExactDecimal.ZERO]
      rfl
    · split
      · contradiction
      · exact mapReturn_ok _ _
  | Wide n => exact mapReturn_ok _ _

#print axioms storedDecimalSame
end Feelite.NormalizeExtractedBridge
