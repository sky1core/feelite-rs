import SumDecimalAlignmentSpec
import ScaledRadicandSpec

namespace Feelite.SampleVarianceMomentSpec

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue decimalValue exactValue)
open DivisionCorePremises (wordsValue radix DivWordFn)
open SumDecimalAlignmentSpec (Words count Clean)
open ScaledRadicandSpec (Prepared)
open feelite_decnum

abbrev Contracts := SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted ∧ ScaledRadicandSpec.Contracts

def Satisfiable : Prop :=
  ∃ (r : RestoringSquareRootSpec.Dependencies) (s : SquareRootResultStorageSpec.Dependencies)
    (divide : DivWordFn) (a : SumDecimalAlignmentSpec.Dependencies),
    RestoringSquareRootSpec.ContractsFor r ∧ SquareRootResultStorageSpec.ContractsFor s ∧
    AggregateDecimalDownshiftSpec.ContractsFor r.rPosition r.mapOr divide ∧
    r.rPosition = s.rPosition ∧ r.mapOr = s.mapOr ∧
    SumDecimalAlignmentSpec.ContractsFor a ∧ a.rPosition = r.rPosition ∧ a.mapOr = r.mapOr ∧
    AggregateDigitStreamSpec.MulAdd a.mul

def nonzero (xs : List FixedExactDecimal) : List FixedExactDecimal :=
  xs.filter fun x => coefficientValue x.coefficient != 0

def Basis (xs : List FixedExactDecimal) (b : I64) : Prop :=
  (∀ x ∈ nonzero xs, b.val ≤ x.exponent.val) ∧
    ((nonzero xs = [] ∧ b.val = 0) ∨ ∃ x ∈ nonzero xs, b = x.exponent)

def BasisStatement : Prop := ∀ xs, ∃ b, Basis xs b

def shift (b : I64) (x : FixedExactDecimal) : Nat := (x.exponent.val - b.val).toNat

def aligned (b : I64) (x : FixedExactDecimal) : Int :=
  let m : Int := coefficientValue x.coefficient
  (if x.negative then -m else m) * 10 ^ shift b x

def slot (w : Nat) : Nat := 2 * w + 3

structure Measure (b : I64) (x : FixedExactDecimal) (w : Nat) : Prop where
  gap : ∃ (g : I128) (d : U64), wide.mean.exponent_gap x.exponent b = .ok g ∧
    g.val = x.exponent.val - b.val ∧ g.val = d.val ∧ d.val = shift b x
  width : ∃ (u : Usize) (p : U128) (v : U128), payload.integer_words x.coefficient.to_slice = .ok u ∧
    DivisionProof.Trimmed x.coefficient.val u.val ∧ 0 < u.val ∧ p.val = shift b x ∧
    wide.mean.decimal_alignment_steps p = .ok v ∧ v.val = count (shift b x) ∧ w = u.val + v.val

def MeasureStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → ∀ (b : I64) (x : FixedExactDecimal), b.val ≤ x.exponent.val →
    coefficientValue x.coefficient ≠ 0 → ∃ w, Measure b x w

structure Row (b : I64) (x : FixedExactDecimal) (w : Nat) : Prop extends Measure b x w where
  room : 4 + count (shift b x) ≤ slot w
  bound : (aligned b x).natAbs < radix ^ w
  value : decimalValue (aligned b x) b.val = exactValue x
  run : ∀ (d : U64) (scratch : Words), d.val = shift b x →
    4 + count d.val ≤ scratch.val.length →
    ∃ u out, wide.mean.limb_workspace.scale_into x.coefficient.to_slice d scratch = .ok (u, out) ∧
      out.val.length = scratch.val.length ∧ Clean out.val u.val (aligned b x).natAbs ∧
      (if x.negative then -(wordsValue (out.val.take u.val) : Int)
       else (wordsValue (out.val.take u.val) : Int)) = aligned b x

def RowStatement : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted → ∀ (b : I64) (x : FixedExactDecimal) (w : Nat),
    b.val ≤ x.exponent.val → Measure b x w → Row b x w

def Profile (xs : List FixedExactDecimal) (b : I64) (w : Nat) : Prop :=
  (∀ x ∈ nonzero xs, ∃ k, Row b x k ∧ k ≤ w) ∧
    ((nonzero xs = [] ∧ w = 0) ∨ ∃ x ∈ nonzero xs, Row b x w)

def ProfileStatement : Prop :=
  Contracts → ∀ xs b, Basis xs b → ∃ w, Profile xs b w

def folded (ys : List Int) : Int × Int :=
  ys.foldl (fun st y => (st.1 + y, st.2 + y ^ 2)) (0, 0)

def samples (xs : List FixedExactDecimal) (b : I64) : List Int :=
  (nonzero xs).map (aligned b)

def total (xs : List FixedExactDecimal) : ℚ := (xs.map exactValue).sum

def squares (xs : List FixedExactDecimal) : ℚ := (xs.map fun x => exactValue x ^ 2).sum

def pairs : List ℚ → ℚ
  | [] => 0
  | x :: xs => (xs.map fun y => (x - y) ^ 2).sum + pairs xs

def PairStatement : Prop :=
  ∀ xs : List ℚ, 0 ≤ pairs xs ∧
    pairs xs = (xs.length : ℚ) * (xs.map fun x => x ^ 2).sum - xs.sum ^ 2

def FoldStatement : Prop :=
  ∀ (xs : List FixedExactDecimal) (b : I64),
    (∀ x ∈ nonzero xs, decimalValue (aligned b x) b.val = exactValue x) →
    let st := folded (samples xs b)
    decimalValue st.1 b.val = total xs ∧ decimalValue st.2 (2 * b.val) = squares xs

def difference (n : Nat) (st : Int × Int) : Int := (n : Int) * st.2 - st.1 ^ 2

def outputExp (a : Nat) (b : I64) : Int := if a = 0 then 0 else 2 * b.val

structure Exact (xs : List FixedExactDecimal) (b : I64) (st : Int × Int) : Prop where
  sum : decimalValue st.1 b.val = total xs
  sumSquares : decimalValue st.2 (2 * b.val) = squares xs
  ordered : st.1 ^ 2 ≤ (xs.length : Int) * st.2
  pairwise : (xs.length : ℚ) * squares xs - total xs ^ 2 = pairs (xs.map exactValue)
  numerator : let a := (difference xs.length st).toNat
              decimalValue (a : Int) (outputExp a b) = pairs (xs.map exactValue)

def ExactStatement : Prop :=
  PairStatement → ∀ xs (b : I64) (st : Int × Int), decimalValue st.1 b.val = total xs →
    decimalValue st.2 (2 * b.val) = squares xs → Exact xs b st

structure Bounds (n w : Nat) (st : Int × Int) : Prop where
  sum : st.1.natAbs < radix ^ (w + 1)
  sumSquares : 0 ≤ st.2 ∧ st.2.natAbs < radix ^ (2 * w + 1)
  left : ((n : Int) * st.2).natAbs < radix ^ (2 * w + 2)
  right : (st.1 ^ 2).natAbs < radix ^ (2 * w + 2)
  result : (difference n st).toNat < radix ^ (2 * w + 2)

def BoundsStatement : Prop :=
  ∀ (ys : List Int) (n w : Nat), ys.length ≤ n → n < radix →
    (∀ y ∈ ys, y.natAbs < radix ^ w) → Bounds n w (folded ys)

def DenominatorStatement : Prop :=
  ∀ n : Nat, 2 ≤ n → n ≤ 2 ^ 20 → n < radix ∧ ∃ d : U64, 0 < d.val ∧ d.val = n * (n - 1)

def Encoding (a w : Nat) : Prop :=
  slot w ≤ Usize.max → ∃ s : Words, wordsValue s.val = a ∧ s.val.length < slot w ∧
    (s.val = [] ↔ a = 0) ∧ ∀ x, s.val.getLast? = some x → x.val ≠ 0

def EncodingStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → ∀ a w : Nat, a < radix ^ (2 * w + 2) → Encoding a w

def Ready (v : ℚ) (a : Nat) (e : Int) (d : U64) : Prop :=
  ∀ (s : Words) (scale h : Nat) (k : U128), wordsValue s.val = a →
    let shift := e + 2 * (scale : Int)
    let i := shift.toNat
    let j := (-shift).toNat
    k.val = j - i → h = i - j →
    (h ≠ 0 → s.val.length + AggregateDecimalExpansionSpec.blocks h < Usize.max) →
    ∃ input t r tail sticky, Prepared s d i j k h input t r tail sticky ∧
      (SquareRootMidpointSpec.num (wordsValue input.val) (core.convert.num.FromU128U64.from d)
    (core.convert.num.FromU128U64.from t) k.val tail : ℚ) =
        v * (10 : ℚ) ^ (2 * scale) * (SquareRootMidpointSpec.den (core.convert.num.FromU128U64.from d) k.val : ℚ)

def ReadyStatement : Prop :=
  ScaledRadicandSpec.Contracts → ∀ (v : ℚ) (a : Nat) (e : Int) (d : U64), 0 < d.val →
    decimalValue (a : Int) e = v * d.val → Ready v a e d

def variance (xs : List FixedExactDecimal) : ℚ :=
  ((xs.length : ℚ) * squares xs - total xs ^ 2) / ((xs.length * (xs.length - 1) : Nat) : ℚ)

def Statement : Prop :=
  Contracts → ∀ xs : List FixedExactDecimal, 2 ≤ xs.length → xs.length ≤ 2 ^ 20 →
    ∃ (b : I64) (w : Nat) (d : U64), Basis xs b ∧ Profile xs b w ∧
      0 < d.val ∧ d.val = xs.length * (xs.length - 1) ∧
      let st := folded (samples xs b)
      let a := (difference xs.length st).toNat
      Exact xs b st ∧ Bounds xs.length w st ∧ Encoding a w ∧
      decimalValue (a : Int) (outputExp a b) = variance xs * d.val ∧
      Ready (variance xs) a (outputExp a b) d

def ReadyWithDivision (v : ℚ) (a : Nat) (e : Int) (d : U64) : Prop :=
  ∀ (s : Words) (scale h : Nat) (k : U128), wordsValue s.val = a →
    let shift := e + 2 * (scale : Int)
    let i := shift.toNat
    let j := (-shift).toNat
    k.val = j - i → h = i - j →
    (h ≠ 0 → s.val.length + AggregateDecimalExpansionSpec.blocks h < Usize.max) →
    ∃ input t r tail sticky, Prepared s d i j k h input t r tail sticky ∧
      ScaledRadicandSpec.PreparedSteps s d k h input t r tail sticky ∧
      (SquareRootMidpointSpec.num (wordsValue input.val) (core.convert.num.FromU128U64.from d)
    (core.convert.num.FromU128U64.from t) k.val tail : ℚ) =
        v * (10 : ℚ) ^ (2 * scale) * (SquareRootMidpointSpec.den (core.convert.num.FromU128U64.from d) k.val : ℚ)

def ReadyWithDivisionStatement : Prop :=
  ScaledRadicandSpec.Contracts → ∀ (v : ℚ) (a : Nat) (e : Int) (d : U64), 0 < d.val →
    decimalValue (a : Int) e = v * d.val → ReadyWithDivision v a e d

end Feelite.SampleVarianceMomentSpec
