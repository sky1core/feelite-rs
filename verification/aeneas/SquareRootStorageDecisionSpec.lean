import SquareRootMidpointSpec
import SquareRootResultStorageSpec
import RootOutcome
import SquareRootScaleGridSpec

namespace Feelite.SquareRootStorageDecisionSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix)
open DivisionSpec (exactValue decimalValue FitsStorage)
open RestoringSquareRootSpec (Words Inputs Correct)
open SquareRootMidpointSpec (Ready Bracket Nearest Decision refineSide)
open AggregateDecimalDownshiftSpec (rounded)
open SquareRootScaleGridSpec (Within)
open SquareRootResultStorageSpec (Domain)
open feelite_decnum

abbrev Contracts := SquareRootMidpointSpec.Contracts ∧ SquareRootResultStorageSpec.ContractsFor SquareRootResultStorageSpec.extracted

def Satisfiable : Prop :=
  ∃ (r : RestoringSquareRootSpec.Dependencies) (s : SquareRootResultStorageSpec.Dependencies),
    RestoringSquareRootSpec.ContractsFor r ∧ SquareRootResultStorageSpec.ContractsFor s ∧
    r.rPosition = s.rPosition ∧ r.mapOr = s.mapOr

def FiniteRoot (a b : Nat) : Prop := ∃ z w : Nat, a * (10 ^ z) ^ 2 = b * w ^ 2

structure Scaled (a b n d : Nat) : Prop where
  base : 0 < b
  fine : 0 < d
  value : n * b = a * d

def GeometryStatement : Prop :=
  ∀ (a b n d q : Nat) (e : Bool), Scaled a b n d → Ready n d q e →
    Bracket a b q ∧ (e = false → b * q ^ 2 < a) ∧
    (e = true ↔ ∃ y : Nat, a = b * y ^ 2) ∧
    ∀ y : Nat, Nearest n d y → Nearest a b y ∧ (a = b * q ^ 2 → y = q)

def Trace (root rem : Words) (e : Bool) (d r : U128) (b : U64) (sticky : Bool) (inc : Bool) : Prop :=
  if e then inc = false else
    ∃ (ext : Words) (ord : Ordering), ext.val = root.val ++ [0#u64] ∧
      payload.compare_equal_width core.cmp.OrdU64 rem ext = .ok ord ∧
      Decision (wordsValue root.val) (refineSide ord d r b sticky) inc

def RoundingStatement : Prop :=
  ∀ (n den : Nat) (root rem : Words) (e : Bool) (d r : U128) (b : U64) (sticky : Bool),
    SquareRootMidpointSpec.Direct n den root rem e d r b sticky →
    ∃ inc, Trace root rem e d r b sticky inc ∧
      Nearest n den (rounded (wordsValue root.val) inc)

def SpaceStatement : Prop :=
  ∀ (input root : Words), input.val.length + 2 ≤ 2 * root.val.length →
    wordsValue root.val ^ 2 ≤ wordsValue input.val →
    wordsValue root.val + 1 < radix ^ root.val.length

def Applied (v : Words) (inc : Bool) (w : Words) : Prop :=
  (if inc then radix_carry.add_one v = .ok (false, w) else w = v) ∧
    w.val.length = v.val.length ∧ wordsValue w.val = rounded (wordsValue v.val) inc

def Stored (v : Words) (inc : Bool) (e : I64) : Prop :=
  ∃ w, Applied v inc w ∧
    ∀ (buffer : alloc.vec.Vec U64) (rootLen : Usize),
      rootLen.val = v.val.length → rootLen.val ≤ buffer.val.length →
      buffer.val.take rootLen.val = w.val →
      ∃ stored,
        fixed_sqrt.store_scaled_root buffer rootLen (core.convert.num.FromI128I64.from e) =
          .ok stored ∧
        SquareRootResultStorageSpec.Correct (decimalValue (rounded (wordsValue v.val) inc) e.val) stored

def Candidates (a b : Nat) (e : Int) (out : RootOutcome.Outcome) : Prop :=
  match out with
  | .Ok y => ∃ k : Nat, Within a b k ∧ exactValue y = decimalValue k e
  | .Err .CoefficientOverflow => ∀ k : Nat, Within a b k → ¬ FitsStorage (decimalValue k e)

def StorageStatement : Prop :=
  SquareRootResultStorageSpec.ContractsFor SquareRootResultStorageSpec.extracted → ∀ (v : Words) (inc : Bool) (e : I64),
    wordsValue v.val + 1 < radix ^ v.val.length → Domain e.val →
    Stored v inc e

def Conclusion (a b : Nat) (v : Words) (inc : Bool) (e : I64) : Prop :=
  let x := wordsValue v.val
  Bracket a b x ∧ Nearest a b (rounded x inc) ∧ (a = b * x ^ 2 → rounded x inc = x) ∧
  Stored v inc e

def Statement : Prop :=
  Contracts → ∀ input root rem trial : Words, Inputs input root rem trial →
    rem.val.length = root.val.length + 1 → input.val.length + 2 ≤ 2 * root.val.length →
    ∀ (d r : U128) (b : U64) (k t : Nat) (sticky : Bool), SquareRootMidpointSpec.Parts d r b k t sticky →
    ∀ (c i j : Nat) (e : I64),
    let a := c * 10 ^ i
    let den := d.val * 10 ^ j
    let n := SquareRootMidpointSpec.num (wordsValue input.val) d r k t
    let fine := SquareRootMidpointSpec.den d k
    n * den = a * fine →
    Domain e.val →
    ∃ out used inc, fixed_sqrt.restoring_root_into input root rem trial = .ok out ∧
      Correct input root rem trial out ∧ payload.integer_words out.2.1 = .ok used ∧
      let exact := SquareRootMidpointSpec.isExact used r b sticky
      Ready n fine (wordsValue out.1.val) exact ∧
      Trace out.1 out.2.1 exact d r b sticky inc ∧
      Conclusion a den out.1 inc e

end Feelite.SquareRootStorageDecisionSpec
