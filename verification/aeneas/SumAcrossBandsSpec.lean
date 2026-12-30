import SumSpanRejectionSpec

namespace Feelite.SumAcrossBandsSpec

open Aeneas Aeneas.Std
open SumGroupsSpec (kept Separated Partition Outputs subtotalSum)
open SumBandFoldSpec (cap zero needed Scratch total)
open SignedSumAccumulatorSpec (Normal Prepared canonical value)
open SumDecimalAlignmentSpec (Words count)
open DivisionSpec (exactValue FitsStorage)
open feelite_decnum
open wide (Wide WideRead)
open wide.mean (RightAlignment)

def width (n d i : Nat) : Nat := cap n + count d + i

def Room (n d : Nat) : Prop := 16 * width n d n ≤ Usize.max

def Span (d : Nat) (os : List Wide) : Prop :=
  ∀ a ∈ os, ∀ b ∈ os, b.exponent.val ≤ a.exponent.val + (d : Int)

def Covered (os : List Wide) : Prop := Usize.max = U64.max ∨ Span U32.max os

def Within (d : Nat) (a b : Wide) : Prop :=
  a.exponent.val ≤ b.exponent.val ∧ b.exponent.val ≤ a.exponent.val + (d : Int)

def Good (n : Nat) (b : Wide) : Prop :=
  Normal b.words.val ∧ b.words.val ≠ [] ∧ b.words.val.length ≤ cap n

def Inputs (n d : Nat) (os : List Wide) : Prop :=
  (∀ b ∈ os, Good n b) ∧ os.Pairwise (Within d)

def State (n d i : Nat) (a : Wide) : Prop :=
  Normal a.words.val ∧ a.words.val.length ≤ width n d i ∧
    (a.words.val = [] → a.negative = false ∧ a.exponent = 0#i64)

def Ahead (d : Nat) (a b : Wide) : Prop := a.words.val = [] ∨ Within d a b

def Safe (n d i : Nat) (a : Wide) (bs : List Wide) : Prop :=
  i + bs.length ≤ n ∧ State n d i a ∧ Inputs n d bs ∧ ∀ b ∈ bs, Ahead d a b

def view (b : Wide) : WideRead := ⟨b.words.slice, b.exponent, b.negative⟩

structure Plan (n d : Nat) (a b : Wide) (p : RightAlignment) : Prop where
  left : wide.Wide.read a = .ok (view a)
  right : wide.Wide.read b = .ok (view b)
  leftWords : wide.Wide.coefficient_words a = .ok a.words.slice
  rightWords : wide.WideRead.coefficient_words (view b) = .ok b.words.slice
  sign : wide.WideRead.signed_words (view b) = .ok ⟨b.words.slice, b.negative⟩
  align : wide.mean.right_alignment (view a) (view b) = .ok p
  base : p.exponent = if a.words.val = [] then b.exponent else a.exponent
  shift : p.exponent.val + (p.right_shift.val : Int) = b.exponent.val
  gap : p.right_shift.val ≤ d
  steps : p.right_shift.val ≠ 0 → ∃ (u k : U128) (len : Usize),
    u.val = p.right_shift.val ∧ wide.mean.decimal_alignment_steps u = .ok k ∧
    k.val = count p.right_shift.val ∧ len.val = k.val
  bound : needed (view b) p ≤ width n d 0
  bytes : 8 * needed (view b) p ≤ Usize.max / 2

structure Edge (n d i : Nat) (a b : Wide) (p : RightAlignment) (work rhs : Words)
    (out : Wide) : Prop where
  prepared : Prepared b.words.slice p.right_shift work rhs
  normal : Normal rhs.val
  size : rhs.val.length ≤ needed (view b) p
  add : wide.mean.add_aligned_to a p.exponent ⟨rhs, b.negative⟩ = .ok out
  form : canonical out p.exponent
  exact : value out = value a + value b
  valid : State n d (i + 1) out
  bytes : 8 * out.words.val.length ≤ Usize.max / 2

def Trace (n d : Nat) : Nat → Wide → List Wide → (Wide → Prop) → Prop
  | _, a, [], Q => Q a
  | i, a, b :: bs, Q =>
    ∃ p, Plan n d a b p ∧ (∃ work, Scratch (view b) p work) ∧
      ∀ work, Scratch (view b) p work →
        ∃ rhs out, Edge n d i a b p work rhs out ∧ Trace n d (i + 1) out bs Q

def Run : Wide → List Wide → Wide → Prop
  | a, [], last => last = a
  | a, b :: bs, last =>
    ∃ p work rhs out, wide.mean.right_alignment (view a) (view b) = .ok p ∧
      Scratch (view b) p work ∧ Prepared b.words.slice p.right_shift work rhs ∧
      wide.mean.add_aligned_to a p.exponent ⟨rhs, b.negative⟩ = .ok out ∧ Run out bs last

def Final (n d : Nat) (q : ℚ) (a : Wide) : Prop :=
  State n d n a ∧ 8 * a.words.val.length ≤ Usize.max / 2 ∧ value a = q ∧
    (q = 0 ↔ a.words.val = []) ∧ (q = 0 → a.negative = false ∧ a.exponent = 0#i64) ∧
    ((∃ x, exactValue x = value a) ↔ FitsStorage q)

def ResultFor (n d : Nat) (os : List Wide) (q : ℚ) : Prop :=
  let a := os.headD zero
  Trace n d 0 a os.tail (Final n d q) ∧ (∃ last, Run a os.tail last) ∧
    ∀ last, Run a os.tail last → Final n d q last

def CapacityStatement : Prop :=
  ∀ n os, n ≤ 2 ^ 20 → Covered os → ∃ d, Span d os ∧ Room n d

def InputsStatement : Prop :=
  ∀ n d gs os, Partition gs.flatten gs → gs.flatten.length ≤ n → Outputs gs os →
    Separated (kept os) → Span d (kept os) →
    (kept os).length ≤ n ∧ Inputs n d (kept os)

def PlanStatement : Prop :=
  ∀ n d a b, Room n d → Ahead d a b → Good n b →
    ∃ p, Plan n d a b p ∧ ∃ work, Scratch (view b) p work

def EdgeStatement : Prop :=
  SumBandFoldSpec.Contracts → ∀ n d i a b p work, Room n d → i < n → State n d i a →
    Good n b → Ahead d a b → Plan n d a b p → Scratch (view b) p work →
    ∃ rhs out, Edge n d i a b p work rhs out

def ProgressStatement : Prop :=
  ∀ n d i a b bs p work rhs out, Safe n d i a (b :: bs) → Plan n d a b p →
    Edge n d i a b p work rhs out → Safe n d (i + 1) out bs

def ChainStatement : Prop :=
  PlanStatement → EdgeStatement → ProgressStatement → SumBandFoldSpec.Contracts →
    ∀ n d i a bs q, Room n d → Safe n d i a bs → value a + subtotalSum bs = q →
      Trace n d i a bs (Final n d q)

def RunStatement : Prop :=
  ∀ n d i a bs Q, Trace n d i a bs Q →
    (∃ last, Run a bs last) ∧ ∀ last, Run a bs last → Q last

def StartStatement : Prop :=
  ChainStatement → PlanStatement → EdgeStatement → ProgressStatement → RunStatement →
    SumBandFoldSpec.Contracts → ∀ n d os, Room n d → os.length ≤ n → Inputs n d os →
      ResultFor n d os (subtotalSum os)

def Statement : Prop :=
  SumGroupsSpec.Contracts → ∀ xs, xs.length ≤ 2 ^ 20 →
    (∃ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os) ∧
    ∀ ys zs, SumGroupsSpec.Converted xs ys → SumGroupsSpec.Arranged ys zs →
      SumSpanRejectionSpec.PairCall zs (total xs) ∧
      ∀ gs os, Partition zs gs → Outputs gs os →
        let live := kept os
        (total xs = 0 ↔ live = []) ∧ SumSpanRejectionSpec.WideCall live (total xs) ∧
        (∀ d, Span d live → Room xs.length d → ResultFor xs.length d live (total xs)) ∧
        (Covered live → ∃ d, Span d live ∧ Room xs.length d ∧ ResultFor xs.length d live (total xs))

end Feelite.SumAcrossBandsSpec
