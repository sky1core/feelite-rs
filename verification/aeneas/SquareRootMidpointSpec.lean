import RestoringSquareRootSpec
import AggregateDecimalDownshiftSpec

namespace Feelite.SquareRootMidpointSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open RestoringSquareRootSpec (Words Outputs Inputs Correct)
open AggregateDecimalDownshiftSpec (Leading rounded)
open feelite_decnum

abbrev Contracts := RestoringSquareRootSpec.ContractsFor RestoringSquareRootSpec.extracted

def Satisfiable : Prop := RestoringSquareRootSpec.Satisfiable

structure Parts (d r : U128) (b : U64) (k a : Nat) (sticky : Bool) : Prop where
  remainder : r.val < d.val
  tail : a < 10 ^ k
  leading : Leading k a b.val sticky

def num (u : Nat) (d r : U128) (k a : Nat) : Nat :=
  (u * d.val + r.val) * 10 ^ k + a

def den (d : U128) (k : Nat) : Nat := d.val * 10 ^ k

def isExact (used : Usize) (r : U128) (b : U64) (sticky : Bool) : Bool :=
  decide (used.val = 0 ∧ r.val = 0 ∧ b.val = 0 ∧ sticky = false)

def Bracket (n d q : Nat) : Prop := d * q ^ 2 ≤ n ∧ n < d * (q + 1) ^ 2

def Ready (n d q : Nat) (e : Bool) : Prop := Bracket n d q ∧ (e = true ↔ n = d * q ^ 2)

def Nearest (n d y : Nat) : Prop :=
  4 * n ≤ d * (2 * y + 1) ^ 2 ∧
  (0 < y → d * (2 * y - 1) ^ 2 ≤ 4 * n) ∧
  (4 * n = d * (2 * y + 1) ^ 2 ∨ (0 < y ∧ d * (2 * y - 1) ^ 2 = 4 * n) → y % 2 = 0)

def ReadyStatement : Prop :=
  ∀ (d r : U128) (b : U64) (k a : Nat) (sticky : Bool), Parts d r b k a sticky →
    ∀ (u q t : Nat) (used : Usize), u = q ^ 2 + t → t ≤ 2 * q → (used.val = 0 ↔ t = 0) →
      Ready (num u d r k a) (den d k) q (isExact used r b sticky)

def refineSide (ord : Ordering) (d r : U128) (b : U64) (sticky : Bool) : Ordering :=
  if ord = .eq then
    let inner := compare (400 * r.val + 4 * b.val) (100 * d.val)
    if inner = .eq ∧ sticky = true then .gt else inner
  else ord

def DirectStatement : Prop :=
  ∀ (d r : U128) (b : U64) (k a : Nat) (sticky : Bool), Parts d r b k a sticky →
    ∀ u q t : Nat, u = q ^ 2 + t →
      400 * r.val + 4 * b.val < 2 ^ 192 ∧ 100 * d.val < 2 ^ 192 ∧
      refineSide (compare t q) d r b sticky =
        compare (4 * num u d r k a) (den d k * (2 * q + 1) ^ 2)

def Decision (x : Nat) (side : Ordering) (inc : Bool) : Prop :=
  round.half_even_increment (decide (side = .gt)) (decide (side = .eq))
    (decide (x % 2 = 1)) = .ok inc

def ChoiceStatement : Prop :=
  (∀ n d q : Nat, Bracket n d q → n = d * q ^ 2 → Nearest n d q) ∧
  ∀ (n d x : Nat) (side : Ordering), Bracket n d x →
    side = compare (4 * n) (d * (2 * x + 1) ^ 2) →
    ∃ inc, Decision x side inc ∧ Nearest n d (rounded x inc)

def RestoreStatement : Prop :=
  RestoringSquareRootSpec.ContractsFor RestoringSquareRootSpec.extracted →
    ∀ input root rem trial : Words, Inputs input root rem trial →
      rem.val.length = root.val.length + 1 →
      ∃ (out : Outputs) (used : Usize) (ext : Words),
        fixed_sqrt.restoring_root_into input root rem trial = .ok out ∧
        Correct input root rem trial out ∧
        payload.integer_words out.2.1 = .ok used ∧ (used.val = 0 ↔ wordsValue out.2.1.val = 0) ∧
        ext.val = out.1.val ++ [0#u64] ∧
        payload.compare_equal_width core.cmp.OrdU64 out.2.1 ext =
          .ok (compare (wordsValue out.2.1.val) (wordsValue out.1.val))

def Direct (n d : Nat) (root rem : Words) (e : Bool) (w r : U128) (b : U64) (sticky : Bool) : Prop :=
  let q := wordsValue root.val
  if e then Nearest n d q else
    ∃ (ext : Words) (ord : Ordering) (inc : Bool), ext.val = root.val ++ [0#u64] ∧
      payload.compare_equal_width core.cmp.OrdU64 rem ext = .ok ord ∧
      400 * r.val + 4 * b.val < 2 ^ 192 ∧ 100 * w.val < 2 ^ 192 ∧
      let side := refineSide ord w r b sticky
      side = compare (4 * n) (d * (2 * q + 1) ^ 2) ∧
      Decision q side inc ∧ Nearest n d (rounded q inc)

def Statement : Prop :=
  Contracts → ∀ input root rem trial : Words, Inputs input root rem trial →
    rem.val.length = root.val.length + 1 →
    ∀ (d r : U128) (b : U64) (k a : Nat) (sticky : Bool), Parts d r b k a sticky →
    ∃ out used, fixed_sqrt.restoring_root_into input root rem trial = .ok out ∧
      Correct input root rem trial out ∧ payload.integer_words out.2.1 = .ok used ∧
      let n := num (wordsValue input.val) d r k a
      let e := isExact used r b sticky
      Ready n (den d k) (wordsValue out.1.val) e ∧
      Direct n (den d k) out.1 out.2.1 e d r b sticky

end Feelite.SquareRootMidpointSpec
