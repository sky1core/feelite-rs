import AggregateDigitStreamSpec
import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalExpansionSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix capacity)
open AggregateDigitStreamSpec (Words Steps Premise)
open AggregateDecimalDownshiftSpec (Nearest rounded)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient (decimal_digit_words append_stream_digit)

def blocks (k : Nat) : Nat := (k + 18) / 19

def numerator (w : Words) (r d : U64) : Nat := wordsValue w.val * d.val + r.val

structure Expansion (w : Words) (r d : U64) (i : Nat) (v : Words) (t : U64) : Prop where
  steps : Steps decimal_digit_words append_stream_digit (core.convert.num.FromU128U64.from d)
    i w r v t
  bound : t.val < d.val
  value : numerator w r d * 10 ^ i = numerator v t d
  length : v.val.length ≤ w.val.length + blocks i

def ExpansionStatement : Prop :=
  Premise → ∀ (w : Words) (r d : U64) (i : Nat), r.val < d.val →
    (i ≠ 0 → w.val.length + blocks i < Usize.max) → ∃ v t, Expansion w r d i v t

def Terminates (n d : Nat) : Prop := ∃ i : Nat, d ∣ n * 10 ^ i

def TerminationStatement : Prop :=
  ∀ n d : Nat, 0 < d → d < radix → Terminates n d → d ∣ n * 10 ^ 63

structure First (n d k j : Nat) : Prop where
  limit : j ≤ min k 117
  finite : Terminates n d → j ≤ 63
  stop : j = k ∨ d ∣ n * 10 ^ j
  earlier : ∀ i : Nat, i < j → ¬ d ∣ n * 10 ^ i

def FirstStatement : Prop :=
  ∀ n d k : Nat, 0 < d → d < radix → k ≤ 117 ∨ Terminates n d → ∃ j, First n d k j

def Applied (v : Words) (inc : Bool) (out : Words) : Prop :=
  if inc then
    ∃ carry s, radix_carry.add_one v.slice = .ok (carry, s) ∧
      if carry then alloc.vec.Vec.push (⟨s⟩ : Words) 1#u64 = .ok out else out = ⟨s⟩
  else out = v

def CarryStatement : Prop :=
  ∀ (v : Words) (inc : Bool), v.val.length < Usize.max →
    ∃ out, Applied v inc out ∧ wordsValue out.val = rounded (wordsValue v.val) inc ∧
      out.val.length ≤ v.val.length + 1

def Decision (q : Nat) (t d : U64) (c : U64) (inc : Bool) : Prop :=
  (d - t : Result U64) = .ok c ∧ c.val = d.val - t.val ∧
  round.half_even_increment (decide (t > c)) (decide (t = c)) (decide (q % 2 = 1)) = .ok inc

def ChoiceStatement : Prop :=
  ∀ (q : Nat) (t d : U64), t.val < d.val →
    ∃ c inc, Decision q t d c inc ∧ Nearest (q * d.val + t.val) d.val (rounded q inc)

def TooLarge (n d k : Nat) : Prop :=
  ∀ q : Nat, Nearest (n * 10 ^ k) d q → ∀ c z : Nat, q = c * 10 ^ z → capacity ≤ c

def RejectionStatement : Prop :=
  ∀ n d k : Nat, 0 < d → d < radix → 117 < k → ¬ Terminates n d → TooLarge n d k

def ResultAt (w : Words) (r d : U64) (e target : Int) (k : Nat) : Prop :=
  ∃ j v t, First (numerator w r d) d.val k j ∧ Expansion w r d j v t ∧
    (∀ i : Nat, i < j → ∃ u s, Expansion w r d i u s ∧ s.val ≠ 0) ∧
    ((t.val = 0 ∧ target ≤ e - (j : Int) ∧ e - (j : Int) ≤ e ∧
        numerator w r d * 10 ^ j = wordsValue v.val * d.val) ∨
      (t.val ≠ 0 ∧ j = k ∧ ∃ c inc out, Decision (wordsValue v.val) t d c inc ∧
        Applied v inc out ∧ out.val.length ≤ w.val.length + blocks (min k 117) + 1 ∧
        Nearest (numerator w r d * 10 ^ k) d.val (wordsValue out.val)))

def Statement : Prop :=
  Premise → ∀ (w : Words) (r d : U64) (e target : Int), r.val < d.val → target ≤ e →
    let k := (e - target).toNat
    let n := numerator w r d
    (r.val ≠ 0 → w.val.length + blocks (min k 117) < Usize.max) →
      (117 < k ∧ ¬ Terminates n d.val ∧ TooLarge n d.val k) ∨ ResultAt w r d e target k

end Feelite.AggregateDecimalExpansionSpec
