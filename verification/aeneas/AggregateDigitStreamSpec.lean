import DivisionCorePremises

namespace Feelite.AggregateDigitStreamSpec

open Aeneas.Std (Result U64 U128 Usize)
open DivisionCorePremises (wordsValue radix capacity)
open feelite_decnum.fixed_division.mean_quotient (decimal_digit_words append_stream_digit)

abbrev Words := Aeneas.Std.alloc.vec.Vec U64
abbrev DigitFn := U64 → U128 → Result (U64 × U64)
abbrev AppendFn := Words → U64 → Result Words
abbrev MulAddFn := U64 → U64 → U64 → U64 → Result (U64 × U64)

def MulAdd (f : MulAddFn) : Prop :=
  ∀ a b c : U64, ∃ low high, f a b c 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = a.val * b.val + c.val

def Premise : Prop := MulAdd feelite_decnum.core.num.U64.carrying_mul_add
def Satisfiable : Prop := ∃ f, MulAdd f

def Digits (digit : DigitFn) : Prop :=
  ∀ (r : U64) (d : U128), r.val < d.val → d.val < radix →
    ∃ q r', digit r d = .ok (q, r') ∧ q.val < 10 ∧ r'.val < d.val ∧
      10 * r.val = d.val * q.val + r'.val

def Append (append : AppendFn) : Prop :=
  ∀ (w : Words) (x : U64), w.val.length < Usize.max → x.val < 10 →
    ∃ out, append w x = .ok out ∧
      wordsValue out.val = 10 * wordsValue w.val + x.val ∧
      out.val.length = w.val.length +
        (if 10 * wordsValue w.val + x.val < radix ^ w.val.length then 0 else 1)

inductive Steps (digit : DigitFn) (append : AppendFn) (d : U128) :
    Nat → Words → U64 → Words → U64 → Prop
  | zero (w r) : Steps digit append d 0 w r w r
  | succ {k w r x s u v t} :
      digit r d = .ok (x, s) → append w x = .ok u →
      Steps digit append d k u s v t → Steps digit append d (k + 1) w r v t

def Stream (digit : DigitFn) (append : AppendFn) : Prop :=
  ∀ (k : Nat) (w : Words) (r : U64) (d : U128),
    w.val.length + k ≤ Usize.max → r.val < d.val → d.val < radix →
    ∃ v t, Steps digit append d k w r v t ∧ t.val < d.val ∧
      (wordsValue w.val * d.val + r.val) * 10 ^ k = wordsValue v.val * d.val + t.val

def DigitStatement : Prop := Digits decimal_digit_words
def AppendStatement : Prop := Premise → Append append_stream_digit
def StreamStatement : Prop := Premise → Stream decimal_digit_words append_stream_digit

def Overflow : Prop :=
  ∀ n d places ticks : Nat, 0 < d → d < radix → 117 < places →
    ¬ d ∣ n * 10 ^ places →
    2 * (ticks * d) ≤ 2 * (n * 10 ^ places) + d →
    2 * (n * 10 ^ places) ≤ 2 * (ticks * d) + d →
    ∀ c z : Nat, ticks = c * 10 ^ z → capacity ≤ c

end Feelite.AggregateDigitStreamSpec
