import AggregateDigitStreamAppend
import AggregateDigitStreamDigit
import AggregateDigitStreamOverflow

namespace Feelite.AggregateDigitStream

open AggregateDigitStreamSpec
open DivisionCorePremises (wordsValue)

private theorem expand {digit : DigitFn} {append : AppendFn}
    (hd : Digits digit) (ha : Append append) : Stream digit append := by
  intro k w r d room lt bound
  induction k generalizing w r with
  | zero => exact ⟨w, r, .zero w r, lt, by simp⟩
  | succ k ih =>
    obtain ⟨x, s, hx, small, next, identity⟩ := hd r d lt bound
    obtain ⟨u, hu, value, size⟩ := ha w x (by omega) small
    have space : u.val.length + k ≤ Aeneas.Std.Usize.max := by
      rw [size]
      split <;> omega
    obtain ⟨v, t, steps, remLt, eq⟩ := ih u s space next
    refine ⟨v, t, .succ hx hu steps, remLt, ?_⟩
    rw [← eq, value, pow_succ]
    calc
      _ = (10 * wordsValue w.val * d.val + 10 * r.val) * 10 ^ k := by ring
      _ = _ := by rw [identity]; ring

theorem stream_correct : StreamStatement := by
  intro mul
  exact expand digit_correct (append_correct mul)

end Feelite.AggregateDigitStream

#print axioms Feelite.AggregateDigitStream.satisfiable
#print axioms Feelite.AggregateDigitStream.digit_correct
#print axioms Feelite.AggregateDigitStream.append_correct
#print axioms Feelite.AggregateDigitStream.stream_correct
#print axioms Feelite.AggregateDigitStream.overflow_correct
