import RestoringSquareRootSpec
import DivisionWordProofs

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std Result
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue rPositionModel)
open DivisionProof (Trimmed)
open feelite_decnum
open private extractedMapOr extractedRPosition from DivisionCorePremises
open private search_used from DivisionWordProofs

theorem used_correct (c : ContractsFor extracted) (s : Words) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [DivisionProof.search_bind (f := extractedRPosition) (c.rPosition ⟨s, 0⟩ rfl) _
    fun _ _ _ => rfl]
  simpa only [rPositionModel] using search_used (bound := Usize.max) c.mapOr s.val s rfl s.property

theorem choose_correct (c : ContractsFor extracted) (a b : Words)
    (hlen : a.val.length = b.val.length) :
    ∃ ord up out, payload.compare_equal_width core.cmp.OrdU64 a b = .ok ord ∧
      core.cmp.PartialEq.ne.trait_default
        core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering ord Ordering.lt = .ok up ∧
      (if up then do
        let (borrow, rem) ← radix_carry.combine_equal_width.byOp a b .Subtract
        massert (¬ borrow)
        ok rem
       else ok a) = .ok out ∧
      out.val.length = a.val.length ∧ (up = true ↔ wordsValue b.val ≤ wordsValue a.val) ∧
      wordsValue out.val + (if up then wordsValue b.val else 0) = wordsValue a.val := by
  let x := wordsValue a.val
  let y := wordsValue b.val
  have cmp : payload.compare_equal_width core.cmp.OrdU64 a b = .ok (compare x y) := by
    unfold payload.compare_equal_width
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
    exact c.iterCmp ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl hlen
  have eq := c.orderingEq (compare x y) .lt
  have ne : core.cmp.PartialEq.ne.trait_default
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering (compare x y) .lt =
      .ok (decide (y ≤ x)) := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    change Std.bind (extracted.orderingEq (compare x y) .lt) _ = _
    rw [eq, Std.bind_ok]
    simp [Nat.compare_eq_lt]
  by_cases h : y ≤ x
  · have up := ne
    rw [decide_eq_true h] at up
    obtain ⟨out, run, len, val⟩ := c.subtract a b hlen h
    change radix_carry.combine_equal_width.byOp a b .Subtract = _ at run
    refine ⟨_, true, out, cmp, up, ?_, len, iff_of_true rfl h, val⟩
    simp only [↓reduceIte, run, Std.bind_ok]
    change Std.bind (massert (¬ false = true)) (fun _ => .ok out) = _
    rw [massert, ite_eq_left (by decide), Std.bind_ok]
  · rw [decide_eq_false h] at ne
    exact ⟨_, false, a, cmp, ne, rfl, rfl, iff_of_false (by decide) h, rfl⟩

end Feelite.RestoringSquareRoot
