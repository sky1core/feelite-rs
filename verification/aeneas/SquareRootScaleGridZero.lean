import SquareRootScaleGridSpec

namespace Feelite.SquareRootScaleGrid

open SquareRootScaleGridSpec
open Aeneas Aeneas.Std
open DivisionCorePremises (mapOrModel rPositionModel wordsValue)
open DivisionProof (Trimmed coefficient_words is_zero_correct words_nil words_replicate_zero words_zero)
open feelite_decnum
open private extractedMapOr extractedRPosition from DivisionCorePremises
open private search_used from DivisionWordProofs

theorem satisfiable : Satisfiable :=
  ⟨rPositionModel, mapOrModel, ⟨fun _ _ _ rest h => ⟨rest, h⟩, ⟨rfl, fun _ _ => rfl⟩⟩⟩

theorem zero : ZeroValue := by
  let coefficient : Uint256 := Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64]
  have hWords : coefficient.val = List.replicate 4 0#u64 := rfl
  have hZero : Uint256.is_zero coefficient = .ok true := by
    rw [is_zero_correct, coefficient_words, hWords, words_replicate_zero]
    rfl
  refine ⟨⟨coefficient, 0#i64, false⟩, ?_, hWords, rfl, rfl⟩
  change fixed_exact.normalized.FixedExactDecimal.from_parts coefficient 0#i64 false = _
  rw [fixed_exact.normalized.FixedExactDecimal.from_parts, hZero, Std.bind_ok]
  rw [ite_eq_left (Eq.refl true), Std.bind_ok, ite_eq_left (Eq.refl true)]

private theorem trimmed_zero {words : List U64} {used : Nat} (h : Trimmed words used) :
    used = 0 ↔ wordsValue words = 0 := by
  rw [← h.value]
  constructor
  · rintro rfl
    rw [List.take_zero, words_nil]
  · intro hValue
    have hLength := List.length_take_of_le h.1
    cases hLast : (words.take used).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp hLast, List.length_nil] at hLength
      exact hLength.symm
    | some last =>
      obtain ⟨earlier, hPrefix⟩ := List.getLast?_eq_some_iff.mp hLast
      have hMem : last ∈ words.take used := by
        rw [hPrefix]
        exact List.mem_append_right earlier List.mem_cons_self
      have hWord := (words_zero _).mp hValue last hMem
      exact (h.2.2 last hLast ((UScalar.eq_equiv ..).mp hWord)).elim

theorem count : CountStatement := by
  intro contracts s
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [DivisionProof.search_bind (f := extractedRPosition) (contracts.searchLast ⟨s, 0⟩ rfl) _
    fun _ _ _ => rfl]
  obtain ⟨u, hUsed, hTrimmed⟩ :=
    search_used (bound := Usize.max) contracts.usedLength s.val s rfl s.property
  exact ⟨u, hUsed, trimmed_zero hTrimmed⟩

end Feelite.SquareRootScaleGrid
