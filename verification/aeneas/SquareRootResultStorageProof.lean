import SquareRootResultStoragePremises

namespace Feelite.SquareRootResultStorage

open Aeneas Aeneas.Std Result
open SquareRootResultStorageSpec
open DivisionCorePremises (wordsValue rPositionModel)
open DivisionSpec (decimalValue)
open DivisionProof (Trimmed checked)
open feelite_decnum
open private extractedMapOr extractedRPosition from DivisionCorePremises
open private search_used from DivisionWordProofs

private theorem used_correct (c : ContractsFor extracted) (s : Words) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [DivisionProof.search_bind (f := extractedRPosition) (c.rPosition ⟨s, 0⟩ rfl) _
    fun _ _ _ => rfl]
  simpa only [rPositionModel] using search_used (bound := Usize.max) c.mapOr s.val s rfl s.property

private theorem prefix_correct (c : ContractsFor extracted)
    (buffer : alloc.vec.Vec U64) (rootLen : Usize) (room : rootLen.val ≤ buffer.val.length) :
    ∃ (inputPrefix : Words) (used : Usize),
      inputPrefix.val = buffer.val.take rootLen.val ∧
      payload.integer_words inputPrefix = .ok used ∧
      used.val ≤ rootLen.val ∧
      Trimmed inputPrefix.val used.val ∧
      ∀ e, fixed_sqrt.store_scaled_root buffer rootLen e =
        Std.bind (fixed_exact.normalized.normalize_words buffer used e false)
          (fun result => match result with
            | .Ok value => .ok (.Ok value)
            | .Err .Unrepresentable => .ok (.Err .CoefficientOverflow)) := by
  obtain ⟨inputPrefix, index, prefixWords, _⟩ := checked
    (alloc.vec.Vec.index_RangeTo_spec buffer ⟨rootLen⟩ room)
  have prefixEq : inputPrefix.val = buffer.val.take rootLen.val := by
    simpa only [List.slice, List.drop_zero, Nat.sub_zero] using prefixWords
  obtain ⟨used, hused, trimmed⟩ := used_correct c inputPrefix
  have usedRoom : used.val ≤ rootLen.val := by
    have bound := trimmed.1
    rw [prefixEq, List.length_take, min_eq_left room] at bound
    exact bound
  refine ⟨inputPrefix, used, prefixEq, hused, usedRoom, trimmed, ?_⟩
  intro e
  change alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    buffer { «end» := rootLen } = .ok inputPrefix at index
  unfold fixed_sqrt.store_scaled_root
  rw [index, Std.bind_ok, hused, Std.bind_ok]
  apply congrArg (Std.bind (fixed_exact.normalized.normalize_words buffer used e false))
  funext result
  cases result with
  | Ok _ => rfl
  | Err err =>
    cases err
    simp only [core.result.Result.map_err,
      fixed_sqrt.store_scaled_root.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorFixedSqrtError.call_once,
      Std.bind_tc_ok]

theorem store_uses_prefix (c : ContractsFor extracted) :
    StoreUsesPrefix fixed_sqrt.store_scaled_root fixed_exact.normalized.normalize_words := by
  intro buffer rootLen e room
  obtain ⟨inputPrefix, used, prefixEq, hused, usedRoom, trimmed, run⟩ :=
    prefix_correct c buffer rootLen room
  refine ⟨inputPrefix, used, prefixEq, hused, usedRoom, ?_, run e⟩
  have active : buffer.val.take used.val = inputPrefix.val.take used.val := by
    rw [prefixEq, List.take_take, min_eq_left usedRoom]
  exact (congrArg wordsValue active).trans trimmed.value

theorem statement : Statement := by
  intro c buffer rootLen e room domain
  obtain ⟨inputPrefix, used, prefixEq, _, usedRoom, trimmed, store⟩ :=
    prefix_correct c buffer rootLen room
  have active : buffer.val.take used.val = inputPrefix.val.take used.val := by
    rw [prefixEq, List.take_take, min_eq_left usedRoom]
  obtain ⟨result, run, value⟩ := c.normalize buffer used e false
    (by simpa only [active] using trimmed.2.2) (usedRoom.trans room) domain
  change fixed_exact.normalized.normalize_words buffer used e false = .ok result at run
  have same : wordsValue (buffer.val.take used.val) = wordsValue (buffer.val.take rootLen.val) :=
    (congrArg wordsValue active).trans (trimmed.value.trans (congrArg wordsValue prefixEq))
  simp only [Bool.false_eq_true, ite_false, same] at value
  rw [store, run, Std.bind_ok]
  cases result with
  | Ok x => exact ⟨.Ok x, rfl, value⟩
  | Err err =>
    cases err
    exact ⟨.Err .CoefficientOverflow, rfl, fun fits => value ((DivisionProof.stored_iff_fits _).2 fits)⟩

#print axioms feelite_decnum.fixed_sqrt.store_scaled_root
#print axioms satisfiable
#print axioms store_uses_prefix
#print axioms statement

end Feelite.SquareRootResultStorage
