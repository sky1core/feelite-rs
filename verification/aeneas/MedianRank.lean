import MedianKeys
import Batteries.Tactic.OpenPrivate

namespace Feelite.MedianPair

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open DecimalStorage (Fits)
open feelite.number (Number)
open RootCall.value (Value)
open RootCall.eval.builtin_aggregate (median_pair)
open RootCall.feelite_decnum.fixed_exact.median
open private collect_keys from MedianSelection
open Feelite.IteratorOrder (Exhausts)

private theorem key_le_trans (a b c : ℚ × Nat) (ab : KeyLE a b) (bc : KeyLE b c) :
    KeyLE a c := by
  rcases ab with ab | ⟨ab, i⟩ <;> rcases bc with bc | ⟨bc, j⟩
  · exact .inl (ab.trans bc)
  · exact .inl (bc ▸ ab)
  · exact .inl (ab ▸ bc)
  · exact .inr ⟨ab.trans bc, i.trans j⟩

private theorem key_le_total (a b : ℚ × Nat) : KeyLE a b ∨ KeyLE b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · exact (le_total a.2 b.2).imp (fun i => .inr ⟨h, i⟩) (fun i => .inr ⟨h.symm, i⟩)
  · exact .inr (.inl h)

private theorem zip_lookup (ns : List Number) {p : ℚ × Nat}
    (mem : p ∈ (ns.map (toRational ∘ stored)).zipIdx) :
    ∃ n, ns[p.2]? = some n ∧ toRational (stored n) = p.1 := by
  have atP := List.mem_zipIdx_iff_getElem?.mp mem
  rw [List.getElem?_map] at atP
  cases h : ns[p.2]? with
  | none => simp [h] at atP
  | some n => exact ⟨n, rfl, by simpa [h, Function.comp_apply] using atP⟩

private theorem indexed_numbers (ns : List Number) (positions : List (ℚ × Nat))
    (valid : ∀ p ∈ positions, p ∈ (ns.map (toRational ∘ stored)).zipIdx) :
    ∃ ys, (positions.map Prod.snd).mapM (fun i => ns[i]?) = some ys ∧
      ys.length = positions.length ∧ ys.map (toRational ∘ stored) = positions.map Prod.fst := by
  induction positions with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨n, found, value⟩ := zip_lookup ns (valid p List.mem_cons_self)
    obtain ⟨ys, out, size, values⟩ := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    exact ⟨n :: ys, by simp [List.mapM_cons, found, out], by simp [size], by simp [value, values]⟩

private theorem rank_order (ns : List Number) (positions : List (ℚ × Nat))
    (perm : positions.Perm (ns.map (toRational ∘ stored)).zipIdx)
    (order : positions.Pairwise KeyLE) :
    PositionOrder (ns.map stored) (positions.map Prod.snd) := by
  have indices : (positions.map Prod.snd).Perm (List.range ns.length) := by
    simpa [List.zipIdx_map_snd, List.range_eq_range'] using perm.map Prod.snd
  have unique : (positions.map Prod.snd).Nodup := indices.nodup_iff.mpr List.nodup_range
  have lookup (p : ℚ × Nat) (h : p ∈ positions) :
      ∃ v, (ns.map stored)[p.2]? = some v ∧ toRational v = p.1 := by
    obtain ⟨n, get, value⟩ := zip_lookup ns (perm.mem_iff.mp h)
    exact ⟨stored n, by simp [List.getElem?_map, get], value⟩
  refine ⟨by simpa using indices, ?_⟩
  change (positions.map Prod.snd).Pairwise (· ≠ ·) at unique
  rw [List.pairwise_map] at unique ⊢
  refine List.Pairwise.imp_of_mem ?_ (order.and unique)
  intro a b ha hb h
  obtain ⟨x, ax, vx⟩ := lookup a ha
  obtain ⟨y, by', vy⟩ := lookup b hb
  refine ⟨x, y, ax, by', ?_⟩
  rw [vx, vy]
  exact h.1.imp_right (fun ⟨eq, le⟩ => ⟨eq, lt_of_le_of_ne le h.2⟩)

private structure SelectionWitness (xs : Slice Value) (ns ys : List Number) (high : Number)
    (low : Option Number) : Prop where
  stable : Stable ns (ns.map stored) ys
  run : median_pair xs = .ok (high, low)
  balanced : AggregateRestatement.Balanced ys high low
  selected : Selected ns (ns.map stored) high low
  middle : Middle ((ns.map stored).map toRational) (stored high) (low.map stored)

private theorem read_rank (xs : Slice Value) (ns : List Number) (numeric : NumericSlice xs ns)
    (create : MapCreate) (p : ℚ × Nat) (low : Option (ℚ × Nat)) (mp : MedianPositions)
    (pIndex : mp.higher.val = p.2) (lowIndex : mp.lower.map (fun i => i.val) = low.map Prod.snd)
    (position : RootCall.feelite_decnum.fixed_exact.median.median_positions operandIter
      (RootCall.core.iter.adapters.map.Map.Insts.CoreCloneClone
        (RootCall.core.slice.iter.Iter.Insts.CoreCloneClone Value)
        RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone)
      ⟨⟨xs, 0⟩, ()⟩ xs.len = .ok mp)
    (ranked : List (ℚ × Nat)) (perm : ranked.Perm (ns.map (toRational ∘ stored)).zipIdx)
    (sorted : ranked.Pairwise KeyLE) (cut : AggregateRestatement.Balanced ranked p low) :
    ∃ ys high lower, SelectionWitness xs ns ys high lower := by
  obtain ⟨before, after, lengths, shape⟩ := cut
  have valid : ∀ x ∈ ranked, x ∈ (ns.map (toRational ∘ stored)).zipIdx :=
    fun _ h => perm.mem_iff.mp h
  have beforeOk : ∀ x ∈ before, x ∈ (ns.map (toRational ∘ stored)).zipIdx := by
    intro x mem
    apply valid
    simp [shape, mem]
  have afterOk : ∀ x ∈ after, x ∈ (ns.map (toRational ∘ stored)).zipIdx := by
    intro x mem
    apply valid
    simp [shape, mem]
  obtain ⟨lhs, lhsRun, lhsLen, _⟩ := indexed_numbers ns before beforeOk
  obtain ⟨rhs, rhsRun, rhsLen, _⟩ := indexed_numbers ns after afterOk
  obtain ⟨high, highAt, highValue⟩ := zip_lookup ns (valid p (by simp [shape]))
  have valuePerm : (ranked.map Prod.fst).Perm ((ns.map stored).map toRational) := by
    simpa only [List.zipIdx_map_fst, List.map_map] using perm.map Prod.fst
  have valueOrder : (ranked.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact sorted.imp (fun h => h.elim le_of_lt (fun e => le_of_eq e.1))
  have uniqueValues (zs : List ℚ) (h : zs.Perm ((ns.map stored).map toRational))
      (ordered : zs.Pairwise (· ≤ ·)) : zs = ranked.map Prod.fst :=
    List.Perm.eq_of_pairwise (fun a b _ _ ab ba => le_antisymm ab ba)
      ordered valueOrder (h.trans valuePerm.symm)
  have order := rank_order ns ranked perm sorted
  have posCut : AggregateRestatement.Balanced (ranked.map Prod.snd) p.2 (low.map Prod.snd) := by
    refine ⟨before.map Prod.snd, after.map Prod.snd, by simpa using lengths, ?_⟩
    cases low <;> simp [shape]
  cases hLow : mp.lower <;> cases low
  · have call := median_pair_of_positions create xs ns numeric mp high none position
      (by simpa [pIndex] using highAt) (by simp [hLow])
    refine ⟨lhs ++ high :: rhs, high, none, ⟨ranked.map Prod.snd, order, by
      simp [shape, List.mapM_append, List.mapM_cons, lhsRun, rhsRun, highAt]⟩, call,
      ⟨lhs, rhs, lhsLen.trans (lengths.trans rhsLen.symm), by simp⟩,
      ⟨ranked.map Prod.snd, p.2, none, order, posCut, highAt, trivial⟩, ?_⟩
    intro zs h sorted
    refine ⟨before.map Prod.fst, after.map Prod.fst, by simpa using lengths, ?_⟩
    rw [uniqueValues zs h sorted, shape]
    simp [highValue]
  · simp [hLow] at lowIndex
  · simp [hLow] at lowIndex
  · rename_i i l
    have atL : l ∈ ranked := by simp [shape]
    obtain ⟨n, nAt, nValue⟩ := zip_lookup ns (valid l atL)
    have indexEq : i.val = l.2 := by simpa [hLow] using lowIndex
    have call := median_pair_of_positions create xs ns numeric mp high (some n) position
      (by simpa [pIndex] using highAt) (by simpa [hLow, indexEq] using nAt)
    refine ⟨lhs ++ n :: high :: rhs, high, some n, ⟨ranked.map Prod.snd, order, by
      simp [shape, List.mapM_append, List.mapM_cons, lhsRun, rhsRun, highAt, nAt]⟩, call,
      ⟨lhs, rhs, lhsLen.trans (lengths.trans rhsLen.symm), by simp [List.append_assoc]⟩,
      ⟨ranked.map Prod.snd, p.2, some l.2, order, posCut, highAt, nAt⟩, ?_⟩
    intro zs h sorted
    refine ⟨before.map Prod.fst, after.map Prod.fst, by simpa using lengths, ?_⟩
    rw [uniqueValues zs h sorted, shape]
    simp [highValue, nValue]

private theorem rank_keys {K : Type} (key : MedianKey K) (observe : K × Usize → ℚ × Nat)
    (indexVal : ∀ e, (observe e).2 = e.2.val)
    (it : OperandMap) (count : Usize) (minimum : I64) (entries : alloc.vec.Vec (K × Usize))
    (collected : RootCall.feelite_decnum.fixed_exact.median.middle_positions_loop key operandIter it minimum
      (alloc.vec.Vec.with_capacity (K × Usize) count) = .ok entries)
    (positive : 0 < entries.val.length)
    (nth : SelectNthFor key.corecmpOrdInst)
    (ordered : ∀ a ∈ entries.val, ∀ b ∈ entries.val,
      OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd key.corecmpOrdInst core.cmp.OrdUsize) a b
        ((compare (observe a).1 (observe b).1).then (compare (observe a).2 (observe b).2)))
    (last : entries.val.length % 2 = 0 → LeftMaxFor key.corecmpOrdInst) :
    ∃ (mp : MedianPositions) (ranked : List (ℚ × Nat)) (pivot : ℚ × Nat) (low : Option (ℚ × Nat)),
      middle_positions key operandIter it count minimum = .ok mp ∧
      ranked.Perm (entries.val.map observe) ∧ ranked.Pairwise KeyLE ∧
      AggregateRestatement.Balanced ranked pivot low ∧
      mp.higher.val = pivot.2 ∧ mp.lower.map (fun u => u.val) = low.map Prod.snd := by
  obtain ⟨before, pivot, after, low, call, perm, midpoint, left, right, lower⟩ :=
    partition_positions key observe it count minimum entries collected positive nth ordered last
      (fun even a ha b hb => reference_agrees _ (last even).1 a b _ (ordered a ha b hb))
  classical
  let le (a b : ℚ × Nat) := decide (KeyLE a b)
  have trans (a b c : ℚ × Nat) : le a b → le b c → le a c :=
    fun ab bc => decide_eq_true (key_le_trans a b c (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total (a b : ℚ × Nat) : le a b || le b a := by
    rcases key_le_total a b with h | h <;> simp [le, h]
  have lhs : ∀ a ∈ before.map observe, le a (observe pivot) := by
    intro a mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true (left x hx)
  have rhs : ∀ a ∈ after.map observe, le (observe pivot) a := by
    intro a mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true (right x hx)
  have size : before.length + 1 + after.length = entries.val.length := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using perm.length_eq
  have halves : (before.map observe).length =
      ((before.map observe).length + 1 + (after.map observe).length) / 2 := by
    simpa [size] using midpoint
  have lowerRank : match low.map observe with
    | none => ((before.map observe).length + 1 + (after.map observe).length) % 2 = 1
    | some x => ((before.map observe).length + 1 + (after.map observe).length) % 2 = 0 ∧
        x ∈ before.map observe ∧ ∀ a ∈ before.map observe, le a x := by
    cases low with
    | none => simpa [size] using lower
    | some x =>
      obtain ⟨parity, mem, max⟩ := lower
      refine ⟨by simpa [size] using parity, List.mem_map_of_mem mem, ?_⟩
      intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact decide_eq_true (max y hy)
  obtain ⟨ranked, rearranged, sorted, cut⟩ :=
    balanced_partition le trans total _ _ _ (low.map observe) lhs rhs halves (by cases low <;> simpa using lowerRank)
  exact ⟨⟨pivot.2, low.map Prod.snd⟩, ranked, observe pivot, low.map observe, call,
    rearranged.trans (by simpa using perm.map observe), sorted.imp (fun h => of_decide_eq_true h), cut,
    (indexVal pivot).symm, by simp [Option.map_map, Function.comp_def, indexVal]⟩

private theorem scalar_eq_agrees {S V : Type} [LinearOrder V]
    (val : S → V) (inject : Function.Injective val) (p : core.cmp.PartialOrd S S)
    [DecidableEq S]
    (cmp : ∀ a b, p.partial_cmp a b = .ok (some (compare (val a) (val b))))
    (eq : ∀ a b, p.partialEqInst.eq a b = .ok (decide (a = b))) :
    EqAgrees p := by
  intro a b r run
  rw [cmp a b, Result.ok.injEq] at run
  rw [← run, eq]
  simp [inject.eq_iff]

private theorem usize_eq_agrees : EqAgrees core.cmp.OrdUsize.partialOrdInst :=
  scalar_eq_agrees (fun x : Usize => x.val) (by intro a b h; scalar_tac) _ (fun _ _ => rfl) (fun _ _ => rfl)

private theorem i64_eq_agrees : EqAgrees core.cmp.OrdI64.partialOrdInst :=
  scalar_eq_agrees (fun x : I64 => x.val) (by intro a b h; scalar_tac) _ (fun _ _ => rfl) (fun _ _ => rfl)

private theorem i128_eq_agrees : EqAgrees core.cmp.OrdI128.partialOrdInst :=
  scalar_eq_agrees (fun x : I128 => x.val) (by intro a b h; scalar_tac) _ (fun _ _ => rfl) (fun _ _ => rfl)

private theorem decimal_eq_agrees (contracts : DecimalKeyContracts) :
    EqAgrees decimalOrd.partialOrdInst := by
  intro a b result run
  change Std.bind (decimalOrd.cmp a b) (fun o => .ok (some o)) = .ok result at run
  change Std.bind (decimalOrd.cmp a b) (fun o =>
    RootCall.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq o .eq) = _
  generalize decimalOrd.cmp a b = action at run ⊢
  cases action with
  | ret o =>
    change Std.bind (.ok o) _ = _ at run ⊢
    simp only [Std.bind_ok, Result.ok.injEq] at run
    subst result
    rw [Std.bind_ok, contracts.orderingEq]
    cases o <;> rfl
  | vis event cont => simp [Std.bind_vis] at run
  | div => simp [Std.bind_div] at run

private theorem compare_scaled (a b : ℤ) (scale : ℚ) (pos : 0 < scale) :
    compare ((a : ℚ) * scale) ((b : ℚ) * scale) = compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) pos)]
  · simp
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) pos)]

private theorem i64_pair_order (contracts : SelectionContracts) (q : I64) (a b : I64 × Usize) :
    OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd core.cmp.OrdI64 core.cmp.OrdUsize) a b
      ((compare ((a.1.val : ℚ) * (10 : ℚ)^q.val) ((b.1.val : ℚ) * (10 : ℚ)^q.val)).then
        (compare a.2.val b.2.val)) := by
  rw [compare_scaled _ _ _ (by positivity)]
  exact tuple_agrees _ contracts.tuple.1 contracts.tuplePartial.1 contracts.tupleEq.1
    i64_eq_agrees usize_eq_agrees rfl a b _ _ rfl rfl rfl rfl

private theorem i128_pair_order (contracts : SelectionContracts) (q : I64) (a b : I128 × Usize) :
    OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd core.cmp.OrdI128 core.cmp.OrdUsize) a b
      ((compare ((a.1.val : ℚ) * (10 : ℚ)^q.val) ((b.1.val : ℚ) * (10 : ℚ)^q.val)).then
        (compare a.2.val b.2.val)) := by
  rw [compare_scaled _ _ _ (by positivity)]
  exact tuple_agrees _ contracts.tuple.2.1 contracts.tuplePartial.2.1 contracts.tupleEq.2.1
    i128_eq_agrees usize_eq_agrees rfl a b _ _ rfl rfl rfl rfl

private theorem decimal_pair_order (contracts : SelectionContracts) (a b : DecimalKey × Usize)
    (wideA : a.1.coefficient.val.length ≤ 4) (wideB : b.1.coefficient.val.length ≤ 4)
    (lastA : ∀ w, a.1.coefficient.val.getLast? = some w → w.val ≠ 0)
    (lastB : ∀ w, b.1.coefficient.val.getLast? = some w → w.val ≠ 0) :
    OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd decimalOrd core.cmp.OrdUsize) a b
      ((compare (referenceValue a.1) (referenceValue b.1)).then (compare a.2.val b.2.val)) := by
  have compared := decimal_key_order contracts.decimalKey a.1 b.1 wideA wideB lastA lastB
  have partialRun : decimalOrd.partialOrdInst.partial_cmp a.1 b.1 =
      .ok (some (compare (referenceValue a.1) (referenceValue b.1))) := by
    change (do let o ← decimalOrd.cmp a.1 b.1; .ok (some o)) = _
    rw [compared, bind_tc_ok]
  exact tuple_agrees _ contracts.tuple.2.2 contracts.tuplePartial.2.2 contracts.tupleEq.2.2
    (decimal_eq_agrees contracts.decimalKey) usize_eq_agrees rfl a b _ _ compared partialRun rfl rfl

private theorem select_detailed (contracts : SelectionContracts) (xs : Slice Value) (ns : List Number)
    (numeric : NumericSlice xs ns) (positive : 0 < ns.length)
    (left : ns.length % 2 = 0 → LeftMax) (reads : WideReads ∨ ∀ n ∈ ns, IsNarrow n) :
    ∃ ys high low, SelectionWitness xs ns ys high low := by
  obtain ⟨it, refs, created, next, values, valid⟩ :=
    operands_preserve contracts.create contracts.next contracts.search xs ns numeric reads
  rw [contracts.create _, Result.ok.injEq] at created
  subst it
  let it : OperandMap := ⟨⟨xs, 0⟩, ()⟩
  have size : xs.len.val = refs.length := by
    have valueSize := congrArg List.length values
    simp only [List.length_map] at valueSize
    rw [Slice.len_val, valueSize]
    simpa using congrArg List.length (show xs.val = ns.map Value.Number from numeric)
  obtain ⟨a, inspected, summary⟩ := inspect_alignment operandIter it refs next valid
  obtain ⟨w, width, _⟩ := choose_width a refs summary
  have clone := clone_operands contracts.sliceClone contracts.clone it
  have finish {K : Type} (key : MedianKey K) (keyValue : K → ℚ)
      (entries : alloc.vec.Vec (K × Usize))
      (collected : middle_positions_loop key operandIter it a.minimum
        (alloc.vec.Vec.with_capacity (K × Usize) xs.len) = .ok entries)
      (data : entries.val.map (fun (k, i) => (keyValue k, i.val)) = (refs.map referenceValue).zipIdx)
      (exec : RootCall.feelite_decnum.fixed_exact.median.median_positions operandIter
        (RootCall.core.iter.adapters.map.Map.Insts.CoreCloneClone
          (RootCall.core.slice.iter.Iter.Insts.CoreCloneClone Value)
          median_pair.closure.Insts.CoreCloneClone)
        it xs.len = middle_positions key operandIter it xs.len a.minimum)
      (nth : SelectNthFor key.corecmpOrdInst)
      (ordered : ∀ x ∈ entries.val, ∀ y ∈ entries.val,
        OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd key.corecmpOrdInst core.cmp.OrdUsize) x y
          ((compare (keyValue x.1) (keyValue y.1)).then (compare x.2.val y.2.val)))
      (last : ns.length % 2 = 0 → LeftMaxFor key.corecmpOrdInst) :
      ∃ ys high low, SelectionWitness xs ns ys high low := by
    have lengths : entries.val.length = ns.length := by
      rw [values, List.map_map] at data
      simpa using congrArg List.length data
    obtain ⟨mp, ranked, pivot, low, call, perm, sorted, cut, highIndex, lowIndex⟩ :=
      rank_keys key (fun e => (keyValue e.1, e.2.val)) (fun _ => rfl)
        it xs.len a.minimum entries collected (lengths.symm ▸ positive) nth ordered
        (fun h => last (lengths ▸ h))
    rw [data, values, List.map_map] at perm
    exact read_rank xs ns numeric contracts.create pivot low mp highIndex lowIndex
      (exec.trans call) ranked perm sorted cut
  cases w with
  | Word =>
    obtain ⟨entries, collected, data⟩ := builds_word_keys it refs xs.len a next size inspected width valid
    apply finish _ (fun k : I64 => (k.val : ℚ) * 10 ^ a.minimum.val)
      entries collected data _ contracts.select.1 _ (fun h => (left h).1)
    · unfold median_positions
      rw [clone, Std.bind_ok, inspected, Std.bind_ok, width, Std.bind_ok]
    · exact fun x _ y _ => i64_pair_order contracts a.minimum x y
  | DoubleWord =>
    obtain ⟨entries, collected, data⟩ := builds_double_keys it refs xs.len a next size inspected width valid
    apply finish _ (fun k : I128 => (k.val : ℚ) * 10 ^ a.minimum.val)
      entries collected data _ contracts.select.2.1 _ (fun h => (left h).2.1)
    · unfold median_positions
      rw [clone, Std.bind_ok, inspected, Std.bind_ok, width, Std.bind_ok]
    · exact fun x _ y _ => i128_pair_order contracts a.minimum x y
  | EightWords =>
    let key := DecimalOrderKey.Insts.Feelite_decnumFixed_exactMedianMedianKey
    let initial := alloc.vec.Vec.with_capacity (DecimalKey × Usize) xs.len
    have empty : initial.val = [] := by simp [initial, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    obtain ⟨out, run, data, provenance⟩ := collect_keys key referenceValue a.minimum
      it refs initial next (by rw [empty, List.length_nil, Nat.zero_add, ← size]; scalar_tac)
      (fun x _ => ⟨x, rfl, rfl⟩)
    have good (e : DecimalKey × Usize) (mem : e ∈ out.val) :
        e.1.coefficient.val.length ≤ 4 ∧
        ∀ u, e.1.coefficient.val.getLast? = some u → u.val ≠ 0 := by
      rcases provenance e mem with old | ⟨x, input, built⟩
      · simp [empty] at old
      · change Result.ok x = Result.ok e.1 at built
        exact (Result.ok_injective built) ▸ valid x input
    apply finish key referenceValue out run (by simpa [empty] using data) _ contracts.select.2.2 _
      (fun h => (left h).2.2)
    · unfold median_positions
      rw [clone, Std.bind_ok, inspected, Std.bind_ok, width, Std.bind_ok]
    · intro x hx y hy
      exact decimal_pair_order contracts x y (good x hx).1 (good y hy).1 (good x hx).2 (good y hy).2

theorem select :
  SelectionContracts →
  ∀ (xs : Slice Value) (ns : List Number),
    NumericSlice xs ns → 0 < ns.length →
    (ns.length % 2 = 0 → LeftMax) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ vs ys high low, vs = ns.map stored ∧ Stable ns vs ys ∧
      median_pair xs = .ok (high, low) ∧ Balanced ys high low := by
  intro contracts xs ns numeric positive left reads
  obtain ⟨ys, high, low, result⟩ := select_detailed contracts xs ns numeric positive left reads
  exact ⟨ns.map stored, ys, high, low, rfl, result.stable, result.run, result.balanced⟩

theorem central :
  SelectionContracts →
  ∀ (xs : Slice Value) (ns : List Number),
    NumericSlice xs ns → 0 < ns.length →
    (ns.length % 2 = 0 → LeftMax) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ vs high low upper lowerValue, vs = ns.map stored ∧
      median_pair xs = .ok (high, low) ∧ Selected ns vs high low ∧
      ReadPair high low upper lowerValue ∧
      Middle (vs.map toRational) upper lowerValue ∧
      toRational upper ∈ vs.map toRational ∧
      (∀ v ∈ lowerValue, toRational v ∈ vs.map toRational) ∧
      (low = none ↔ ns.length % 2 = 1) := by
  intro contracts xs ns numeric positive left reads
  obtain ⟨ys, high, low, result⟩ := select_detailed contracts xs ns numeric positive left reads
  obtain ⟨indices, top, bot, order, cut, highAt, lowAt⟩ := result.selected
  obtain ⟨before, after, halves, shape⟩ := cut
  have length := order.1.length_eq
  rw [shape] at length
  simp only [List.length_append, List.length_cons, List.length_range, List.length_map] at length
  have highMem : toRational (stored high) ∈ (ns.map stored).map toRational :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? highAt))
  refine ⟨ns.map stored, high, low, stored high, low.map stored, rfl, result.run,
    result.selected, ?_, result.middle, highMem, ?_, ?_⟩
  · cases low
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, rfl⟩
  · intro v hv
    cases low with
    | none => simp at hv
    | some n =>
      have hv' : stored n = v := by simpa using hv
      subst v
      cases bot with
      | none => exact lowAt.elim
      | some i => exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? lowAt))
  · cases low <;> cases bot <;> simp_all <;> omega

theorem odd :
  SelectionContracts →
  ∀ (xs : Slice Value) (ns : List Number) (vs : List StoredValue) (digits : Nat),
    NumericSlice xs ns → vs = ns.map stored → ns.length % 2 = 1 →
    (∀ v ∈ vs, Fits digits (toRational v)) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ n v, median_pair xs = .ok (n, none) ∧ Selected ns vs n none ∧ stored n = v ∧
      Middle (vs.map toRational) v none ∧
      toRational v ∈ vs.map toRational ∧ Fits digits (toRational v) := by
  intro contracts xs ns vs digits numeric values parity fits reads
  subst vs
  obtain ⟨vs, high, low, upper, lowerValue, rfl, run, selected, read, mid, hm, _, isOdd⟩ :=
    central contracts xs ns numeric (by omega) (by omega) reads
  have empty := isOdd.mpr parity
  subst low
  cases lowerValue with
  | none =>
    have belongs : upper ∈ ns.map stored := by
      rw [← read.1]
      obtain ⟨ps, i, j, order, balanced, atIndex, low⟩ := selected
      exact List.mem_map_of_mem (List.mem_of_getElem? atIndex)
    exact ⟨high, upper, run, selected, read.1, mid, hm, fits upper belongs⟩
  | some v => exact read.2.elim

theorem even :
  SelectionContracts → LeftMax →
  ∀ (xs : Slice Value) (ns : List Number) (vs : List StoredValue) (digits : Nat),
    NumericSlice xs ns → vs = ns.map stored → 0 < ns.length → ns.length % 2 = 0 →
    (∀ v ∈ vs, Fits digits (toRational v)) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ high low upper lowerValue,
      median_pair xs = .ok (high, some low) ∧ Selected ns vs high (some low) ∧
      ReadPair high (some low) upper (some lowerValue) ∧
      Middle (vs.map toRational) upper (some lowerValue) ∧
      ∀ v ∈ [lowerValue, upper], Fits digits (toRational v) := by
  intro contracts mx xs ns vs digits numeric values pos parity fits reads
  subst vs
  obtain ⟨vs, high, low, upper, lowerValue, rfl, run, selected, read, mid, _, _, isOdd⟩ :=
    central contracts xs ns numeric pos (fun _ => mx) reads
  cases low with
  | none => exact False.elim (by have bad := isOdd.mp rfl; omega)
  | some low =>
    cases lowerValue with
    | none => exact read.2.elim
    | some l =>
      refine ⟨high, low, upper, l, run, selected, read, mid, ?_⟩
      obtain ⟨ps, i, j, order, balanced, highAt, lowAt⟩ := selected
      cases j with
      | none => exact lowAt.elim
      | some j =>
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · rw [← read.2]
          exact fits _ (List.mem_map_of_mem (List.mem_of_getElem? lowAt))
        · rw [← read.1]
          exact fits _ (List.mem_map_of_mem (List.mem_of_getElem? highAt))

theorem two :
  SelectionContracts → LeftMax →
  ∀ (xs : Slice Value) (a b : Number) (x y : StoredValue),
    NumericSlice xs [a, b] → stored a = x → stored b = y →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    median_pair xs = .ok
      (if toRational x ≤ toRational y then (b, some a) else (a, some b)) := by
  intro contracts left xs a b x y numeric ax by' reads
  subst x y
  have accepts : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := reads.imp_right (by
    intro h n mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact h.1
    · exact h.2)
  obtain ⟨ys, high, low, result⟩ :=
    select_detailed contracts xs [a, b] numeric (by simp) (fun _ => left) accepts
  obtain ⟨indices, top, bot, order, cut, highAt, lowAt⟩ := result.selected
  obtain ⟨before, after, same, shape⟩ := cut
  have size := order.1.length_eq
  simp only [List.length_range, List.length_map, List.length_cons, List.length_nil] at size
  have total := size
  rw [shape] at total
  simp only [List.length_append, List.length_cons] at total
  have someIndex : ∃ j, bot = some j := by
    cases bot with
    | none => simp at total; omega
    | some j => exact ⟨j, rfl⟩
  obtain ⟨j, rfl⟩ := someIndex
  have lengths : before.length = 0 ∧ after.length = 0 := by
    simp at total
    omega
  have indicesEq : indices = [j, top] := by simp [shape, List.length_eq_zero_iff.mp lengths.1, List.length_eq_zero_iff.mp lengths.2]
  rw [indicesEq] at order
  have all : [j, top].Perm [0, 1] := by simpa [List.range_succ] using order.1
  have first : j = 0 ∨ j = 1 := by simpa using all.mem_iff.mp (by simp : j ∈ [j, top])
  have last : top = 0 ∨ top = 1 := by simpa using all.mem_iff.mp (by simp : top ∈ [j, top])
  have differs : j ≠ top := by
    have unique : ([j, top] : List ℕ).Nodup := all.nodup_iff.mpr (by decide)
    simpa using unique
  cases low with
  | none => exact lowAt.elim
  | some n =>
    rcases first with rfl | rfl <;> rcases last with rfl | rfl
    · exact (differs rfl).elim
    · simp at highAt lowAt
      subst high n
      obtain ⟨v, w, getA, getB, compared⟩ := (List.pairwise_cons.mp order.2).1 1 (by simp)
      simp at getA getB
      subst v w
      have le : toRational (stored a) ≤ toRational (stored b) :=
        compared.elim le_of_lt (fun eq => le_of_eq eq.1)
      rw [ite_eq_left le]
      exact result.run
    · simp at highAt lowAt
      subst high n
      obtain ⟨v, w, getB, getA, compared⟩ := (List.pairwise_cons.mp order.2).1 0 (by simp)
      simp at getA getB
      subst v w
      have lt : toRational (stored b) < toRational (stored a) :=
        compared.elim id (fun h => False.elim (by omega))
      rw [ite_eq_right (not_le_of_gt lt)]
      exact result.run
    · exact (differs rfl).elim

end Feelite.MedianPair
