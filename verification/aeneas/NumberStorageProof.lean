import NumberStorageSpec

namespace Feelite.NumberStorageProof

open Aeneas Aeneas.Std RestatementView NumberStorageSpec
open feelite.number
open feelite.feelite_decnum.fixed_exact.normalized

private theorem flags_run (negative : Bool) (domain : Classification) :
    NarrowFlags.new negative domain = .ok (narrowFlags negative domain) := by
  cases negative <;> cases domain with
  | Ok u => cases u; rfl
  | Err e => cases e <;> rfl

private theorem fields_of_flags (negative : Bool) (domain : Classification) :
    narrowNegative (narrowFlags negative domain) = negative ∧
      narrowDomain (narrowFlags negative domain) = domain := by
  cases negative <;> cases domain with
  | Ok u => cases u; exact ⟨rfl, rfl⟩
  | Err e => cases e <;> exact ⟨rfl, rfl⟩

private theorem words4 {words : List U64} (len : words.length = 4) :
    ∃ a b c e, words = [a, b, c, e] := by
  match words with
  | a :: b :: c :: e :: rest =>
    have : rest.length = 0 := by simp only [List.length_cons] at len; omega
    rw [List.length_eq_zero_iff.mp this]
    exact ⟨a, b, c, e, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] => simp at len

theorem selected : Selected := by
  intro convert d domain
  obtain ⟨a, b, c, e, words⟩ := words4 d.coefficient.property
  have index (i : Usize) (hi : i.val < 4) :
      Array.index_usize d.coefficient i = .ok ([a, b, c, e][i.val]'(by simpa using hi)) := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, words, List.getElem?_eq_getElem]
  have read0 : Array.index_usize d.coefficient 0#usize = .ok a := index _ (by decide)
  have read1 : Array.index_usize d.coefficient 1#usize = .ok b := index _ (by decide)
  have read2 : Array.index_usize d.coefficient 2#usize = .ok c := index _ (by decide)
  have read3 : Array.index_usize d.coefficient 3#usize = .ok e := index _ (by decide)
  have select :
      SelectsNarrow d ↔ c = 0#u64 ∧ e = 0#u64 ∧
        (-(2 ^ 31 : Int) ≤ d.exponent.val ∧ d.exponent.val < 2 ^ 31) := by
    simp [SelectsNarrow, words]
  rcases convert d.exponent with ⟨fits, exceeds⟩
  have wide (hn : ¬ SelectsNarrow d)
      (hr : NumberStorage.select d domain = .ok (.Wide ⟨d, domain⟩)) :
      ∃ storage, NumberStorage.select d domain = .ok storage ∧
        placeResult storage = encode (d, domain) ∧ storageFields storage = (d, domain) ∧
        (SelectsNarrow d ↔ ∃ n, storage = .Narrow n) :=
    ⟨.Wide ⟨d, domain⟩, hr, by simp [encode, hn, placeResult], rfl, by simp [hn]⟩
  by_cases he : -(2 ^ 31 : Int) ≤ d.exponent.val ∧ d.exponent.val < 2 ^ 31
  · obtain ⟨x, hx, hv⟩ := fits he
    by_cases hc : c = 0#u64
    · by_cases hd : e = 0#u64
      · have hn := select.mpr ⟨hc, hd, he⟩
        let n : NarrowNumber := ⟨narrowFlags d.negative domain, x, Array.make 2#usize [a,b]⟩
        have hbits : x = ⟨BitVec.ofInt 32 d.exponent.val⟩ := by
          apply IScalar.eq_of_val_eq
          rw [← hv]
          exact (IScalar.ofInt_val_eq x.hBounds).symm
        refine ⟨.Narrow n, ?_, ?_, ?_, ⟨fun _ => ⟨n, rfl⟩, fun _ => hn⟩⟩
        · simp only [NumberStorage.select, hx, read2, read3, hc, hd, Std.bind_ok]
          change Std.bind (Array.index_usize d.coefficient 0#usize) (fun lo =>
            Std.bind (Array.index_usize d.coefficient 1#usize) (fun hi =>
              Std.bind (NarrowNumber.new (Array.make 2#usize [lo, hi]) x d.negative domain)
                (fun nn => .ok (Repr.Narrow nn : NumberStorage)))) = _
          simp only [read0, read1, NarrowNumber.new, flags_run, Std.bind_ok, n]
        · simp [encode, hn, words, hbits, n, placeResult]
        · obtain ⟨negative, classification⟩ := fields_of_flags d.negative domain
          have coeff :
              Array.make 4#usize ((Array.make 2#usize [a,b]).val ++ [0#u64,0#u64]) =
                d.coefficient := by
            apply Aeneas.Std.Array.ext
            change [a, b, 0#u64, 0#u64] = d.coefficient.val
            rw [words, hc, hd]
          have exponent : (⟨BitVec.ofInt 64 x.val⟩ : I64) = d.exponent := by
            rw [hv]
            apply IScalar.eq_of_val_eq
            exact IScalar.ofInt_val_eq d.exponent.hBounds
          simp only [storageFields, narrowFields, n, coeff, exponent, negative, classification]
      · apply wide (fun hn => hd (select.mp hn).2.1)
        simp only [NumberStorage.select, hx, read2, read3, hc, Std.bind_ok]
        change (match e with | 0#64#uscalar => _ | _ => _) = _
        split
        · exact (hd rfl).elim
        · rfl
    · apply wide (fun hn => hc (select.mp hn).1)
      simp only [NumberStorage.select, hx, read2, Std.bind_ok]
      split
      · exact (hc rfl).elim
      · rfl
  · obtain ⟨err, hx⟩ := exceeds he
    apply wide (fun hn => he (select.mp hn).2.2)
    simp only [NumberStorage.select, hx, read2, Std.bind_ok]
    split
    · simp only [read3, Std.bind_ok]
      split <;> rfl
    · rfl

theorem encoded_fields (exponent : PublicClassificationSpec.I64ToI32Contract) (d : FixedExactDecimal)
    (classification : Classification) : stored (encode (d, classification)) = (d, classification) := by
  obtain ⟨storage, _, encoded, fields, _⟩ := selected exponent d classification
  rw [← encoded, ← fields]
  cases storage <;> rfl

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private abbrev Slots := Array (Option Pointer) 8#usize
private abbrev Stored := Pointer × Slots × Usize

theorem bind_returned {α β : Type} {m : Result α} {f : α → Result β} {r : β}
    (h : Std.bind m f = .ok r) : ∃ x, m = .ok x ∧ f x = .ok r := by
  cases hm : m with
  | ret x =>
    have hx : m = .ok x := hm
    rw [hx, Std.bind_ok] at h
    exact ⟨x, rfl, h⟩
  | vis e k =>
    have hv : m = .vis e k := hm
    rw [hv, Std.bind_vis] at h
    have total := (WP.spec_ok r (p := fun _ => True)).2 trivial
    rw [← h] at total
    exact ((WP.spec_vis _ _).mp total).elim
  | div =>
    rw [hm, Std.bind_div] at h
    have total := (WP.spec_ok r (p := fun _ => True)).2 trivial
    rw [← h] at total
    exact (WP.spec_div.mp total).elim

private theorem run_bind {α β : Type} {C : Prop} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (first : Run C m P) (rest : ∀ x, P x → Run C (f x) Q) :
    Run C (Std.bind m f) Q := by
  constructor
  · intro r hr
    obtain ⟨x, hx, hf⟩ := bind_returned hr
    exact (rest x (first.1 x hx)).1 r hf
  · intro c
    obtain ⟨x, hx⟩ := first.2 c
    obtain ⟨r, hr⟩ := (rest x (first.1 x hx)).2 c
    exact ⟨r, by rw [hx, Std.bind_ok, hr]⟩

private theorem run_ok {α : Type} {C : Prop} {x : α} {P : α → Prop} (hx : P x) :
    Run C (.ok x) P :=
  ⟨fun _ eq => Result.ok_injective eq ▸ hx, fun _ => ⟨x, rfl⟩⟩

private theorem next_index (i : Usize) (hi : i.val < 8) :
    ∃ j k : Usize, (i + 1#usize : Result Usize) = .ok j ∧
      (j % 8#usize : Result Usize) = .ok k ∧ k.val = (i.val + 1) % 8 := by
  obtain ⟨j, added, vj⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain ⟨k, reduced, vk⟩ := checked (Usize.rem_spec j (y := 8#usize) (by decide))
  exact ⟨j, k, added, reduced, by rw [vk, vj]; rfl⟩

private theorem read_slot (a : Slots) (i : Usize) {p : Option Pointer}
    (h : a.val[i.val]? = some p) :
    Array.index_mut_usize a i = .ok (p, a.set i) := by
  simp [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, h]

private theorem new_run (orig : WideSlots) (w : WideNumber) (h : StoreValue)
    (unavailable : ¬ Reusable orig) :
    Run (StoreReturnsAt orig w) (newWide w) (· = ⟨w⟩) :=
  ⟨h.2.1 w, fun returns => returns.2 unavailable⟩

private theorem clone_run (orig : WideSlots) (w : WideNumber) (h : StoreValue) :
    Run (StoreReturnsAt orig w) (cloneWide ⟨w⟩) (· = ⟨w⟩) :=
  ⟨h.2.2 ⟨w⟩, fun returns => returns.1⟩

private def cycle (s : WideSlots) : List (Option Pointer) :=
  s.slots.val.drop s.next.val ++ s.slots.val.take s.next.val

private theorem cycle_get (s : WideSlots) (valid : ValidSlots s) (j : Nat) (hj : j < 8) :
    (cycle s)[j]? = s.slots.val[(s.next.val + j) % 8]? := by
  have len : s.slots.val.length = 8 := s.slots.property
  have start : s.next.val < 8 := valid
  unfold cycle
  by_cases before : j < 8 - s.next.val
  · rw [List.getElem?_append_left (by rw [List.length_drop, len]; exact before), List.getElem?_drop]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have offset : j - (8 - s.next.val) < s.next.val := by omega
    rw [List.getElem?_append_right (by rw [List.length_drop, len]; omega), List.length_drop, len,
      List.getElem?_take_of_lt offset]
    congr 1
    omega

private def Blocked (s : WideSlots) (j : Nat) : Prop :=
  ∃ p back, (cycle s)[j]? = some (some p) ∧ getMut p = .ok (none, back)

private theorem unavailable_at_empty (s : WideSlots) (j : Nat)
    (before : ∀ k < j, Blocked s k) (empty : (cycle s)[j]? = some none) :
    ¬ Reusable s := by
  rintro ⟨k, p, value, back, atIndex, prefixOk, getsSome⟩
  change (cycle s)[k]? = some (some p) at atIndex
  rcases lt_trichotomy k j with less | equal | greater
  · obtain ⟨q, back', hq, no⟩ := before k less
    have same : q = p := Option.some.inj (Option.some.inj (hq.symm.trans atIndex))
    rw [same] at no
    have impossible := Result.ok_injective (no.symm.trans getsSome)
    cases congrArg Prod.fst impossible
  · subst k
    rw [empty] at atIndex
    cases atIndex
  · obtain ⟨q, hq⟩ := prefixOk j greater
    change (cycle s)[j]? = some (some q) at hq
    rw [empty] at hq
    cases hq

private theorem unavailable_after_cycle (s : WideSlots)
    (before : ∀ k < 8, Blocked s k) :
    ¬ Reusable s := by
  rintro ⟨j, p, value, back, atIndex, _, getsSome⟩
  have len : (cycle s).length = 8 := by
    unfold cycle
    rw [List.length_append, List.length_drop, List.length_take, s.slots.property,
      show (8#usize).val = 8 from rfl]
    omega
  have lt : j < 8 := by
    change (cycle s)[j]? = some (some p) at atIndex
    by_contra! out
    rw [List.getElem?_eq_none (by omega)] at atIndex
    cases atIndex
  obtain ⟨q, back', hq, no⟩ := before j lt
  change (cycle s)[j]? = some (some p) at atIndex
  have same : q = p := Option.some.inj (Option.some.inj (hq.symm.trans atIndex))
  rw [same] at no
  have impossible := Result.ok_injective (no.symm.trans getsSome)
  cases congrArg Prod.fst impossible

private theorem loop_trace (orig : WideSlots) (w : WideNumber) (content : StoreValue)
    (valid : ValidSlots orig) (j : Nat) (remaining : j < 8)
    (i : Usize) (index : i.val = (orig.next.val + j) % 8) (a : Slots)
    (prior : ∀ k < j, Blocked orig k)
    (same : ∀ k, j ≤ k → k < 8 →
      a.val[(orig.next.val + k) % 8]? = (cycle orig)[k]?) :
    Run (StoreReturnsAt orig w) (WideSlots.store_loop i a w 8#usize orig.next)
      (fun (p, _, next) => p = ⟨w⟩ ∧ next.val < 8) := by
  have start : orig.next.val < 8 := valid
  have hi : i.val < 8 := by rw [index]; exact Nat.mod_lt _ (by decide)
  have ha : i.val < a.val.length := by rw [a.property]; exact hi
  let ptr := a.val[i.val]
  have element : a.val[i.val]? = some ptr := List.getElem?_eq_getElem ha
  have cell : (cycle orig)[j]? = some ptr := by
    rw [← same j le_rfl remaining, ← index]
    exact element
  obtain ⟨inc, next, addRun, modRun, vnext⟩ := next_index i hi
  have nextIndex : next.val = (orig.next.val + (j + 1)) % 8 := by
    rw [vnext, index]
    omega
  have nextValid : next.val < 8 := by rw [nextIndex]; exact Nat.mod_lt _ (by decide)
  have wrapped : next = orig.next ↔ j + 1 = 8 := by
    rw [UScalar.eq_equiv, nextIndex]
    omega
  rw [WideSlots.store_loop, Std.loop.eq_1]
  simp only [Std.uncurry_apply_pair, WideSlots.store_loop.body, read_slot a i element, Std.bind_ok]
  cases ptrRun : ptr with
  | none =>
    rw [ptrRun] at cell
    simp only [addRun, modRun, Std.bind_ok, Std.bind_assoc]
    apply run_bind (new_run orig w content (unavailable_at_empty orig j prior cell))
    intro p hp
    subst p
    apply run_bind (clone_run orig w content)
    intro q _
    have guard : i < 8#usize := hi
    obtain ⟨⟨v, back⟩, read, _⟩ := checked
      (Array.index_mut_usize_spec (a.set i none) i (by simpa [Array.length_eq] using hi))
    obtain ⟨out, updated, _⟩ := checked
      (Array.update_spec (back v) i (some q) (by simpa [Array.length_eq] using hi))
    simp only [massert, guard, ite_true, read, updated, Std.bind_ok, Std.uncurry_apply_pair]
    exact run_ok ⟨rfl, nextValid⟩
  | some p =>
    rw [ptrRun] at cell
    obtain ⟨⟨opt, back⟩, getRun, backSpec⟩ := content.1 p
    unfold getMut at getRun
    simp only [getRun, Std.bind_ok, Std.uncurry_apply_pair]
    cases opt with
    | some old =>
      have replacement := (backSpec old back rfl).2 w
      simp only [addRun, modRun, Std.bind_ok, replacement, Std.bind_assoc]
      have copied : Run (StoreReturnsAt orig w) (cloneWide ⟨w⟩) (· = ⟨w⟩) :=
        ⟨content.2.2 ⟨w⟩, fun returns => returns.1⟩
      exact run_bind copied (fun q hq => run_ok ⟨hq, nextValid⟩)
    | none =>
      have here : Blocked orig j := ⟨p, back, cell, getRun⟩
      have scanned : ∀ k < j + 1, Blocked orig k := by
        intro k hk
        by_cases eq : k = j
        · exact eq.symm ▸ here
        · exact prior k (by omega)
      simp only [addRun, modRun, Std.bind_ok]
      by_cases wrap : next = orig.next
      · have last := wrapped.mp wrap
        obtain ⟨sinc, following, sAdd, sRem, vfollowing⟩ := next_index orig.next start
        have followingValid : following.val < 8 := by rw [vfollowing]; exact Nat.mod_lt _ (by decide)
        simp only [wrap, ite_true, sAdd, sRem, Std.bind_ok, Std.bind_assoc]
        have unavailable := unavailable_after_cycle orig (by simpa only [last] using scanned)
        apply run_bind (new_run orig w content unavailable)
        intro p hp
        subst p
        apply run_bind (clone_run orig w content)
        intro q _
        have guard : orig.next < 8#usize := start
        obtain ⟨⟨v, write⟩, read, _⟩ := checked
          (Array.index_mut_usize_spec (a.set i (some (back none))) orig.next
            (by simpa [Array.length_eq] using start))
        obtain ⟨out, updated, _⟩ := checked
          (Array.update_spec (write v) orig.next (some q) (by simpa [Array.length_eq] using start))
        simp only [massert, guard, ite_true, read, updated, Std.bind_ok, Std.uncurry_apply_pair]
        exact run_ok ⟨rfl, followingValid⟩
      · have more : j + 1 < 8 := by have := mt wrapped.mpr wrap; omega
        simp only [wrap, ite_false, Std.bind_ok]
        apply loop_trace orig w content valid (j + 1) more next nextIndex
          (a.set i (some (back none))) scanned
        intro k hk h8
        have distinct : (orig.next.val + k) % 8 ≠ i.val := by
          rw [index]
          omega
        rw [Array.set_val_eq, List.getElem?_set_ne (Ne.symm distinct)]
        exact same k (by omega) h8
termination_by 8 - j
decreasing_by omega

theorem wide_slots_store : NumberStorageSpec.WideSlotsStore := by
  intro content slots w valid
  have count : Slice.len slots.slots.to_slice = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, slots.slots.property]
  have start : slots.next.val < 8 := valid
  have firstIndex : slots.next.val = (slots.next.val + 0) % 8 := by
    simp [Nat.mod_eq_of_lt start]
  have initial : ∀ k, (0 : Nat) ≤ k → k < 8 →
      slots.slots.val[(slots.next.val + k) % 8]? = (cycle slots)[k]? := by
    intro k _ hk
    exact (cycle_get slots valid k hk).symm
  have loop := loop_trace slots w content valid 0 (by decide) slots.next firstIndex slots.slots
    (fun k contradiction => by omega) initial
  simp only [WideSlots.store, Std.lift, Std.bind_ok, count]
  exact run_bind loop (fun _ facts => run_ok facts)

theorem run_map {α β : Type} {m : Result α} {returns : Prop}
    {post : α → Prop} {f : α → β} {out : β → Prop}
    (h : Run returns m post) (preserves : ∀ x, post x → out (f x)) :
    Run returns (Std.bind m (fun x => .ok (f x))) out :=
  run_bind h (fun x hx => run_ok (preserves x hx))

theorem place_of_wide_slots_store (store : WideSlotsStore) : Place := by
  constructor
  · intro n slots
    rfl
  · intro content w slots valid
    change Run (StoreReturnsAt slots w)
      (Std.bind (WideSlots.store slots w) (fun (p, out) => .ok ((Repr.Wide p : Number), out)))
      (fun (n, out) => n = (Repr.Wide ⟨w⟩ : Number) ∧ ValidSlots out)
    exact run_map (store content slots w valid) (fun _ h => ⟨congrArg Repr.Wide h.1, h.2⟩)

theorem from_exact_of_place (place : Place) : FromExact := by
  intro classifier exponent slots d valid content
  obtain ⟨classification, allowed, classify⟩ := classifier d.coefficient d.exponent
  obtain ⟨storage, select, encodeEq, fields, width⟩ := selected exponent d classification
  unfold Number.from_exact
  simp only [classify, Std.bind_ok, select]
  cases storage with
  | Narrow n =>
    rw [place.1]
    exact ⟨fun out run => Result.ok_injective run ▸
      ⟨classification, encodeEq, valid, classify, allowed⟩, fun _ => ⟨_, rfl⟩⟩
  | Wide w =>
    have wide : ¬ SelectsNarrow d := by
      intro narrow
      obtain ⟨_, impossible⟩ := width.mp narrow
      cases impossible
    have hw : w = ⟨d, classification⟩ := by
      cases w
      cases fields
      rfl
    subst w
    obtain ⟨post, returns⟩ := place.2 (content wide) ⟨d, classification⟩ slots valid
    refine ⟨?_, ?_⟩
    · intro out hx
      obtain ⟨same, validOut⟩ := post out hx
      exact ⟨classification, same.trans encodeEq, validOut, classify, allowed⟩
    · intro h
      rcases h with h | ⟨r, hr, returnsAt⟩
      · exact (wide h).elim
      · have same := Result.ok_injective (hr.symm.trans classify)
        exact returns (same ▸ returnsAt)

theorem place : Place := place_of_wide_slots_store wide_slots_store

theorem from_exact : FromExact := from_exact_of_place place

#print axioms selected
#print axioms wide_slots_store
#print axioms place
#print axioms from_exact

end Feelite.NumberStorageProof
