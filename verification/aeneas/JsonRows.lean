import JsonLeaves

namespace Feelite.JsonRows

open JsonLeaves

open Aeneas Aeneas.Std RenderExtract JsonExtract
open JsonExtract.json_wire (Writer Format)
open JsonExtract.json_interchange (write_value JsonError)
open JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8Tuple (call)
open RenderExtract.value (Value Entry Collection)
open RenderExtract.alloc.rcs.arc (Arc)
open JsonWire (bytes unit atom)
open JsonNumbers (tagged)
open JsonLabels (tag)
open JsonUnicode (quoted)
open PublicClassificationSpecIndependent (Publishable signedValue Allowed)
open DecimalTextRenderingSpec (Plain)

noncomputable section

abbrev Cursor (T : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)

abbrev advance {T : Type} := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorSliceIter T)

def Rows {T : Type} (it : Cursor T) (more : Bool) (xs : List T) :=
  it.count.val = it.iter.i ∧ (it.count != 0#usize) = more ∧ it.iter.slice.val.drop it.iter.i = xs

def initial {T : Type} (s : Slice T) : Cursor T := ⟨⟨s, 0⟩, 0#usize⟩

theorem start {T : Type} (lib : Library) (c : Collection T) :
    ∃ s, c.as_slice = .ok s ∧ Rows (initial s) false c.rows.val.rows.val := by
  refine ⟨RenderContainers.slice c, ?_, ?_⟩
  · simp only [Collection.as_slice, lib.view, Std.bind_ok, RenderContainers.slice]
  · exact ⟨rfl, by simp [initial], by simp [initial, RenderContainers.slice, alloc.vec.Vec.deref, Slice.from_val]⟩

theorem done {T : Type} (it : Cursor T) {more} (h : Rows it more []) :
    advance it = .ok (none, it) := by
  have l := congrArg List.length h.2.2
  rw [List.length_drop, List.length_nil] at l
  have stop : ¬it.iter.i < it.iter.slice.val.length := by omega
  simp [advance, core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next, stop]

theorem next {T : Type} (it : Cursor T) {more x xs} (h : Rows it more (x :: xs)) :
    ∃ t, advance it = .ok (some (it.count, x), t) ∧ Rows t true xs := by
  obtain ⟨off, _, rows⟩ := h
  have available : it.iter.i < it.iter.slice.val.length := by
    have eq := congrArg List.length rows
    rw [List.length_drop, List.length_cons] at eq
    omega
  have hd := congrArg List.head? rows
  have same : it.iter.slice.val[it.iter.i] = x := by simpa [List.head?_drop, available] using hd
  have max := it.iter.slice.property
  obtain ⟨n, hn, val⟩ := DivisionProof.checked
    (Usize.add_spec (x := it.count) (y := 1#usize) (by simp; omega))
  refine ⟨⟨{it.iter with i := it.iter.i + 1}, n⟩, ?_, ?_, ?_, ?_⟩
  · simp [advance, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, available, hn]
    exact same
  · simp [val, off]
  · have nz : n ≠ 0#usize := by scalar_tac
    simp [nz]
  · change it.iter.slice.val.drop (it.iter.i + 1) = xs
    rw [← List.drop_drop, rows]
    rfl

def append (p : List Nat) (x : Fragment) (q : List Nat) (y : Fragment) : Fragment :=
  match x.reply with
  | .Ok _ => ⟨p ++ x.data ++ q ++ y.data, y.reply⟩
  | .Err e => ⟨p ++ x.data, .Err e⟩

def Puts (p : List Nat) (run : Writer → Result Writer) : Prop :=
  ∀ w, (bytes w).length + p.length ≤ Usize.max →
    ∃ v, run w = .ok v ∧ bytes v = bytes w ++ p

def withChild (pre : Writer → Result Writer) (child : Writer → Run)
    (post : Writer → Result Writer) (tail : Writer → Run) (w : Writer) : Run := do
  let a ← pre w
  let pair ← child a
  match pair.1 with
  | .Ok _ =>
    let c ← post pair.2
    tail c
  | .Err e => .ok (.Err e, pair.2)

theorem join {p q x y pre child post tail}
    (h₁ : Puts p pre) (h₂ : Writes x child) (h₃ : Puts q post) (h₄ : Writes y tail) :
    Writes (append p x q y) (withChild pre child post tail) := by
  intro w room
  cases x with
  | mk d r =>
    cases r with
    | Ok u =>
      simp only [append, List.length_append] at room
      obtain ⟨a, runA, ba⟩ := h₁ w (by omega)
      obtain ⟨b, runB, bb⟩ := h₂ a (by rw [ba, List.length_append]; dsimp; omega)
      obtain ⟨c, runC, bc⟩ := h₃ b (by simp only [bb, ba, List.length_append]; omega)
      obtain ⟨v, runV, bv⟩ := h₄ c (by simp only [bc, bb, ba, List.length_append]; omega)
      refine ⟨v, ?_, ?_⟩
      · simp only [withChild, runA, runB, Std.bind_ok, runC, runV, append]
      · simp only [bv, bc, bb, ba, append, List.append_assoc]
    | Err e =>
      simp only [append, List.length_append] at room
      obtain ⟨a, runA, ba⟩ := h₁ w (by omega)
      obtain ⟨b, runB, bb⟩ := h₂ a (by rw [ba, List.length_append]; dsimp; omega)
      refine ⟨b, ?_, ?_⟩
      · simp only [withChild, runA, runB, Std.bind_ok, append]
      · simp only [bb, ba, append, List.append_assoc]

def punct (b : Bool) (n : U8) (w : Writer) := if b then w.put (unit n) else .ok w

theorem punctuation (b : Bool) (n : U8) : Puts (if b then [n.val] else []) (punct b n) := by
  intro w room
  cases b
  · exact ⟨w, rfl, (List.append_nil _).symm⟩
  · exact atom w n room

theorem forward (T : Type) (e : JsonError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame JsonError) (.Err e) = .ok (.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_tc_eq, Std.bind_ok]

open JsonExtract.json_interchange (write_value_loop0 write_value_loop1 write_value_loop2)

def comma (more : Bool) : List Nat := if more then [44] else []

def Items (f : Format) (more : Bool) (xs : List Value) (x : Fragment) :=
  ∀ it, Rows it more xs → Writes x (fun w => write_value_loop0 it w f)

theorem empty (f : Format) (more : Bool) : Items f more [] (complete []) := by
  intro it h w _
  refine ⟨w, ?_, (List.append_nil _).symm⟩
  have endRow := done it h
  unfold advance at endRow
  unfold write_value_loop0
  simp only [endRow, Std.bind_ok, Std.uncurry_apply_pair, complete]

theorem itemStep (f : Format) (it t : Cursor Value) (v : Value) (more : Bool)
    (read : advance it = .ok (some (it.count, v), t)) (sep : (it.count != 0#usize) = more) :
    (fun w => write_value_loop0 it w f) =
      withChild (punct more 44#u8) (fun w => write_value w v f) (punct false 93#u8)
        (fun w => write_value_loop0 t w f) := by
  funext w
  unfold advance at read
  conv => lhs; unfold write_value_loop0
  simp only [read, Std.bind_ok, Std.uncurry_apply_pair, sep, lift, withChild, punct, unit,
    Bool.false_eq_true, ite_false]
  congr 1
  funext a
  congr 1
  funext pair
  rcases pair with ⟨r, b⟩
  cases r <;> simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_ok, forward]

theorem item (f : Format) (more : Bool) {v vs x y}
    (first : ValueWrites f v x) (rest : Items f true vs y) :
    Items f more (v :: vs) (append (comma more) x [] y) := by
  intro it h
  obtain ⟨t, read, later⟩ := next it h
  rw [itemStep f it t v more read h.2.1]
  exact join (punctuation more 44#u8) first (punctuation false 93#u8) (rest t later)

end
end Feelite.JsonRows
