import JsonLeaves

namespace Feelite.JsonRows

open JsonLeaves

open Aeneas Aeneas.Std RenderExtract JsonExtract
open JsonExtract.json_wire (Writer Format)
open JsonExtract.json_interchange (write_value write_value_loop0)
open RenderExtract.value (Value Entry Collection)
open RenderExtract.alloc.rcs.arc (Arc)
open JsonWire (Run returned unit atom followedBy)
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

def closed (x : Fragment) (suffix : List Nat) :=
  append [] x suffix (complete [])

theorem follows {x y : Fragment} {first later : Writer → Run}
    (before : Writes x first) (after : Writes y later) :
    Writes (append [] x [] y) (followedBy first later) := by
  cases x with
  | mk d r =>
    cases r with
    | Ok u =>
      cases u
      simpa only [Writes, append, List.nil_append, List.append_nil] using JsonWire.concatenate before after
    | Err e =>
      simpa only [Writes, append, List.nil_append] using JsonWire.stops (b := later) before

def withChild (pre child post tail : Writer → Run) :=
  followedBy pre (followedBy child (followedBy post tail))

theorem join {p q ending : List Nat} {x y : Fragment} {pre child post tail : Writer → Run}
    (first : JsonWire.Writes p pre) (body : Writes x child)
    (last : JsonWire.Writes q post) (rest : Writes (closed y ending) tail) :
    Writes (closed (append p x q y) ending) (withChild pre child post tail) := by
  have h := follows (x := complete p) first (follows body (follows (x := complete q) last rest))
  have eq : append [] (complete p) [] (append [] x [] (append [] (complete q) [] (closed y ending))) =
      closed (append p x q y) ending := by
    rcases x with ⟨d, r⟩
    rcases y with ⟨s, u⟩
    cases r <;> cases u <;> simp [append, closed, complete, List.append_assoc]
  rwa [eq] at h

theorem joinRejected {p q ending : List Nat} {x y : Fragment} {pre child post tail : Writer → Run}
    (first : JsonWire.Writes p pre) (body : Writes x child) (reject : x.reply ≠ .Ok ()) :
    Writes (closed (append p x q y) ending) (withChild pre child post tail) := by
  rcases x with ⟨d, r⟩
  cases r with
  | Ok u => cases u; exact (reject rfl).elim
  | Err e =>
    simpa [Writes, withChild, closed, append] using JsonWire.concatenate first
      (JsonWire.stops (b := followedBy post tail) body)

def punct (b : Bool) (n : U8) (w : Writer) : Run :=
  if b then w.put (unit n) else returned (.Ok ()) w

theorem punctuation (lib : Library) (b : Bool) (n : U8) :
    JsonWire.Writes (if b then [n.val] else []) (punct b n) := by
  cases b
  · exact JsonWire.returns (.Ok ())
  · exact atom lib.buffer n

def comma (more : Bool) : List Nat := if more then [44] else []

def ending (f : Format) : List Nat := [93] ++ closeBytes f

def Items (f : Format) (more : Bool) (xs : List Value) (x : Fragment) :=
  ∀ it, Rows it more xs → Writes (closed x (ending f)) (fun w => write_value_loop0 it w f (tagged f))

theorem empty (lib : Library) (f : Format) (more : Bool) : Items f more [] (complete []) := by
  intro it h
  have run := JsonWire.concatenate (atom lib.buffer 93#u8) (closes lib f)
  unfold Writes closed complete append ending
  simp only [List.nil_append, List.append_nil]
  apply JsonWire.congr run
  intro w
  have endRow := done it h
  unfold advance at endRow
  rw [write_value_loop0.eq_1]
  simp only [endRow, Std.bind_ok, Std.uncurry_apply_pair, lift, followedBy, unit, closeRun, returned]
  split <;> rfl

theorem itemStep (f : Format) (it t : Cursor Value) (v : Value) (more : Bool)
    (read : advance it = .ok (some (it.count, v), t)) (sep : (it.count != 0#usize) = more) :
    (fun w => write_value_loop0 it w f (tagged f)) =
      withChild (punct more 44#u8) (fun w => write_value w v f) (punct false 93#u8)
        (fun w => write_value_loop0 t w f (tagged f)) := by
  funext w
  unfold advance at read
  rw [write_value_loop0.eq_1]
  cases more
  · have z : it.count = 0#usize := by simpa using sep
    simp [read, z, withChild, punct, followedBy, returned, lift,
      core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  · have nz : it.count ≠ 0#usize := by simpa using sep
    have z : it.count.val ≠ 0 := by simpa using nz
    simp [read, z, withChild, punct, followedBy, returned, unit, lift,
      core.result.Result.Insts.CoreOpsTry.branch]
    rfl

theorem item (lib : Library) (f : Format) (more : Bool) {v vs x y}
    (first : ValueWrites f v x) (rest : Items f true vs y) :
    Items f more (v :: vs) (append (comma more) x [] y) := by
  intro it h
  obtain ⟨t, read, later⟩ := next it h
  rw [itemStep f it t v more read h.2.1]
  exact join (punctuation lib more 44#u8) first (punctuation lib false 93#u8) (rest t later)

end
end Feelite.JsonRows
