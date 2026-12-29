import JsonContainers
import RestatementView

namespace Feelite.JsonNested

open RenderExtract.value (Value Entry Collection)

mutual
  inductive NumberLeaves : Value → List feelite.number.Number → Prop where
    | scalar (v : Value) :
        (match v with | .Number _ | .List _ | .Context _ => False | _ => True) →
        NumberLeaves v []
    | number (n : feelite.number.Number) : NumberLeaves (.Number n) [n]
    | list (items : Collection Value) {ns} :
        ChildNumberLeaves items.rows.val.rows.val ns → NumberLeaves (.List items) ns
    | context (fields : Collection Entry) {ns} :
        ChildNumberLeaves (fields.rows.val.rows.val.map (·.value)) ns → NumberLeaves (.Context fields) ns

  inductive ChildNumberLeaves : List Value → List feelite.number.Number → Prop where
    | nil : ChildNumberLeaves [] []
    | cons {v vs ns ms} :
        NumberLeaves v ns → ChildNumberLeaves vs ms → ChildNumberLeaves (v :: vs) (ns ++ ms)
end

end Feelite.JsonNested

namespace Feelite.JsonTree

open JsonContainers
open RenderSpelling (Part)
open RenderText (Bytes)

open JsonRows

open JsonLeaves
open JsonNested (NumberLeaves ChildNumberLeaves)
open RestatementView (stored IsNarrow WideReads)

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

inductive Shape : Part → Nat → Nat → Prop where
  | null : Shape (.value .Null) 1 1
  | boolean (b) : Shape (.value (.Boolean b)) 1 1
  | string {a : Arc Str} {s} : Bytes a.val s → Shape (.value (.String a)) 1 a.val.val.length
  | number {n : feelite.number.Number} : Allowed (signedValue (stored n).1) (stored n).2 →
      Shape (.value (.Number n)) 1 41
  | list {c : Collection Value} {i b} : Shape (.items false c.rows.val.rows.val) i b →
      Shape (.value (.List c)) (i+1) b
  | context {c : Collection Entry} {i b} : Shape (.fields false c.rows.val.rows.val) i b →
      Shape (.value (.Context c)) (i+1) b
  | noItems (more) : Shape (.items more []) 0 0
  | noFields (more) : Shape (.fields more []) 0 0
  | item {more v vs i b j d} : Shape (.value v) i b → Shape (.items true vs) j d →
      Shape (.items more (v :: vs)) (i+j) (b+d)
  | field {more} {e : Entry} {es s i b j d} : Bytes e.name.val s →
      Shape (.value e.value) i b → Shape (.fields true es) j d →
      Shape (.fields more (e :: es)) (i+j) (e.name.val.val.length+b+d)

inductive Spells (f : Format) : Part → Fragment → Prop where
  | null : Spells f (.value .Null) (complete (nullBytes f))
  | boolean (b) : Spells f (.value (.Boolean b)) (complete (booleanBytes f b))
  | string {a : Arc Str} {s} : Bytes a.val s →
      Spells f (.value (.String a)) (complete (stringBytes f s))
  | number {n : feelite.number.Number} {digits} :
      Publishable (signedValue (stored n).1) → Plain (signedValue (stored n).1) digits →
      Spells f (.value (.Number n)) (complete (numeric f digits))
  | rejected {n : feelite.number.Number} {d} :
      ¬ Publishable (signedValue (stored n).1) → (stored n).2 = .Err d →
      Spells f (.value (.Number n)) ⟨introBytes f JsonLabels.number, .Err (JsonNumbers.failure d)⟩
  | list {c : Collection Value} {x} : Spells f (.items false c.rows.val.rows.val) x →
      Spells f (.value (.List c)) (enclose f listTag 91 93 x)
  | context {c : Collection Entry} {x} : Spells f (.fields false c.rows.val.rows.val) x →
      Spells f (.value (.Context c)) (enclose f contextTag (left f).val (right f).val x)
  | noItems (more) : Spells f (.items more []) (complete [])
  | noFields (more) : Spells f (.fields more []) (complete [])
  | item {more v vs x y} : Spells f (.value v) x → Spells f (.items true vs) y →
      Spells f (.items more (v :: vs)) (append (comma more) x [] y)
  | field {more} {e : Entry} {es s x y} : Bytes e.name.val s →
      Spells f (.value e.value) x → Spells f (.fields true es) y →
      Spells f (.fields more (e :: es)) (append (JsonFields.keyBytes f more s) x (closeBytes f) y)

def WritesPart (f : Format) (p : Part) (x : Fragment) : Prop :=
  match p with
  | .value v => ValueWrites f v x
  | .items more vs => Items f more vs x
  | .fields more es => JsonFields.Fields f more es x

def edge : Part → Nat
  | .value _ => 6
  | _ => 0

theorem size (p : List Nat) (x : Fragment) (q : List Nat) (y : Fragment) :
    (append p x q y).data.length ≤ p.length + x.data.length + q.length + y.data.length := by
  unfold append
  split <;> simp only [List.length_append] <;> omega

def PartLeaves (p : Part) (ns : List feelite.number.Number) : Prop :=
  match p with
  | .value v => NumberLeaves v ns
  | .items _ vs => ChildNumberLeaves vs ns
  | .fields _ es => ChildNumberLeaves (es.map (·.value)) ns

def GoodDomain (n : feelite.number.Number) : Prop := (stored n).2 = .Ok ()

def WideBeforeRejection (ns : List feelite.number.Number) : Prop :=
  ∃ before n after, ns = before ++ n :: after ∧
    (∀ m ∈ before, GoodDomain m) ∧ ¬ IsNarrow n

private theorem reads_first {ns ms : List feelite.number.Number}
    (read : WideBeforeRejection (ns ++ ms) → WideReads) : WideBeforeRejection ns → WideReads := by
  rintro ⟨before, n, after, rfl, good, wide⟩
  exact read ⟨before, n, after ++ ms, by simp [List.append_assoc], good, wide⟩

private theorem reads_rest {ns ms : List feelite.number.Number}
    (read : WideBeforeRejection (ns ++ ms) → WideReads)
    (good : ∀ n ∈ ns, GoodDomain n) : WideBeforeRejection ms → WideReads := by
  rintro ⟨before, n, after, rfl, prior, wide⟩
  refine read ⟨ns ++ before, n, after, by simp [List.append_assoc], ?_, wide⟩
  intro m hm
  exact (List.mem_append.mp hm).elim (good m) (prior m)

private theorem plain_stored (d : PublicClassificationSpecIndependent.Decimal) (fits : Publishable (signedValue d)) :
    ∃ digits, Plain (signedValue d) digits := by
  by_cases zero : PublicClassificationSpec.coefficientValue d.coefficient = 0
  · exact ⟨[48], .inl ⟨DecimalTextRenderingDigits.signed_zero zero, rfl⟩⟩
  · exact ⟨_, (DecimalTextRenderingDomain.public_placement zero fits).2⟩

private theorem join_rejected {p q x y pre child post tail}
    (start : Puts p pre) (first : Writes x child) (rejected : x.reply ≠ .Ok ()) :
    Writes (append p x q y) (withChild pre child post tail) := by
  rcases x with ⟨data, reply⟩
  cases reply with
  | Ok u => cases u; exact (rejected rfl).elim
  | Err e =>
    intro w room
    simp only [append, List.length_append] at room
    obtain ⟨a, runA, ba⟩ := start w (by omega)
    obtain ⟨b, runB, bb⟩ := first a (by rw [ba, List.length_append]; dsimp; omega)
    refine ⟨b, ?_, ?_⟩
    · simp only [withChild, runA, runB, Std.bind_ok, append]
    · simp only [bb, ba, append, List.append_assoc]

private theorem append_domains {p q : List Nat} {x y : Fragment}
    {ns ms : List feelite.number.Number}
    (first : x.reply = .Ok () → ∀ n ∈ ns, GoodDomain n)
    (rest : y.reply = .Ok () → ∀ n ∈ ms, GoodDomain n)
    (ok : (append p x q y).reply = .Ok ()) : ∀ n ∈ ns ++ ms, GoodDomain n := by
  cases x with
  | mk data reply =>
    cases reply with
    | Err e => cases ok
    | Ok u =>
      cases u
      intro n hn
      exact (List.mem_append.mp hn).elim (first rfl n) (rest ok n)

private theorem enclosed_success {f label left right x}
    (ok : (enclose f label left right x).reply = .Ok ()) : x.reply = .Ok () := by
  cases reply : x.reply with
  | Ok u => cases u; rfl
  | Err e => simp [enclose, append, reply] at ok

theorem traversal (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts) (f : Format)
    {p : Part} {i b : Nat} (shape : Shape p i b) :
    ∃ ns x, PartLeaves p ns ∧ Spells f p x ∧
      ((WideBeforeRejection ns → WideReads) → WritesPart f p x) ∧
      (x.reply = .Ok () → ∀ n ∈ ns, GoodDomain n) ∧
      x.data.length + edge p ≤ 23 * i + 6 * b := by
  induction shape with
  | null =>
    refine ⟨[], _, .scalar _ trivial, .null, (fun _ => JsonLeaves.null lib f), by simp, ?_⟩
    cases f <;> decide
  | boolean b =>
    refine ⟨[], _, .scalar _ trivial, .boolean b, (fun _ => JsonLeaves.boolean lib f b), by simp, ?_⟩
    cases f <;> cases b <;> decide
  | @string a s h =>
    refine ⟨[], _, .scalar _ trivial, .string h, (fun _ => JsonLeaves.string lib f a s h), by simp, ?_⟩
    have lim := JsonUnicode.stringBound h
    cases f <;> simp only [complete, stringBytes, introBytes, closeBytes, tagged, tag, stringTag,
      List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, ite_true, edge] <;> omega
  | @number n valid =>
    have reads (read : WideBeforeRejection [n] → WideReads) : IsNarrow n ∨ WideReads := by
      by_cases narrow : IsNarrow n
      · exact .inl narrow
      · exact .inr (read ⟨[], n, [], rfl, by simp, narrow⟩)
    by_cases fits : Publishable (signedValue (stored n).1)
    · obtain ⟨digits, plain⟩ := plain_stored (stored n).1 fits
      refine ⟨[n], _, .number n, .number fits plain,
        (fun read => JsonLeaves.number lib c f n digits valid (reads read) fits plain), ?_, ?_⟩
      · intro _ m hm
        obtain rfl : m = n := List.mem_singleton.mp hm
        exact PublicClassificationSpecIndependent.allowed_publishable _ _ fits valid
      · have small := (DecimalTextRenderingMath.plain_length fits plain).2
        cases f <;> simp only [complete, numeric, tagged, tag, JsonLabels.number, List.length_append,
          List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, ite_true, edge] <;> omega
    cases h : (stored n).2 with
    | Ok u =>
      cases u
      rw [h] at valid
      exact (fits valid).elim
    | Err d =>
      refine ⟨[n], _, .number n, .rejected fits h,
        (fun read => JsonLeaves.rejected lib text f n d (reads read) h), ?_, ?_⟩
      · intro rejected
        cases rejected
      · cases f <;> simp [introBytes, tagged, tag, JsonLabels.number, edge]
  | @list a i b _ ih =>
    obtain ⟨ns, x, leaves, spelled, runs, domains, length⟩ := ih
    refine ⟨ns, _, .list a leaves, .list spelled,
      (fun read => JsonContainers.list lib f a (runs read)), ?_, ?_⟩
    · exact fun ok => domains (enclosed_success ok)
    · have h := size (introBytes f listTag ++ [91]) x ([93] ++ closeBytes f) (complete [])
      cases f <;> simp only [enclose, introBytes, closeBytes, tag, tagged, listTag, edge, complete, List.length_append,
        List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, ite_true] at h length ⊢ <;> omega
  | @context a i b _ ih =>
    obtain ⟨ns, x, leaves, spelled, runs, domains, length⟩ := ih
    refine ⟨ns, _, .context a leaves, .context spelled,
      (fun read => JsonContainers.context lib f a (runs read)), ?_, ?_⟩
    · exact fun ok => domains (enclosed_success ok)
    · have h := size (introBytes f contextTag ++ [(left f).val]) x ([(right f).val] ++ closeBytes f) (complete [])
      cases f <;> simp only [enclose, introBytes, closeBytes, tag, tagged, contextTag, edge, complete, List.length_append,
        List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, ite_true] at h length ⊢ <;> omega
  | noItems more => exact ⟨[], _, .nil, .noItems more, (fun _ => JsonRows.empty f more), by simp, by simp [complete, edge]⟩
  | noFields more => exact ⟨[], _, .nil, .noFields more, (fun _ => JsonFields.empty f more), by simp, by simp [complete, edge]⟩
  | @item more v vs i b j d _ _ ih₁ ih₂ =>
    obtain ⟨ns, x, nx, sx, hx, gx, lx⟩ := ih₁
    obtain ⟨ms, y, ny, sy, hy, gy, ly⟩ := ih₂
    refine ⟨ns ++ ms, _, .cons nx ny, .item sx sy, ?_, append_domains gx gy, ?_⟩
    · intro read
      have first := hx (reads_first read)
      by_cases ok : x.reply = .Ok ()
      · exact JsonRows.item f more first (hy (reads_rest read (gx ok)))
      · intro it rows
        obtain ⟨t, step, _⟩ := JsonRows.next it rows
        rw [JsonRows.itemStep f it t v more step rows.2.1]
        exact join_rejected (punctuation more 44#u8) first ok
    · have h := size (comma more) x [] y
      have sep : (comma more).length ≤ 1 := by cases more <;> decide
      simp only [edge, List.length_nil] at lx ly h ⊢
      omega
  | @field more e es s i b j d key _ _ ih₁ ih₂ =>
    obtain ⟨ns, x, nx, sx, hx, gx, lx⟩ := ih₁
    obtain ⟨ms, y, ny, sy, hy, gy, ly⟩ := ih₂
    refine ⟨ns ++ ms, _, .cons nx ny, .field key sx sy, ?_, append_domains gx gy, ?_⟩
    · intro read
      have first := hx (reads_first read)
      by_cases ok : x.reply = .Ok ()
      · exact JsonFields.field lib f more e key first (hy (reads_rest read (gx ok)))
      · intro it rows
        obtain ⟨t, step, _⟩ := JsonRows.next it rows
        rw [JsonFields.fieldStep f it t e more step rows.2.1]
        exact join_rejected (JsonFields.key lib f more e.name s key) first ok
    · have h := size (JsonFields.keyBytes f more s) x (closeBytes f) y
      have sep : (comma more).length ≤ 1 := by cases more <;> decide
      have lim := JsonUnicode.stringBound key
      cases f <;> simp only [edge, JsonFields.keyBytes, closeBytes, tagged, List.length_append, List.length_cons,
        List.length_nil, Bool.false_eq_true, ite_false, ite_true] at h lx ly ⊢ <;> omega

end
end Feelite.JsonTree
