import JsonTree
import JsonPublic
import RenderNested

namespace Feelite.JsonNested

open Aeneas Aeneas.Std RenderExtract JsonExtract
open JsonExtract.json_wire (Writer Format)
open JsonExtract.json_interchange (encode write_value JsonError)
open JsonExtract.json_interchange.Value (to_json to_tagged_json)
open RenderExtract.value (Value ValueLayout Collection)
open RenderNested (Root)
open JsonWire (bytes atom)
open JsonLabels (tag version)
open JsonLeaves (Library Fragment ValueWrites)
open JsonTree (Shape Spells)
open RestatementView (stored IsNarrow WideReads)
open JsonPublic (Public Deliver frame)

noncomputable section

def Consistent (v : Value) (l : ValueLayout) : Prop :=
  l.contains_function = false → ∃ i b, Shape (.value v) i b ∧
    l.usage.items.val = min i Usize.max ∧ l.usage.bytes.val = min b Usize.max

theorem layout (lib : Library) {v l} (root : Root v l) : Value.layout v = .ok l := by
  cases root <;> simp only [Value.layout, Collection.layout, lib.view, Std.bind_ok]

def ResultFor (v : Value) (i b : Nat) (cap : Usize) (f : Format) (run : Public) : Prop :=
  ∃ x, Spells f (.value v) x ∧ x.data.length + 6 ≤ 23 * i + 6 * b ∧
    ValueWrites f v x ∧ Deliver cap (frame f x.data x.reply) x.reply run

def ReadsWideNumber (v : Value) : Prop :=
  ∃ before n after, NumberLeaves v (before ++ n :: after) ∧
    (∀ m ∈ before, (stored m).2 = .Ok ()) ∧ ¬ IsNarrow n

def Checks.encoders : Prop :=
  Library → PowerDiagnostics.Text → DecimalConversion.Calls →
  ∀ (v : Value) (l : ValueLayout) (cap : Usize), Root v l → Consistent v l →
    let plain := to_json v cap
    let wrapped := to_tagged_json v cap
    if l.contains_function then
      plain = .ok (.Err .UnsupportedType) ∧ wrapped = .ok (.Err .UnsupportedType)
    else
      (ReadsWideNumber v → WideReads) → ∃ i b,
        Shape (.value v) i b ∧
        l.usage.items.val = min i Usize.max ∧ l.usage.bytes.val = min b Usize.max ∧
        ResultFor v i b cap .Standard plain ∧ ResultFor v i b cap .Tagged wrapped

theorem unsupported (lib : Library) (v : Value) (l : ValueLayout) (root : Root v l)
    (contains : l.contains_function = true) (cap : Usize) :
    to_json v cap = .ok (.Err .UnsupportedType) ∧
    to_tagged_json v cap = .ok (.Err .UnsupportedType) := by
  simp only [to_json, to_tagged_json, encode, layout lib root, contains, Std.bind_ok, ↓reduceIte, and_self]

theorem encoders : Checks.encoders := by
  intro lib text c v l cap root consistent
  by_cases contains : l.contains_function = true
  · simpa only [contains, ↓reduceIte] using unsupported lib v l root contains cap
  have clear : l.contains_function = false := Bool.eq_false_of_not_eq_true contains
  simp only [clear, Bool.false_eq_true, ite_false]
  intro reads
  obtain ⟨i, b, shape, items, count⟩ := consistent clear
  have encodeResult (f : Format) : ResultFor v i b cap f (encode v f cap) := by
    obtain ⟨ns, x, leaves, spell, write, _, size⟩ := JsonTree.traversal lib c.contracts f shape
    have run := write (by
      rintro ⟨before, n, after, rfl, prior, wide⟩
      exact reads ⟨before, n, after, leaves, prior, wide⟩)
    exact ⟨x, spell, size, run,
      JsonPublic.delivered lib.ascii lib.buffer text _ l (layout lib root) clear cap f _ _ run⟩
  exact ⟨i, b, shape, items, count, encodeResult .Standard, encodeResult .Tagged⟩

end
end Feelite.JsonNested

#print axioms Feelite.JsonNested.encoders
