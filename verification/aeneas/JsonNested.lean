import JsonTree
import RenderNested
import Batteries.Tactic.OpenPrivate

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
open JsonPublic (empty empty_bytes)
open private capacity from JsonPublic

noncomputable section

abbrev Public := Result (core.result.Result (alloc.vec.Vec U8) JsonError)

def Within (l : ValueLayout) : Prop :=
  l.height.val ≤ 512 ∧ l.usage.items.val ≤ 100000 ∧
    l.usage.largest_string.val ≤ 65536 ∧ l.usage.bytes.val ≤ 1048576

def Consistent (v : Value) (l : ValueLayout) : Prop :=
  l.contains_function = false → Within l → Shape (.value v) l.usage.items.val l.usage.bytes.val

theorem layout (lib : Library) {v l} (root : Root v l) : Value.layout v = .ok l := by
  cases root <;> simp only [Value.layout, Collection.layout, lib.view, Std.bind_ok]

theorem withinLimits (l : ValueLayout) (ok : Within l) :
    JsonExtract.value.ValueLayout.check_size l = .ok (.Ok ()) := by
  obtain ⟨k, cap, size⟩ := RenderText.capacity
  rcases ok with ⟨a,b,c,d⟩
  simp only [JsonExtract.value.ValueLayout.check_size, JsonExtract.limits.MAX_VALUE_DEPTH,
    JsonExtract.limits.MAX_VALUE_ITEMS, cap, capacity, Std.bind_ok]
  split_ifs <;> first | rfl | scalar_tac

theorem exceeds (l : ValueLayout) (bad : ¬ Within l) :
    ∃ e, JsonExtract.value.ValueLayout.check_size l = .ok (.Err e) := by
  obtain ⟨k, cap, size⟩ := RenderText.capacity
  simp only [JsonExtract.value.ValueLayout.check_size, JsonExtract.limits.MAX_VALUE_DEPTH,
    JsonExtract.limits.MAX_VALUE_ITEMS, cap, capacity, Std.bind_ok]
  split_ifs <;> try exact ⟨_, rfl⟩
  exact (bad (by unfold Within; scalar_tac)).elim

theorem oversized (lib : Library) (v : Value) (l : ValueLayout) (root : Root v l)
    (clear : l.contains_function = false) (bad : ¬ Within l) (f : Format) :
    encode v f = .ok (.Err .ResourceLimit) := by
  obtain ⟨e, check⟩ := exceeds l bad
  simp only [encode, layout lib root, clear, Bool.false_eq_true, ite_false, check, Std.bind_ok,
    core.result.Result.map_err,
    encode.closure.Insts.CoreOpsFunctionFnOnceTupleSizeLimitJsonError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch, Std.bind_tc_eq, JsonRows.forward]

def wire (f : Format) (data : List Nat) : List Nat :=
  match f with
  | .Standard => data
  | .Tagged => tag version ++ data ++ [93]

def Deliver (f : Format) (x : Fragment) (run : Public) : Prop :=
  match x.reply with
  | .Ok _ => ∃ v, run = .ok (.Ok v) ∧ v.val.map (fun b => b.val) = wire f x.data
  | .Err e => run = .ok (.Err e)

def Bound (l : ValueLayout) := 23 * l.usage.items.val + 6 * l.usage.bytes.val

theorem room (l : ValueLayout) (ok : Within l) :
    14 + Bound l + 10 ≤ Usize.max := by
  obtain ⟨_, i, _, b⟩ := ok
  unfold Bound
  scalar_tac

theorem standard (lib : Library) (v : Value) (l : ValueLayout) (root : Root v l)
    (clear : l.contains_function = false) (ok : Within l) (x : Fragment)
    (small : x.data.length ≤ Bound l) (write : ValueWrites .Standard v x) :
    Deliver .Standard x (to_json v) := by
  have start : Writer.new = .ok empty := by rfl
  have safe := room l ok
  obtain ⟨w, run, eq⟩ := write empty (by rw [empty_bytes, List.length_nil]; omega)
  cases x with
  | mk d r =>
    cases r with
    | Ok u =>
      cases u
      refine ⟨w.output, ?_, ?_⟩
      · simp only [to_json, encode, layout lib root, clear, Bool.false_eq_true, ite_false, withinLimits l ok,
          Std.bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          start, JsonNumbers.format, JsonNumbers.tagged, run, Std.uncurry_apply_pair, Writer.finish]
      · change bytes w = d
        simpa only [empty_bytes, List.nil_append] using eq
    | Err e =>
      simp only [Deliver, to_json, encode, layout lib root, clear, Bool.false_eq_true, ite_false, withinLimits l ok,
        Std.bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        start, JsonNumbers.format, JsonNumbers.tagged, run, Std.uncurry_apply_pair, JsonRows.forward]

theorem tagged (lib : Library) (v : Value) (l : ValueLayout) (root : Root v l)
    (clear : l.contains_function = false) (ok : Within l) (x : Fragment)
    (small : x.data.length ≤ Bound l) (write : ValueWrites .Tagged v x) :
    Deliver .Tagged x (to_tagged_json v) := by
  have start : Writer.new = .ok empty := by rfl
  have safe := room l ok
  obtain ⟨a, b, c, ha, hb, hc, ec⟩ := JsonLabels.envelope lib.ascii empty empty_bytes
  have len : (bytes c).length = 14 := by rw [ec]; rfl
  obtain ⟨w, run, eq⟩ := write c (by rw [len]; omega)
  unfold JsonWire.unit at ha hc
  cases x with
  | mk d r =>
    cases r with
    | Ok u =>
      cases u
      obtain ⟨z, hz, ez⟩ := atom w 93#u8 (by rw [eq, List.length_append]; omega)
      refine ⟨z.output, ?_, ?_⟩
      · unfold JsonWire.unit at hz
        simp only [to_tagged_json, encode, layout lib root, clear, Bool.false_eq_true, ↓reduceIte,
          withinLimits l ok, Std.bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          start, JsonNumbers.format, JsonNumbers.tagged, lift, ha, hb, hc, run, Std.uncurry_apply_pair,
          hz, Writer.finish]
      · change bytes z = _
        rw [ez, eq, ec]
        rfl
    | Err e =>
      simp only [Deliver, to_tagged_json, encode, layout lib root, clear, Bool.false_eq_true, ↓reduceIte,
        withinLimits l ok, Std.bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        start, JsonNumbers.format, JsonNumbers.tagged, lift, ha, hb, hc, run, Std.uncurry_apply_pair,
        JsonRows.forward]

def ResultFor (v : Value) (l : ValueLayout) (f : Format) (run : Public) : Prop :=
  ∃ x, Spells f (.value v) x ∧ x.data.length + 6 ≤ Bound l ∧ ValueWrites f v x ∧ Deliver f x run

def ReadsWideNumber (v : Value) : Prop :=
  ∃ before n after, NumberLeaves v (before ++ n :: after) ∧
    (∀ m ∈ before, (stored m).2 = .Ok ()) ∧ ¬ IsNarrow n

def Checks.encoders : Prop :=
  Library → PowerDiagnostics.Text → DecimalConversion.Calls →
  ∀ (v : Value) (l : ValueLayout), Root v l → Consistent v l →
    let plain := to_json v
    let wrapped := to_tagged_json v
    if l.contains_function then
      plain = .ok (.Err .UnsupportedType) ∧ wrapped = .ok (.Err .UnsupportedType)
    else
      (¬ Within l → plain = .ok (.Err .ResourceLimit) ∧ wrapped = .ok (.Err .ResourceLimit)) ∧
      (Within l → (ReadsWideNumber v → WideReads) → ResultFor v l .Standard plain ∧ ResultFor v l .Tagged wrapped)


theorem encoders : Checks.encoders := by
  intro lib text c v l root cache
  dsimp only
  split
  · rename_i contains
    simp only [to_json, to_tagged_json, encode, layout lib root, contains, Std.bind_ok, ↓reduceIte, and_self]
  rename_i no
  have clear : l.contains_function = false := by simpa using no
  constructor
  · intro bad
    exact ⟨oversized lib v l root clear bad .Standard, oversized lib v l root clear bad .Tagged⟩
  intro ok reads
  have shape := cache clear ok
  constructor
  · obtain ⟨ns, x, leaves, spelled, run, _, small⟩ := JsonTree.traversal lib text c.contracts .Standard shape
    have runs := run (by
      rintro ⟨before, n, after, rfl, prior, wide⟩
      exact reads ⟨before, n, after, leaves, prior, wide⟩)
    change x.data.length + 6 ≤ Bound l at small
    exact ⟨x, spelled, small, runs, standard lib v l root clear ok x (by omega) runs⟩
  · obtain ⟨ns, x, leaves, spelled, run, _, small⟩ := JsonTree.traversal lib text c.contracts .Tagged shape
    have runs := run (by
      rintro ⟨before, n, after, rfl, prior, wide⟩
      exact reads ⟨before, n, after, leaves, prior, wide⟩)
    change x.data.length + 6 ≤ Bound l at small
    exact ⟨x, spelled, small, runs, tagged lib v l root clear ok x (by omega) runs⟩

end
end Feelite.JsonNested

#print axioms Feelite.JsonNested.encoders
