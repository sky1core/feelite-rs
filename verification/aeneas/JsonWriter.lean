import JsonCalls
import RenderText

namespace Feelite.JsonWire

open Aeneas Aeneas.Std
open JsonExtract
open JsonExtract.json_wire (Writer WireError)

noncomputable section

abbrev byteCeiling := Feelite.RenderText.byteCeiling
theorem byteCeiling_le : byteCeiling ≤ Usize.max ∧ 2 * byteCeiling ≤ Usize.max :=
  Feelite.RenderText.byteCeiling_le
theorem ceiling_cast : (IScalar.hcast .Usize core.num.Isize.MAX).val = byteCeiling :=
  Feelite.RenderText.ceiling_cast

def bytes (w : Writer) := w.output.val.map (fun b => b.val)

def effective (n : Usize) := min n.val byteCeiling

theorem new (cap : Usize) :
    ∃ w, Writer.new cap = .ok w ∧ bytes w = [] ∧ w.max_bytes.val = effective cap := by
  refine ⟨⟨alloc.vec.Vec.new U8, core.cmp.impls.OrdUsize.min cap
    (IScalar.hcast .Usize core.num.Isize.MAX)⟩, ?_, rfl, ?_⟩
  · simp only [Writer.new, lift, Std.bind_ok]
  · simp only [effective, core.cmp.impls.OrdUsize.min_val, ceiling_cast]

structure Buffer : Prop where
  capacity : ∀ v : alloc.vec.Vec U8, v.length ≤ byteCeiling →
    ∃ c, JsonExtract.alloc.vec.Vec.capacity alloc.alloc.Global v = .ok c ∧
      v.length ≤ c.val ∧ c.val ≤ byteCeiling
  reserve : ∀ (v : alloc.vec.Vec U8) (extra : Usize), v.length + extra.val ≤ byteCeiling →
    JsonExtract.alloc.vec.Vec.reserve_exact alloc.alloc.Global v extra = .ok v

abbrev Reply := core.result.Result Unit WireError
abbrev Run := Result (Reply × Writer)

def Executes (data : List Nat) (reply : Reply) (run : Writer → Run) : Prop :=
  ∀ w, w.max_bytes.val ≤ byteCeiling → (bytes w).length ≤ w.max_bytes.val →
    if (bytes w).length + data.length ≤ w.max_bytes.val then
      ∃ v, run w = .ok (reply, v) ∧ bytes v = bytes w ++ data ∧ v.max_bytes = w.max_bytes
    else
      ∃ v, run w = .ok (.Err .Limit, v)

abbrev Writes (data : List Nat) := Executes data (.Ok ())

theorem put (lib : Buffer) (s : Slice U8) : Writes (s.val.map (fun b => b.val)) (·.put s) := by
  intro w cap valid
  let n := alloc.vec.Vec.len w.output
  let k := Slice.len s
  have hn : n.val = (bytes w).length := by simp [n, bytes]
  have hk : k.val = s.val.length := by simp [k]
  have check : RenderExtract.number.render_segments.fits_output n k w.max_bytes =
      .ok (decide (n.val + k.val ≤ w.max_bytes.val)) :=
    Feelite.RenderText.fits n k w.max_bytes
  simp only [List.length_map]
  by_cases fit : (bytes w).length + s.val.length ≤ w.max_bytes.val
  · rw [ite_eq_left fit]
    have good : n.val + k.val ≤ w.max_bytes.val := by rwa [hn, hk]
    obtain ⟨r, add, value⟩ := DivisionProof.checked
      (Usize.add_spec (x := n) (y := k) (good.trans (cap.trans byteCeiling_le.1)))
    obtain ⟨c, capacity, _, bounded⟩ := lib.capacity w.output (by
      change w.output.val.length ≤ byteCeiling
      simpa [bytes] using (valid.trans cap))
    have reserve :
        (if r > c then
          (do
            let doubled ← c * 2#usize
            let allowed ← lift (core.cmp.impls.OrdUsize.min doubled w.max_bytes)
            let target ← lift (core.cmp.impls.OrdUsize.max r allowed)
            let extra ← target - n
            JsonExtract.alloc.vec.Vec.reserve_exact alloc.alloc.Global w.output extra)
          else .ok w.output) = .ok w.output := by
      by_cases grow : r > c
      · have h₂ := byteCeiling_le.2
        obtain ⟨d, mult, _⟩ := DivisionProof.checked
          (Usize.mul_spec (x := c) (y := 2#usize) (by change c.val * 2 ≤ Usize.max; omega))
        let allowed := core.cmp.impls.OrdUsize.min d w.max_bytes
        let target := core.cmp.impls.OrdUsize.max r allowed
        have allowed_le : allowed.val ≤ w.max_bytes.val := by
          simp [allowed]
        have target_le : target.val ≤ byteCeiling := by
          simp only [target, core.cmp.impls.OrdUsize.max_val, max_le_iff]
          omega
        have enough : n ≤ target := by
          change n.val ≤ target.val
          simp only [target, core.cmp.impls.OrdUsize.max_val]
          omega
        obtain ⟨extra, sub, diff, _⟩ := DivisionProof.checked
          (Usize.sub_spec (x := target) (y := n) enough)
        have fit : w.output.length + extra.val ≤ byteCeiling := by
          change n.val + extra.val ≤ byteCeiling
          omega
        rw [ite_eq_left grow]
        simp only [mult, lift, bind_tc_ok]
        change (do
          let extra ← target - n
          JsonExtract.alloc.vec.Vec.reserve_exact alloc.alloc.Global w.output extra) = _
        rw [sub, bind_tc_ok]
        exact lib.reserve w.output extra fit
      · simp [grow]
    have out : ∃ v, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w.output s = .ok v ∧
        v.val = w.output.val ++ s.val := by
      unfold alloc.vec.Vec.extend_from_slice
      obtain ⟨copy, cloned, same, _⟩ := DivisionProof.checked (List.clone_spec
        (clone := core.clone.CloneU8.clone) (l := s.val) (fun x _ => rfl))
      have room : w.output.length + s.length ≤ Usize.max := by
        exact good.trans (cap.trans byteCeiling_le.1)
      rw [dite_eq_left room, cloned, bind_tc_ok]
      exact ⟨_, rfl, by simp [same]⟩
    obtain ⟨v, extend, eq⟩ := out
    refine ⟨{w with output := v}, ?_, by simp [bytes, eq], rfl⟩
    change Writer.put w s = _
    unfold Writer.put
    simp only [n, k] at check
    simp only [n, k] at add reserve good
    simp only [check, decide_eq_true good, Std.bind_ok, ↓reduceIte, add, capacity]
    erw [reserve, Std.bind_ok, extend, Std.bind_ok]
  · rw [ite_eq_right fit]
    have h : ¬ n.val + k.val ≤ w.max_bytes.val := by rwa [hn, hk]
    refine ⟨w, ?_⟩
    change Writer.put w s = _
    unfold Writer.put
    simp only [n, k] at check h
    simp only [check, decide_eq_false h, Std.bind_ok, Bool.false_eq_true, ite_false]

def unit (n : U8) : Slice U8 := Array.to_slice (Array.make 1#usize [n])

theorem atom (lib : Buffer) (n : U8) : Writes [n.val] (·.put (unit n)) :=
  put lib (unit n)

def followedBy (a b : Writer → Run) (w : Writer) : Run := do
  let (r, v) ← a w
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue _ => b v
  | .Break e =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame WireError) e
    .ok (err, v)

theorem followedBy_assoc (a b c : Writer → Run) (w : Writer) :
    followedBy (followedBy a b) c w = followedBy a (followedBy b c) w := by
  unfold followedBy
  simp only [Std.bind_assoc]
  congr 1
  funext pair
  obtain ⟨r, v⟩ := pair
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_eq]

theorem followedBy_assoc_fun (a b c : Writer → Run) :
    followedBy (followedBy a b) c = followedBy a (followedBy b c) :=
  funext (followedBy_assoc a b c)

theorem sequence_ok {a b : Writer → Run} {w v : Writer} (h : a w = .ok (.Ok (), v)) :
    followedBy a b w = b v := by
  simp [followedBy, h, core.result.Result.Insts.CoreOpsTry.branch]

theorem sequence_err {a b : Writer → Run} {w v : Writer} {e : WireError}
    (h : a w = .ok (.Err e, v)) : followedBy a b w = .ok (.Err e, v) := by
  simp [followedBy, h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem congr {data : List Nat} {reply : Reply} {a b : Writer → Run}
    (h : Executes data reply a) (eq : ∀ w, a w = b w) : Executes data reply b := by
  simpa [funext eq] using h

theorem concatenate {x y : List Nat} {reply : Reply} {a b : Writer → Run}
    (first : Writes x a) (last : Executes y reply b) : Executes (x ++ y) reply (followedBy a b) := by
  intro w cap valid
  have h := first w cap valid
  simp only [List.length_append]
  by_cases f : (bytes w).length + x.length ≤ w.max_bytes.val
  · obtain ⟨v, hv, eq, keep⟩ := (ite_eq_left f) ▸ h
    rw [sequence_ok hv]
    have h' := last v (keep.symm ▸ cap) (by rw [eq, keep, List.length_append]; exact f)
    rw [eq, keep, List.length_append] at h'
    rw [Nat.add_assoc] at h'
    split
    · rename_i fit
      obtain ⟨u, hu, bytesEq, ku⟩ := (ite_eq_left fit) ▸ h'
      exact ⟨u, hu, bytesEq.trans (List.append_assoc _ _ _), ku⟩
    · rename_i over
      simpa only [ite_eq_right over] using h'
  · obtain ⟨v, hv⟩ := (ite_eq_right f) ▸ h
    rw [sequence_err hv, ite_eq_right (by omega : ¬ _ ≤ _)]
    exact ⟨v, rfl⟩

def returned (reply : Reply) (w : Writer) : Run := .ok (reply, w)

theorem followedBy_return (a : Writer → Run) (w : Writer) :
    followedBy a (returned (.Ok ())) w = a w := by
  unfold followedBy
  conv_rhs => rw [← Std.bind_pure (a w)]
  congr 1
  funext pair
  obtain ⟨r, v⟩ := pair
  cases r <;> simp [returned, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_eq]

theorem returns (reply : Reply) : Executes [] reply (returned reply) := by
  intro w _ valid
  have h : (bytes w).length + ([] : List Nat).length ≤ w.max_bytes.val := by simpa using valid
  rw [ite_eq_left h]
  exact ⟨w, rfl, (List.append_nil _).symm, rfl⟩

theorem stops {data : List Nat} {e : WireError} {a b : Writer → Run}
    (h : Executes data (.Err e) a) : Executes data (.Err e) (followedBy a b) := by
  intro w cap valid
  have run := h w cap valid
  split
  · rename_i fits
    rw [ite_eq_left fits] at run
    obtain ⟨v, hv, out, keep⟩ := run
    exact ⟨v, sequence_err hv, out, keep⟩
  · rename_i large
    rw [ite_eq_right large] at run
    obtain ⟨v, hv⟩ := run
    exact ⟨v, sequence_err hv⟩

theorem decimal (lib : Buffer) (d : feelite.number.decimal_text.PlainDecimal) (s : Slice U8)
    (h : d.as_bytes = .ok s) :
    Writes ([34] ++ (s.val.map (fun b => b.val) ++ [34])) (·.quoted_decimal d) := by
  apply congr (concatenate (atom lib 34#u8) (concatenate (put lib s) (atom lib 34#u8)))
  intro w
  unfold unit followedBy Writer.quoted_decimal
  simp only [lift, Std.bind_ok, h]
  rfl

end
end Feelite.JsonWire
namespace Feelite.JsonQuoted

open Aeneas Aeneas.Std
open JsonExtract
open JsonExtract.json_wire (Writer)
open JsonExtract.core.str.iter (CharIndices)
open JsonExtract.core.str.iter.CharIndices.Insts.CoreIterTraitsIteratorIteratorPairUsizeChar (next)
open JsonWire (Buffer Run Writes unit followedBy)

noncomputable section

def literal (k : Nat) : Prop :=
  32 ≤ k ∧ k < 128 ∧ k ≠ 34 ∧ k ≠ 92 ∧ k ≠ 60 ∧ k ≠ 62 ∧ k ≠ 38

inductive Scan : CharIndices → Nat → List Nat → Prop where
  | done {it it' pos} : next it = .ok (none, it') → Scan it pos []
  | step {it it' pos} {i : Usize} {c : Char} {tail} :
      next it = .ok (some (i, c), it') → i.val = pos → Scan it' (pos + 1) tail →
      Scan it pos (c.toNat :: tail)

structure Library : Prop where
  indices : ∀ s : Str, (∀ b ∈ s.val, b.val < 128) →
    ∃ it, core.str.Str.char_indices s = .ok it ∧ Scan it 0 (s.val.map (fun b => b.val))
  view : ∀ s : Str, (∀ b ∈ s.val, b.val < 128) → core.str.Str.as_bytes s = .ok s

private theorem avoids (i : Usize) (h : literal i.val) :
    i ≠ 34#usize ∧ i ≠ 92#usize ∧ i ≠ 8#usize ∧ i ≠ 12#usize ∧ i ≠ 10#usize ∧
    i ≠ 13#usize ∧ i ≠ 9#usize ∧ i ≠ 60#usize ∧ i ≠ 62#usize ∧ i ≠ 38#usize ∧
    i ≠ 8232#usize ∧ i ≠ 8233#usize ∧ ¬i ≤ 31#usize := by
  unfold literal at h
  scalar_tac

theorem whole (s : Slice U8) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      s { start := 0#usize } = .ok s := by
  obtain ⟨t, run, eq, _⟩ := DivisionProof.checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨0#usize⟩ s (by simp))
  have same : t = s := by apply Slice.ext; simpa using eq
  rw [same] at run
  exact run

def closing (s : Slice U8) : Writer → Run :=
  followedBy (·.put s) (·.put (unit 34#u8))

theorem pass (w : Writer) (s : Str) {it : CharIndices} {pos : Nat}
    {codes : List Nat} (scan : Scan it pos codes) (safe : ∀ k ∈ codes, literal k)
    (view : core.str.Str.as_bytes s = .ok s) :
    Writer.quoted_loop it w s 0#usize = closing s w := by
  induction scan with
  | done done =>
    rw [Writer.quoted_loop.eq_1]
    simp only [done, Std.uncurry_apply_pair, Std.bind_ok, view]
    erw [Std.bind_ok, whole, Std.bind_ok]
    unfold closing followedBy unit
    simp only [lift, Std.bind_ok]
    rfl
  | @step it it' pos i c tail step _ _ ih =>
    have hc := safe c.toNat (by simp)
    have fits : c.toNat ≤ Usize.max := by have small := hc.2.1; scalar_tac
    let k := Usize.ofNatCore c.toNat (by scalar_tac)
    have cast : codepoint c = .ok k := by rfl
    obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13⟩ := avoids k hc
    rw [Writer.quoted_loop.eq_1]
    simp only [step, Std.uncurry_apply_pair, Std.bind_ok, cast, n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,
      ite_false]
    exact ih (fun v hv => safe v (by simp [hv]))

theorem quote (lib : Library) (buffer : Buffer) (s : Str)
    (safe : ∀ k ∈ s.val.map (fun b => b.val), literal k) :
    Writes ([34] ++ s.val.map (fun b => b.val) ++ [34]) (·.quoted s) := by
  have ascii : ∀ b ∈ s.val, b.val < 128 :=
    fun b hb => (safe _ (List.mem_map_of_mem (f := fun b => b.val) hb)).2.1
  obtain ⟨it, start, scan⟩ := lib.indices s ascii
  rw [List.append_assoc]
  apply JsonWire.congr (JsonWire.concatenate (JsonWire.atom buffer 34#u8)
    (JsonWire.concatenate (JsonWire.put buffer s) (JsonWire.atom buffer 34#u8)))
  intro w
  unfold unit followedBy Writer.quoted
  simp only [lift, pass _ _ scan safe (lib.view s ascii), closing, followedBy, start, Std.bind_ok]
  rfl

end
end Feelite.JsonQuoted

namespace Feelite.JsonLabels

open Aeneas Aeneas.Std
open JsonExtract
open JsonExtract.json_wire (Writer Format VERSION)
open JsonWire (Buffer Writes unit followedBy)

noncomputable section

def tag (s : List Nat) := [91, 34] ++ s ++ [34, 44]
def version := [102, 101, 101, 108, 105, 116, 101, 47, 118, 49]
def number := [110, 117, 109, 98, 101, 114]

theorem labelWith (lib : JsonQuoted.Library) (buffer : Buffer) (s : Str) (codes : List Nat)
    (eq : s.val.map (fun b => b.val) = codes)
    (safe : ∀ k ∈ codes, JsonQuoted.literal k) (sep : U8) :
    Writes ([91, 34] ++ codes ++ [34, sep.val]) (followedBy (·.put (unit 91#u8))
      (followedBy (·.quoted s) (·.put (unit sep)))) := by
  subst codes
  simpa [List.append_assoc] using JsonWire.concatenate (JsonWire.atom buffer 91#u8)
    (JsonWire.concatenate (JsonQuoted.quote lib buffer s safe) (JsonWire.atom buffer sep))

theorem label (lib : JsonQuoted.Library) (buffer : Buffer) (s : Str) (codes : List Nat)
    (eq : s.val.map (fun b => b.val) = codes)
    (safe : ∀ k ∈ codes, JsonQuoted.literal k) :
    Writes (tag codes) (followedBy (·.put (unit 91#u8))
      (followedBy (·.quoted s) (·.put (unit 44#u8)))) :=
  labelWith lib buffer s codes eq safe 44#u8

theorem envelope (lib : JsonQuoted.Library) (buffer : Buffer) :
    Writes (tag version) (followedBy (·.put (unit 91#u8))
      (followedBy (·.quoted VERSION) (·.put (unit 44#u8)))) := by
  have eq : VERSION.val.map (fun b => b.val) = version := by rw [VERSION]; decide +kernel
  exact label lib buffer VERSION version eq (by simp [version, JsonQuoted.literal])

end
end Feelite.JsonLabels
