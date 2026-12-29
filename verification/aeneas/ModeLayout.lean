import ValueMask
import BinaryText
import ExactPublication
import RestatementView

namespace Feelite.ModeLayout

open Aeneas Aeneas.Std Result
open BoundarySpec (Number)
open RestatementView (stored IsNarrow WideReads)
open OperandCall.value (Value ValueLayout LayoutUse)
open StackExtract.iteration.iteration_output (Size)
open StackExtract.value (SizeLimit ValueKind Kinds)
open feelite.number.render_segments (DigitDomain)

noncomputable section

def capacity : ℕ := 2^20 / 41

def error (x : Number) : Option DigitDomain :=
  match (stored x).2 with
  | .Ok _ => none
  | .Err d => some d

def height (n : ℕ) : Usize := if n = 0 then 1#usize else 2#usize

def kinds (n : ℕ) : U8 := if n = 0 then 0#u8 else 4#u8

def Matches (xs : List Number) (v : ValueLayout) : Prop :=
  v.usage.items.val = xs.length + 1 ∧ v.usage.bytes.val = 41 * xs.length ∧
  v.usage.largest_string = 0#usize ∧ v.height = height xs.length ∧
  v.projection = kinds xs.length ∧ v.child_kinds = kinds xs.length ∧
  v.contains_function = false ∧ v.numeric_domain = xs.findSome? error

structure Library : Prop where
  project : ExactOperators.Projection
  key : ∀ f : core.ops.function.FnOnce Unit Str Usize,
    StackExtract.core.option.Option.map_or f none 0#usize () = .ok 0#usize
  first : ∀ a b : Option DigitDomain, StackExtract.core.option.Option.or a b = .ok (a.or b)

def child (x : Number) : ValueLayout :=
  ⟨⟨1#usize, 41#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, error x⟩

private theorem number (lib : Library) (x : Number) (reads : IsNarrow x ∨ WideReads) :
    BinaryExtract.value.Value.layout (.Number x) = .ok (child x) := by
  have read : feelite.number.Number.public_domain x = .ok (stored x).2 := by
    cases x with
    | Narrow n =>
      rcases n with ⟨flags, _, _⟩
      cases flags <;> rfl
    | Wide p =>
      have access := reads.resolve_left (by unfold IsNarrow; simp)
      change Std.bind (RestatementView.deref p) (fun w => .ok w.public_domain) = _
      rw [access p, Std.bind_ok]
      rfl
  cases h : (stored x).2 <;>
    simp only [BinaryExtract.value.Value.layout, read, h,
      lib.project.1, lib.project.2, BinaryExtract.value.LayoutUse.scalar,
      BinaryExtract.value.ValueLayout.scalar, BinaryExtract.number.LOGICAL_NUMBER_BYTES, BinaryExtract.value.Kinds.EMPTY, child, error, Std.bind_ok]

private theorem heightNext (n : ℕ) :
    core.cmp.impls.OrdUsize.max (height n) (core.num.Usize.saturating_add 1#usize 1#usize) =
      2#usize := by
  have two : core.num.Usize.saturating_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [BinaryText.total]
    scalar_tac
  rw [two]
  unfold height
  split <;> rfl

def next (v : ValueLayout) : LayoutUse :=
  ⟨core.num.Usize.saturating_add v.usage.items 1#usize,
    core.num.Usize.saturating_add (core.num.Usize.saturating_add v.usage.bytes 0#usize) 41#usize,
    0#usize⟩

private theorem measured (xs : List Number) (v : ValueLayout) (h : Matches xs v) (x : Number) :
    StackExtract.value.ValueLayout.with_child_size v (child x) 0#usize =
      .ok { v with usage := next v, height := 2#usize } := by
  simp only [StackExtract.value.ValueLayout.with_child_size, StackExtract.value.ValueLayout.child_size,
    StackExtract.value.LayoutUse.append, child, next, lift, Std.bind_ok, Std.uncurry_apply_pair,
    h.2.2.1, h.2.2.2.1, heightNext]
  rfl

private theorem growth (xs : List Number) (v : ValueLayout) (h : Matches xs v) (le : xs.length ≤ capacity) :
    (next v).items.val = xs.length + 2 ∧ (next v).bytes.val = 41 * (xs.length + 1) := by
  have cap : capacity = 25575 := by decide
  have space : 1048616 ≤ Usize.max := by scalar_tac
  simp only [next, BinaryText.total, h.1, h.2.1,
    show (0#usize).val = 0 by rfl, show (1#usize).val = 1 by rfl, show (41#usize).val = 41 by rfl]
  omega

private theorem bytes : StackExtract.limits.MAX_VALUE_BYTES = .ok 1048576#usize := by
  have bits : (20 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨n, run, value, _⟩ := DivisionProof.checked (UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32
    (UScalar.size .Usize) (by decide) bits rfl)
  change n.val = (1 * (2 : ℕ)^20) % UScalar.size .Usize at value
  have size : 1 * 2^20 < UScalar.size .Usize := by
    rw [UScalar.size, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Nat.mod_eq_of_lt size] at value
  rw [StackExtract.limits.MAX_VALUE_BYTES, run, UScalar.eq_of_val_eq (j := 1048576#usize) value]

private theorem fit (xs : List Number) (v : ValueLayout) (h : Matches xs v) (le : xs.length ≤ capacity) :
    StackExtract.value.ValueLayout.check_size { v with usage := next v, height := 2#usize } =
      .ok (if xs.length < capacity then .Ok () else .Err SizeLimit.Bytes) := by
  obtain ⟨n, hstr, _⟩ := BinaryText.room
  rw [BinaryExtract.limits.MAX_VALUE_STRING_BYTES] at hstr
  obtain ⟨count, measure⟩ := growth xs v h le
  have cap : capacity = 25575 := by decide
  have num : ¬ (next v).items > StackExtract.limits.MAX_VALUE_ITEMS := by
    change ¬ 100000 < (next v).items.val
    omega
  have fits : (next v).bytes > 1048576#usize ↔ ¬xs.length < capacity := by
    change 1048576 < (next v).bytes.val ↔ _
    omega
  have nil : ¬ (next v).largest_string > n := Nat.not_lt_zero _
  simp only [StackExtract.value.ValueLayout.check_size, StackExtract.limits.MAX_VALUE_STRING_BYTES, hstr, bytes, num, nil, fits,
    show ¬ 2#usize > StackExtract.limits.MAX_VALUE_DEPTH by decide, ↓reduceIte, Std.bind_ok]
  by_cases ok : xs.length < capacity <;> simp [ok]

def add (xs : List Number) (v : ValueLayout) (x : Number) : ValueLayout :=
  ⟨next v, 2#usize, 4#u8, 4#u8, false, (xs ++ [x]).findSome? error⟩

private theorem pushed (lib : Library) (xs : List Number) (v : ValueLayout)
    (h : Matches xs v) (x : Number) :
    StackExtract.value.ValueLayout.push_sized v (child x) .Number none (next v) 2#usize =
      .ok (add xs v x) := by
  have other : StackExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq .Number .List =
      .ok false := by
    simp [ValueKind.Insts.CoreCmpPartialEqValueKind.eq, ValueKind.read_discriminant]
  have mask : Kinds.union (kinds xs.length) 4#u8 = .ok 4#u8 := by
    unfold kinds
    split <;> simp only [Kinds.union, lift, Std.bind_ok] <;> rfl
  obtain ⟨_, _, _, _, proj, direct, funs, bad⟩ := h
  simp only [StackExtract.value.ValueLayout.push_sized, child, core.option.Option.is_none, Option.isNone_none, other,
    Bool.false_eq_true, ↓reduceIte,
    SumArguments.number_mask, Std.bind_ok, Std.uncurry_apply_pair, proj, direct, mask,
    lib.first, funs, bad, add, List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
  cases error x <;> rfl

def Checks.append : Prop :=
  Library → ∀ (xs : List Number) (v : ValueLayout) (x : Number), Matches xs v → xs.length ≤ capacity →
    (IsNarrow x ∨ WideReads) →
    Size.check_value ⟨v⟩ (.Number x) =
      .ok (if xs.length < capacity then (.Ok (), ⟨add xs v x⟩) else (.Err SizeLimit.Bytes, ⟨v⟩)) ∧
    Matches (xs ++ [x]) (add xs v x)

theorem append : Checks.append := by
  intro lib xs v x h le reads
  obtain ⟨ni, nb⟩ := growth xs v h le
  constructor
  · simp only [Size.check_value, number lib x reads, StackExtract.value.Value.kind, Std.bind_ok,
      Size.check_child_layout, StackExtract.value.ValueLayout.push_checked, lib.key, measured xs v h,
      fit xs v h le]
    split
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, pushed lib xs v h,
        Std.uncurry_apply_pair]
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, Std.uncurry_apply_pair]
  · simp [Matches, height, kinds, add, ni, nb]
    exact ⟨rfl, rfl⟩

end
end Feelite.ModeLayout
