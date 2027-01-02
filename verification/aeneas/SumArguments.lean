import AggregateCallDispatch
import DivisionProof
import BoundarySpec
import PowerDiagnostics
import ValueMask

namespace Feelite.SumArguments

open Aeneas Aeneas.Std
open BoundarySpec (Span Failure Outcome)
open PowerDiagnostics (Text)
open OperandCall.value (Value Collection)
open OutcomeCall.«syntax».names (NumericAggregate)
open StackExtract.value (Kinds ValueKind)
open StackExtract.eval (BuiltinArguments)
open StackExtract.eval.builtin_aggregate (BoundAggregate inputs)
open StackExtract.eval.builtin_binding
open feelite.diagnostic (Diagnostic)

noncomputable section

def Backing : Prop :=
  ∀ xs : Collection Value,
    BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global xs.rows =
      .ok xs.rows.val

def rows (xs : Collection Value) : Slice Value :=
  alloc.vec.Vec.deref xs.rows.val.rows

def kinds (xs : Collection Value) : Kinds := xs.rows.val.layout.child_kinds

private theorem children (xs : Collection Value) : xs.rows.val.layout.child_kinds = kinds xs := rfl

private theorem fields (access : Backing) (xs : Collection Value) :
    StackExtract.value.Collection.layout xs = .ok xs.rows.val.layout ∧
    StackExtract.value.Collection.as_slice xs = .ok (rows xs) := by
  simp only [StackExtract.value.Collection.layout, StackExtract.value.Collection.as_slice, access xs,
    Std.bind_ok, rows, and_self]

open private make from PowerDiagnostics

private theorem singleton (xs : Slice Value) (one : Slice.len xs = 1#usize) :
    ∃ v, xs.val = [v] ∧ Slice.index_usize xs 0#usize = .ok v := by
  have len : xs.val.length = 1 := by
    have e := congrArg UScalar.val one
    rw [Slice.len_val] at e
    exact e
  obtain ⟨v, read, eq⟩ := DivisionProof.checked (Slice.index_usize_spec xs 0#usize (by simp [len]))
  obtain ⟨w, row⟩ := List.length_eq_one_iff.mp len
  refine ⟨v, ?_, read⟩
  rw [show v = w by simpa [row] using eq, row]

private theorem several (xs : Slice Value) (many : Slice.len xs ≠ 1#usize) (v : Value) : xs.val ≠ [v] := by
  intro row
  refine many (UScalar.eq_of_val_eq ((Slice.len_val xs).trans ?_))
  change xs.val.length = 1
  rw [row]
  rfl

def subset (span : Span) (op msg : Str) : Failure :=
  .SubsetStop ⟨span, .Borrowed (toStr "SUBSET_UNSUPPORTED"), op, msg, none, toStr ""⟩

def mismatch (span : Span) (op : Str) : Failure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), op,
    toStr "argument types do not match this function", none, toStr ""⟩

def arity (span : Span) (op : Str) : Failure :=
  .SemanticStop ⟨span, .Borrowed (toStr "INVALID_ARITY"), op,
    toStr "the call has an unsupported number of arguments", none, toStr ""⟩

private theorem refusals (text : Text) (span : Span) (op : Str) :
    list_required span op = .ok (subset span op (toStr "list argument must be a list")) ∧
    unwrap_refused span op =
      .ok (subset span op (toStr "this subset does not unwrap a list argument for this call")) ∧
    kinds_mismatch span op = .ok (mismatch span op) ∧
    StackExtract.eval.failure.arity_error span op = .ok (arity span op) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [list_required, unwrap_refused, kinds_mismatch, StackExtract.eval.failure.type_error,
      StackExtract.eval.failure.arity_error, make text,
      Std.bind_ok, Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
      feelite.eval.failure.semantic_stop, subset, mismatch, arity]

def kind : Value → ValueKind
  | .Null => .Null
  | .String _ => .String
  | .Number _ => .Number
  | .Boolean _ => .Boolean
  | .List _ => .List
  | .Context _ => .Context
  | .Function _ => .Function

def mask : ValueKind → Kinds
  | .Null => 1#u8
  | .Boolean => 2#u8
  | .Number => 4#u8
  | .String => 8#u8
  | .List => 16#u8
  | .Context => 32#u8
  | .Function => 64#u8

def within (allowed kinds : Kinds) : Bool :=
  decide (kinds &&& (~~~ allowed) = 0#u8)

def domain (items : ItemDomain) (kinds : Kinds) : Bool :=
  match items with
  | .Boolean => within 3#u8 kinds
  | .Number => within 5#u8 kinds
  | .Comparable => within 5#u8 kinds || within 9#u8 kinds

private theorem of (k : ValueKind) : Kinds.of k = .ok (mask k) := by
  cases k
  · exact null_mask
  · exact boolean_mask
  · exact number_mask
  · exact string_mask
  · exact list_mask
  · exact context_mask
  · exact function_mask

private theorem fits (kinds allowed : Kinds) : Kinds.fits kinds allowed = .ok (within allowed kinds) := by
  simp only [Kinds.fits, lift, Std.bind_ok, within]

private theorem takes (items : ItemDomain) (kinds : Kinds) :
    ItemDomain.takes items kinds = .ok (domain items kinds) := by
  have three : (2#u8 ||| 1#u8 : U8) = 3#u8 := by rfl
  have five : (4#u8 ||| 1#u8 : U8) = 5#u8 := by rfl
  have nine : (8#u8 ||| 1#u8 : U8) = 9#u8 := by rfl
  cases items <;>
    simp only [ItemDomain.takes, ItemDomain.takes.closure.Insts.CoreOpsFunctionFnTupleValueKindBool.call,
      Kinds.nullable, of, mask, Kinds.union, lift, Std.bind_ok, three, five, nine, fits, domain]
  cases within 5#u8 kinds <;> rfl

/-- For a variadic argument, take the sole element of a singleton list; otherwise keep
the argument. This is the candidate item for checking the converted argument domain. -/
def item (v : Value) : Value :=
  match v with
  | .List xs => match (rows xs).val with
    | [x] => x
    | _ => v
  | _ => v

def unwrapped (args : Slice Value) : Kinds :=
  match args.val with
  | [.List xs] => match (rows xs).val with
    | [.List inner] => kinds inner
    | _ => kinds xs
  | vs => vs.foldl (fun known v => known ||| mask (kind (item v))) 0#u8

private theorem kindOf (v : Value) : StackExtract.value.Value.kind v = .ok (kind v) := by
  cases v <;> rfl

private theorem listOf (access : Backing) (v : Value) :
    StackExtract.value.Value.as_list v = .ok (match v with | .List xs => some (rows xs) | _ => none) := by
  cases v <;> simp only [StackExtract.value.Value.as_list, (fields access _).2, Std.bind_ok]

private theorem step (access : Backing) (xs : Slice Value) (i : Nat) (known : Kinds) (h : i < xs.val.length) :
    unwrapped_kinds_loop0.body ⟨xs, i⟩ known =
      .ok (.cont (⟨xs, i + 1⟩, known ||| mask (kind (item xs.val[i])))) := by
  have next : core.slice.iter.IteratorSliceIter.next (⟨xs, i⟩ : core.slice.iter.Iter Value) =
      .ok (some xs.val[i], ⟨xs, i + 1⟩) := by
    have h' : i < xs.len := by simpa using h
    simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left h']
    rfl
  simp only [unwrapped_kinds_loop0.body, next, Std.bind_ok, Std.uncurry_apply_pair, listOf access]
  generalize xs.val[i] = v
  cases v <;> simp only [kindOf, of, Kinds.union, lift, Std.bind_ok, item]
  rename_i list
  by_cases one : Slice.len (rows list) = 1#usize
  · obtain ⟨x, row, read⟩ := singleton (rows list) one
    simp only [one, ↓reduceIte, read, row, Std.bind_ok]
  · simp only [one, ↓reduceIte]
    split
    · rename_i x row
      exact absurd row (several _ one x)
    · rfl

private theorem fold (access : Backing) (xs : Slice Value) (n i : Nat) (known : Kinds)
    (left : xs.val.length - i = n) :
    unwrapped_kinds_loop0 ⟨xs, i⟩ known =
      .ok ((xs.val.drop i).foldl (fun known v => known ||| mask (kind (item v))) known) := by
  induction n generalizing i known with
  | zero =>
    have h : ¬ i < xs.len := by simp; omega
    rw [unwrapped_kinds_loop0, loop.eq_1]
    simp only [unwrapped_kinds_loop0.body, core.slice.iter.IteratorSliceIter.next, dite_eq_right h,
      Std.bind_ok, Std.uncurry_apply_pair, List.drop_eq_nil_of_le (show xs.val.length ≤ i by omega),
      List.foldl_nil]
  | succ n ih =>
    have h : i < xs.val.length := by omega
    rw [unwrapped_kinds_loop0, loop.eq_1]
    simp only [step access xs i known h, Std.bind_ok]
    rw [List.drop_eq_getElem_cons h, List.foldl_cons, ← ih (i + 1) _ (by omega)]
    rfl

private theorem all (access : Backing) (xs : Slice Value) :
    (do
      let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter xs
      unwrapped_kinds_loop0 iter Kinds.EMPTY) =
      .ok (xs.val.foldl (fun known v => known ||| mask (kind (item v))) 0#u8) := by
  have run := fold access xs _ 0 0#u8 rfl
  rw [List.drop_zero] at run
  rw [show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter xs = .ok ⟨xs, 0⟩ from rfl,
    bind_tc_ok]
  exact run

theorem unwrap (access : Backing) (args : Slice Value) :
    unwrapped_kinds args = .ok (unwrapped args) := by
  have scan := all access args
  by_cases one : Slice.len args = 1#usize
  · obtain ⟨v, row, read⟩ := singleton args one
    simp only [unwrapped_kinds, one, ↓reduceIte, read, Std.bind_ok]
    cases v
    case List xs =>
      simp only [unwrapped, row, (fields access xs).1, (fields access xs).2, Std.bind_ok, children]
      by_cases single : Slice.len (rows xs) = 1#usize
      · obtain ⟨x, inner, first⟩ := singleton (rows xs) single
        simp only [single, ↓reduceIte, first, inner, Std.bind_ok]
        cases x <;> simp only [(fields access _).1, Std.bind_ok, children]
      · simp only [single, ↓reduceIte]
        split
        · rename_i x inner
          exact absurd inner (several _ single _)
        · rfl
    all_goals
      rw [show unwrapped args = _ from by simp only [unwrapped, row]; rfl, ← row]
      exact scan
  · simp only [unwrapped_kinds, one, ↓reduceIte]
    refine scan.trans ?_
    unfold unwrapped
    split
    · rename_i xs row
      exact absurd row (several _ one _)
    · rfl

def refusal {A : Type} (items : ItemDomain) (span : Span) (op : Str) (args : BuiltinArguments) (known : Kinds) :
    Outcome (Option A) :=
  if domain items known then .Ok none
  else if domain items (unwrapped args.values) then
    .Err (subset span op (toStr "this subset does not unwrap a list argument for this call"))
  else .Err (mismatch span op)

def Checks.refused : Prop :=
  Text → Backing → ∀ (items : ItemDomain) (span : Span) (op : Str) (args : BuiltinArguments) (known : Kinds),
    inputs.closure_1.Insts.CoreOpsFunctionFnTupleResultOptionBoundAggregateEvaluationFailure.call
      (items, known, span, op, args) () = .ok (refusal items span op args known)

theorem refused : Checks.refused := by
  intro text access items span op args known
  obtain ⟨_, unwrapError, mismatchError, _⟩ := refusals text span op
  change (do
    let valid ← ItemDomain.takes items known
    if valid then Result.ok (core.result.Result.Ok none)
    else
      let failure ← item_type_error span op args items
      Result.ok (core.result.Result.Err failure)) = _
  simp only [Std.bind_tc_eq, item_type_error, takes, Std.bind_ok, unwrap access, refusal]
  cases domain items known <;> cases domain items (unwrapped args.values) <;>
    simp only [↓reduceIte, Bool.false_eq_true, unwrapError, mismatchError, Std.bind_ok]

def ordinary (items : ItemDomain) (span : Span) (op : Str) (args : BuiltinArguments) : Outcome (Option (Slice Value × Kinds)) :=
  if args.form.isSome then
    .Err (if domain items args.kinds then subset span op (toStr "list argument must be a list")
      else mismatch span op)
  else .Ok (some (args.values, args.kinds))

def elements (items : ItemDomain) (span : Span) (op : Str) (args : BuiltinArguments) : Outcome (Option (Slice Value × Kinds)) :=
  match args.values.val with
  | [] => .Err (arity span op)
  | [.Null] => .Ok none
  | [.List xs] => .Ok (some (rows xs, kinds xs))
  | _ => ordinary items span op args

def Checks.called : Prop :=
  Text → Backing → ∀ (items : ItemDomain) (span : Span) (op : Str) (args : BuiltinArguments),
    call_items span op args items = .ok (elements items span op args)

theorem called : Checks.called := by
  intro text access items span op args
  obtain ⟨first, _, third, fourth⟩ := refusals text span op
  by_cases empty : Slice.len args.values = 0#usize
  · have row : args.values.val = [] := by
      have e := congrArg UScalar.val empty
      rw [Slice.len_val] at e
      exact List.length_eq_zero_iff.mp e
    simp only [call_items, empty, ↓reduceIte, fourth, Std.bind_ok, elements, row]
  have plain : (do
      let b := core.option.Option.is_some args.form
      if b then
        let b1 ← ItemDomain.takes items args.kinds
        if b1 then
          let ef ← list_required span op
          Result.ok (core.result.Result.Err ef)
        else
          let ef ← kinds_mismatch span op
          Result.ok (core.result.Result.Err ef)
      else Result.ok (core.result.Result.Ok (some (args.values, args.kinds)))) =
      Result.ok (ordinary items span op args) := by
    cases form : args.form <;> cases accepts : domain items args.kinds <;>
      simp only [ordinary, form, core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte,
        takes, accepts, first, third, Std.bind_ok]
  simp only [call_items, empty, ↓reduceIte]
  by_cases one : Slice.len args.values = 1#usize
  · obtain ⟨v, row, read⟩ := singleton args.values one
    simp only [one, ↓reduceIte, read, Std.bind_ok, elements, row]
    cases v
    case Null => rfl
    case List xs => simp only [(fields access xs).1, (fields access xs).2, Std.bind_ok, children]
    all_goals exact plain
  · have pos : 0 < args.values.val.length := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact empty (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact zero))
    obtain ⟨_, read, _⟩ := DivisionProof.checked (Slice.index_usize_spec args.values 0#usize pos)
    simp only [one, ↓reduceIte, read, Std.bind_ok]
    refine plain.trans ?_
    unfold elements
    split
    · rename_i row
      exact absurd (by rw [row]; rfl) (Nat.ne_of_gt pos)
    · rename_i row
      exact absurd row (several _ one _)
    · rename_i row
      exact absurd row (several _ one _)
    · rfl

def request (span : Span) (op : Str) (args : BuiltinArguments) : Outcome (Option (Slice Value)) :=
  match elements .Number span op args with
  | .Err e => .Err e
  | .Ok none => .Ok none
  | .Ok (some (xs, known)) =>
    if within 4#u8 known then .Ok (some xs)
    else refusal .Number span op args known

def bound (kind : NumericAggregate) : Outcome (Option (Slice Value)) → Outcome (Option BoundAggregate)
  | .Ok xs => .Ok (xs.map (.Numeric kind))
  | .Err e => .Err e

def Checks.numericBinding : Prop :=
  Text → Backing → ∀ (kind : NumericAggregate) (span : Span) (op : Str) (args : BuiltinArguments),
    inputs (.Numeric kind) span args op = .ok (bound kind (request span op args))

theorem numericBinding : Checks.numericBinding := by
  intro text access kind span op args
  simp only [inputs, Std.bind_ok, called text access, request]
  cases elements .Number span op args with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, bound, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok found =>
    cases found with
    | none => simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, bound, Option.map]
    | some found =>
      obtain ⟨xs, known⟩ := found
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
        inputs.closure.Insts.CoreOpsFunctionFnTupleValueKindBool.call, of, mask, fits, refused text access]
      cases within 4#u8 known
      · cases good : domain .Number known <;> cases convertible : domain .Number (unwrapped args.values) <;>
          simp [refusal, bound, good, convertible]
      · rfl

def Checks.binding : Prop :=
  Text → Backing → ∀ (span : Span) (op : Str) (args : BuiltinArguments),
    inputs (.Numeric .Sum) span args op = .ok (bound .Sum (request span op args))

theorem binding : Checks.binding := fun text access => numericBinding text access .Sum

end
end Feelite.SumArguments
