import PlainCalls
import FindProof
import InputLookupIndex
import InputRow
import OrderingKey
import LinearOrdering

namespace Feelite.DeclaredName

open Aeneas Aeneas.Std Result
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open AtomExtract.«syntax».parser (LocalBinding LocalScope OpenBracket Parser)
open OutcomeCall.«syntax».ast (Bracket Expr)
open feelite.diagnostic (Span)
open OrderingEvaluation (Key)
open OutcomeCall.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref (deref)

noncomputable section

def NamesShared (view : Key → Str) : Prop :=
  (∀ key : Key, alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone key = .ok key) ∧
  ∀ key : Key, deref alloc.alloc.Global key = .ok (view key)

theorem NamesShared.stored {view : Key → Str} (shared : NamesShared view) (key : Key) :
    ∃ stored, alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone key = .ok stored ∧
    deref alloc.alloc.Global stored = .ok (view key) :=
  ⟨key, shared.1 key, shared.2 key⟩

def host (span : Span) (i : Usize) (key : Key) : Expr :=
  .mk span (.Host i key) 1#u32

private theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem atIndex (names : Names) (i : Usize) (h : i.val < names.val.length) :
    Slice.index_usize names i = .ok names.val[i.val] := by
  obtain ⟨_, run, value⟩ := checked (Slice.index_usize_spec names i h)
  rw [run, value]

variable {env : Environment} (ctx : Lookup env)

theorem selection {raw : Str} {slot : Usize} (same : ctx.Slot raw slot) :
    HostLookup.«syntax».parser.find_ordered_name
      Parser.resolve_plain_reference.closure.Insts.CoreOpsFunctionFnTupleUsizeOrdering (Slice.len ctx.names)
      (ctx.names, raw) = .ok (.Ok slot) := by
  obtain ⟨key, atSlot, eq⟩ := same
  apply OrderedName.find_ordered_name_hit
  · rw [Slice.len_val]
    exact (List.getElem?_eq_some_iff.mp atSlot).choose
  intro mid bound
  rw [Slice.len_val] at bound
  change mid.val < ctx.names.val.length at bound
  have chosen := compare_at_index ctx.sorted raw slot atSlot eq mid bound
  change Aeneas.Std.bind (Slice.index_usize ctx.names mid) (fun a =>
    Aeneas.Std.bind (alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global a)
      (fun s => Str.Insts.CoreCmpOrd.cmp s raw)) = _
  rw [atIndex _ _ bound, Aeneas.Std.bind_ok, ctx.read, Aeneas.Std.bind_ok, ctx.order, chosen]

theorem selected_slot_fits {raw : Str} {slot : Usize} (same : ctx.Slot raw slot)
    (capacity : ctx.names.val.length ≤ U32.max) : slot.val ≤ U32.max := by
  obtain ⟨_, atSlot, _⟩ := same
  have found := (List.getElem?_eq_some_iff.mp atSlot).choose
  exact (Nat.le_of_lt found).trans capacity

private theorem outside (p : Parser) (raw : Str) (empty : p.scopes.val = []) :
    Parser.resolve_plain_reference_loop
      { start := 0#usize, «end» := alloc.vec.Vec.len p.scopes } p.scopes raw = .ok none := by
  have zero : alloc.vec.Vec.len p.scopes = 0#usize := by
    apply UScalar.eq_of_val_eq
    change p.scopes.val.length = 0
    rw [empty]
    rfl
  rw [zero, Parser.resolve_plain_reference_loop, loop.eq_1]
  simp only [Parser.resolve_plain_reference_loop.body, core.iter.range.IteratorRange.next,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, core.cmp.PartialOrdUsize]
  simp [core.cmp.impls.PartialOrdUsize.lt]

structure ScopeContents where
  bindings : LocalScope → List (Str × LocalBinding)
  get_empty : ∀ scope, bindings scope = [] → ∀ raw, LocalScope.get scope raw = .ok none

private theorem empty_scope_loop (contents : ScopeContents) (scopes : alloc.vec.Vec LocalScope)
    (empty : ∀ scope ∈ scopes.val, contents.bindings scope = []) (raw : Str)
    (r : core.ops.range.Range Usize) (ends : r.end.val = scopes.val.length) :
    Parser.resolve_plain_reference_loop r scopes raw = .ok none := by
  generalize count : r.end.val - r.start.val = n
  induction n generalizing r with
  | zero =>
    obtain ⟨⟨o, next⟩, step, item, _⟩ := checked
      (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
    rw [Parser.resolve_plain_reference_loop, loop.eq_1]
    simp only [Parser.resolve_plain_reference_loop.body, step, Std.bind_ok,
      Std.uncurry_apply_pair, item]
  | succ n ih =>
    have more : r.start.val < r.end.val := by omega
    obtain ⟨⟨o, next⟩, step, item, start, finish⟩ := checked
      (core.iter.range.IteratorRange.next_Usize_some_spec r more)
    let len := alloc.vec.Vec.len scopes
    have lenVal : len.val = scopes.val.length := rfl
    have one : (1#usize).val = 1 := rfl
    obtain ⟨last, subtractOne, lastVal, _⟩ := checked
      (UScalar.sub_spec (x := len) (y := 1#usize) (by omega))
    obtain ⟨index, subtractStart, indexVal, _⟩ := checked
      (UScalar.sub_spec (x := last) (y := r.start) (by omega))
    have bound : index.val < scopes.val.length := by omega
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice LocalScope)
        scopes index = .ok scopes.val[index.val] := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
        alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem bound]
    have miss := contents.get_empty _ (empty _ (List.getElem_mem bound)) raw
    have bodyStep : Parser.resolve_plain_reference_loop.body scopes raw r =
        .ok (.cont next) := by
      simp only [Parser.resolve_plain_reference_loop.body, step, Std.bind_ok,
        Std.uncurry_apply_pair, item, ← show len = alloc.vec.Vec.len scopes from rfl,
        subtractOne, subtractStart, get, miss]
    have remaining : Parser.resolve_plain_reference_loop next scopes raw = .ok none :=
      ih next (by rw [finish, ends]) (by rw [start, finish]; omega)
    rw [Parser.resolve_plain_reference_loop, loop.eq_1, bodyStep, Std.bind_ok]
    exact remaining

private theorem resolve_slot_value (shared : NamesShared ctx.view)
    (p : Parser) (declared : p.declarations = ctx.names)
    (span : Span)
    (raw : Str) (i : Usize) (same : ctx.Slot raw i)
    (miss : Parser.resolve_plain_reference_loop
      { start := 0#usize, «end» := alloc.vec.Vec.len p.scopes } p.scopes raw = .ok none) :
    ∃ key : Key, deref alloc.alloc.Global key = .ok raw ∧
      p.resolve_plain_reference raw span false = p.value_reference raw (host span i key) 0#usize := by
  have hit := selection ctx same
  obtain ⟨a, atSlot, eq⟩ := same
  obtain ⟨key, clone, read⟩ := shared.stored a
  have exactName : ctx.view a = raw := by
    apply Slice.ext
    exact eq
  rw [exactName] at read
  refine ⟨key, read, ?_⟩
  obtain ⟨h, ha⟩ := List.getElem?_eq_some_iff.mp atSlot
  have fetch : Slice.index_usize ctx.names i = .ok a := by rw [atIndex _ _ h, ha]
  simp only [Parser.resolve_plain_reference, miss, Aeneas.Std.bind_ok,
    declared, hit, Bool.false_eq_true, ↓reduceIte, fetch, clone, Parser.leaf, host]

theorem resolve_slot (shared : NamesShared ctx.view)
    (p : Parser) (declared : p.declarations = ctx.names) (empty : p.scopes.val = [])
    (closed : p.open_brackets.val = []) (span : Span)
    (raw : Str) (i : Usize) (same : ctx.Slot raw i) :
    ∃ key : Key, deref alloc.alloc.Global key = .ok raw ∧
      p.resolve_plain_reference raw span false = .ok (.Ok (.Finished (host span i key)), p) := by
  obtain ⟨key, read, run⟩ := resolve_slot_value ctx shared p declared span raw i same (outside p raw empty)
  refine ⟨key, read, run.trans ?_⟩
  simp only [Parser.value_reference, AtomExtract.lastBracket, Std.bind_ok,
    show p.open_brackets.deref.val = [] by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using closed,
    List.getLast?_nil]

private theorem set_last (s : Slice OpenBracket) {entry : OpenBracket}
    (last : s.val.getLast? = some entry) :
    s.setAtNat (s.length - 1) entry = s := by
  rw [List.getLast?_eq_getElem?] at last
  obtain ⟨i, eq⟩ := List.getElem?_eq_some_iff.mp last
  apply Slice.ext
  simp only [Slice.setAtNat, Slice.from_val, Slice.length]
  rw [← eq, List.set_getElem_self i]

theorem resolve_slot_open (shared : NamesShared ctx.view)
    (p : Parser) (declared : p.declarations = ctx.names)
    (contents : ScopeContents) (_nonempty : p.scopes.val ≠ [])
    (empty : ∀ scope ∈ p.scopes.val, contents.bindings scope = [])
    (span : Span) (raw : Str) (i : Usize) (same : ctx.Slot raw i)
    (opening : OpenBracket) (entry : Bracket)
    (last : p.open_brackets.val.getLast? = some opening)
    (atId : p.brackets.val[opening.id.val]? = some entry)
    (outside : 0#usize < entry.depth)
    (notItem : AtomExtract.Str.Insts.CoreCmpPartialEqStr.eq raw (toStr "item") = .ok false) :
    ∃ key : Key, deref alloc.alloc.Global key = .ok raw ∧
      p.resolve_plain_reference raw span false = (do
        let marked ← p.mark_row_brackets 0#usize (some opening.id)
        let spelling ← BinaryExtract.alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from raw
        pure (.Ok (.Finished ⟨span, .RowName
          ⟨spelling, opening.id, 0#usize, .Definition (host span i key)⟩, 1#u32⟩), marked)) := by
  obtain ⟨key, read, run⟩ := resolve_slot_value ctx shared p declared span raw i same
    (empty_scope_loop contents p.scopes empty raw _ rfl)
  refine ⟨key, read, run.trans ?_⟩
  have saved : p.brackets.set opening.id entry = p.brackets := by
    obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atId
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq]
    rw [← eq, List.set_getElem_self bound]
  have lastDeref : p.open_brackets.deref.val.getLast? = some opening := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using last
  have lastSlice : p.open_brackets.slice.val.getLast? = some opening :=
    by simpa only [alloc.vec.Vec.val] using last
  have openSaved : p.open_brackets.slice.setAtNat (p.open_brackets.slice.length - 1) opening =
      p.open_brackets.slice := set_last _ lastSlice
  simp only [Parser.value_reference, AtomExtract.lastBracket, lastDeref, Std.bind_ok,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
    atId, outside, ↓reduceIte, host, OutcomeCall.syntax.ast.Expr.span._simpLemma_]
  simp only [Parser.bracket_reference, alloc.vec.Vec.deref_mut, AtomExtract.core.slice.Slice.last_mut]
  simp [lastSlice, AtomExtract.expectBracket, core.option.Option.expect, Result.ofOption,
    alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, atId, notItem, saved,
    openSaved, Slice.length, Parser.leaf, Std.bind_ok, Std.uncurry_apply_pair, lift, bind_tc_eq]
  rfl

theorem resolve_slot_open_single (shared : NamesShared ctx.view)
    (contents : ScopeContents) (scope : LocalScope) (isEmpty : contents.bindings scope = [])
    (source : Str) (tokens : AtomExtract.«syntax».token.CompileTokens)
    (span : Span) (raw : Str) (i : Usize) (same : ctx.Slot raw i)
    (notItem : AtomExtract.Str.Insts.CoreCmpPartialEqStr.eq raw (toStr "item") = .ok false) :
    let opening : OpenBracket := ⟨0#usize, none, none⟩
    let entry : Bracket := ⟨none, 1#usize, .Index, none, false⟩
    ∃ p : Parser, p.scopes.val = [scope] ∧ p.open_brackets.val = [opening] ∧
      p.brackets.val = [entry] ∧ ∃ key : Key, deref alloc.alloc.Global key = .ok raw ∧
      p.resolve_plain_reference raw span false = (do
        let marked ← p.mark_row_brackets 0#usize (some opening.id)
        let spelling ← BinaryExtract.alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from raw
        pure (.Ok (.Finished ⟨span, .RowName
          ⟨spelling, opening.id, 0#usize, .Definition (host span i key)⟩, 1#u32⟩), marked)) := by
  intro opening entry
  let p : Parser := {
    source, tokens, cursor := 0#usize,
    scopes := alloc.vec.Vec.from [scope] (by simp; scalar_tac),
    functions := alloc.vec.Vec.new _, top_context := none, leading_groups := true,
    expression_stop := none, membership_group := none, first_top_function := none,
    declarations := ctx.names, shapes := (alloc.vec.Vec.new _).deref,
    callbacks := (alloc.vec.Vec.new _).deref,
    brackets := alloc.vec.Vec.from [entry] (by simp; scalar_tac),
    open_brackets := alloc.vec.Vec.from [opening] (by simp; scalar_tac), extent := .Whole }
  have scopes : p.scopes.val = [scope] := alloc.vec.Vec.from_val ..
  have brackets : p.brackets.val = [entry] := alloc.vec.Vec.from_val ..
  have opened : p.open_brackets.val = [opening] := alloc.vec.Vec.from_val ..
  refine ⟨p, scopes, opened, brackets, ?_⟩
  refine resolve_slot_open ctx shared p rfl contents (by simp [scopes]) ?_ span raw i same
    opening entry (by simp [opened]) (by rw [brackets]; rfl) (by decide) notItem
  intro current member
  rw [scopes, List.mem_singleton] at member
  simpa only [member] using isEmpty

theorem resolve_listed (shared : NamesShared ctx.view)
    (p : Parser) (declared : p.declarations = ctx.names) (empty : p.scopes.val = [])
    (closed : p.open_brackets.val = []) (span : Span)
    (raw : Str) (known : Listed ctx.view ctx.names raw) :
    ∃ i key, ctx.Slot raw i ∧ deref alloc.alloc.Global key = .ok raw ∧
      core.slice.Slice.binary_search_by lookupCmp ctx.names raw = .ok (.Ok i) ∧
      p.resolve_plain_reference raw span false = .ok (.Ok (.Finished (host span i key)), p) := by
  obtain ⟨i, a, search, atSlot, eq⟩ := listed_has_exact_slot ctx.view ctx.read ctx.order
    ctx.search ctx.names ctx.sorted raw known
  have same : ctx.Slot raw i := ⟨a, atSlot, eq⟩
  obtain ⟨key, read, run⟩ := resolve_slot ctx shared p declared empty closed span raw i same
  exact ⟨i, key, same, read, search, run⟩

end
end Feelite.DeclaredName
