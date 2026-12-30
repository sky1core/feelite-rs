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
open AtomExtract.«syntax».parser (Parser)
open OutcomeCall.«syntax».ast (Expr)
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

private theorem atIndex (names : Names) (i : Usize) (h : i.val < names.val.length) :
    Slice.index_usize names i = .ok names.val[i.val] := by
  have found := Slice.index_usize_spec names i h
  generalize Slice.index_usize names i = res at *
  cases res with
  | ret x => rw [(WP.spec_ok x).1 found]
  | vis _ _ => simp only [WP.spec_vis] at found
  | div => simp only [WP.spec_div] at found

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

theorem resolve_slot (shared : NamesShared ctx.view)
    (p : Parser) (declared : p.declarations = ctx.names) (empty : p.scopes.val = [])
    (span : Span)
    (raw : Str) (i : Usize) (same : ctx.Slot raw i) :
    ∃ key : Key, deref alloc.alloc.Global key = .ok raw ∧
      p.resolve_plain_reference raw span false = .ok (.Ok (.Finished (host span i key)), p) := by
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
  simp only [Parser.resolve_plain_reference, outside p raw empty, Aeneas.Std.bind_ok,
    declared, hit, Bool.false_eq_true, ↓reduceIte, fetch, clone, Parser.leaf, host]

theorem resolve_listed (shared : NamesShared ctx.view)
    (p : Parser) (declared : p.declarations = ctx.names) (empty : p.scopes.val = [])
    (span : Span)
    (raw : Str) (known : Listed ctx.view ctx.names raw) :
    ∃ i key, ctx.Slot raw i ∧ deref alloc.alloc.Global key = .ok raw ∧
      core.slice.Slice.binary_search_by lookupCmp ctx.names raw = .ok (.Ok i) ∧
      p.resolve_plain_reference raw span false = .ok (.Ok (.Finished (host span i key)), p) := by
  obtain ⟨i, a, search, atSlot, eq⟩ := listed_has_exact_slot ctx.view ctx.read ctx.order
    ctx.search ctx.names ctx.sorted raw known
  have same : ctx.Slot raw i := ⟨a, atSlot, eq⟩
  obtain ⟨key, read, run⟩ := resolve_slot ctx shared p declared empty span raw i same
  exact ⟨i, key, same, read, search, run⟩

end
end Feelite.DeclaredName
