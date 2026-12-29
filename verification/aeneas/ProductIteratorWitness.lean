import ExactProductSpec

namespace Feelite.ProductIteratorWitness
open Aeneas Aeneas.Std
open core.iter.traits.iterator (Iterator)
open core.iter.traits.collect.IntoIterator (Blanket)

private def onceReader (T : Type) : Iterator (Option T) T := {
  next := fun item => .ok (item, none)
}

private def chainReader {L R T : Type} (left : Iterator L T) (right : Iterator R T) :
    Iterator (Option L × R) T := {
  next := fun (front, tail) => do
    match front with
    | some state =>
      let (item, newState) ← left.next state
      match item with
      | some item => .ok (some item, (some newState, tail))
      | none =>
        let (item, newTail) ← right.next tail
        .ok (item, (none, newTail))
    | none =>
      let (item, newTail) ← right.next tail
      .ok (item, (none, newTail))
}

private theorem right_yields {L R T : Type} (left : Iterator L T) (right : Iterator R T)
    (items : List T) (tail : R) (yields : IteratorItems.Yields (Blanket right) tail items) :
    IteratorItems.Yields (Blanket (chainReader left right)) (none, tail) items := by
  induction items generalizing tail with
  | nil =>
    obtain ⟨next, run⟩ := yields
    refine ⟨(none, next), ?_⟩
    change right.next tail = .ok (none, next) at run
    simp only [chainReader, run, Std.bind_ok, Std.uncurry_apply_pair]
  | cons item items ih =>
    obtain ⟨next, run, more⟩ := yields
    refine ⟨(none, next), ?_, ih next more⟩
    change right.next tail = .ok (some item, next) at run
    simp only [chainReader, run, Std.bind_ok, Std.uncurry_apply_pair]

theorem chain_yields {L R T : Type} (left : Iterator L T) (right : Iterator R T)
    (xs ys : List T) (front : L) (tail : R)
    (leftYields : IteratorItems.Yields (Blanket left) front xs)
    (rightYields : IteratorItems.Yields (Blanket right) tail ys) :
    IteratorItems.Yields (Blanket (chainReader left right)) (some front, tail) (xs ++ ys) := by
  induction xs generalizing front with
  | nil =>
    obtain ⟨next, run⟩ := leftYields
    change left.next front = .ok (none, next) at run
    cases ys with
    | nil =>
      obtain ⟨after, step⟩ := rightYields
      refine ⟨(none, after), ?_⟩
      change right.next tail = .ok (none, after) at step
      simp only [chainReader, run, step, Std.bind_ok, Std.uncurry_apply_pair]
    | cons y ys =>
      obtain ⟨after, step, more⟩ := rightYields
      refine ⟨(none, after), ?_, right_yields left right ys after more⟩
      change right.next tail = .ok (some y, after) at step
      simp only [chainReader, run, step, Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    obtain ⟨next, run, more⟩ := leftYields
    refine ⟨(some next, tail), ?_, ih next more⟩
    change left.next front = .ok (some x, next) at run
    simp only [chainReader, run, Std.bind_ok, Std.uncurry_apply_pair]

private def once (x : T) : Result (Option T) := .ok (some x)
private def chain (front : L) (tail : R) : Result (Option L × R) := .ok (some front, tail)

theorem once_yields (x : T) :
    ∃ it, once x = .ok it ∧ IteratorItems.Yields (Blanket (onceReader T)) it [x] :=
  ⟨some x, rfl, none, rfl, none, rfl⟩

theorem once_chain_yields {I T : Type} (reader : Iterator I T) (front : Option T) (tail : I)
    (xs ys : List T) :
    IteratorItems.Yields (Blanket (onceReader T)) front xs →
    IteratorItems.Yields (Blanket reader) tail ys →
    ∃ it, chain front tail = .ok it ∧
      IteratorItems.Yields (Blanket (chainReader (onceReader T) reader)) it (xs ++ ys) := by
  intro hx hy
  exact ⟨_, rfl, chain_yields _ _ _ _ _ _ hx hy⟩

open feelite_decnum.fixed_exact.normalized (ExactDecimalRef)

abbrev ChainStart (Once : Type) (Chain : Type → Type) :=
  ∀ {I : Type}, Iterator I ExactDecimalRef → Once → I → Result (Chain I)

abbrev ChainNext (Once : Type) (Chain : Type → Type) :=
  ∀ {I : Type}, Iterator Once ExactDecimalRef → Iterator I ExactDecimalRef →
    Chain I → Result (Option ExactDecimalRef × Chain I)

def IteratorContractsFor (Once : Type) (Chain : Type → Type)
    (startOnce : ExactDecimalRef → Result Once) (once : Iterator Once ExactDecimalRef)
    (startChain : ChainStart Once Chain) (nextChain : ChainNext Once Chain) : Prop :=
  let onceInput := Blanket once
  (∀ x, ∃ it, startOnce x = .ok it ∧ IteratorItems.Yields onceInput it [x]) ∧
  ∀ {I : Type} (reader : Iterator I ExactDecimalRef) (first : Once) (rest : I) xs ys,
    let restInput := Blanket reader
    let chained := Blanket { next := nextChain once reader }
    IteratorItems.Yields onceInput first xs → IteratorItems.Yields restInput rest ys →
    ∃ it, startChain reader first rest = .ok it ∧ IteratorItems.Yields chained it (xs ++ ys)

theorem iteratorContracts_iff : ExactProductSpec.IteratorContracts ↔
    IteratorContractsFor (feelite_decnum.core.iter.sources.once.Once ExactDecimalRef)
      (feelite_decnum.core.iter.adapters.chain.Chain _)
      feelite_decnum.core.iter.sources.once.once
      (feelite_decnum.core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator _)
      (fun reader => feelite_decnum.core.iter.traits.iterator.Iterator.chain.default
        (feelite_decnum.core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator _) (Blanket reader))
      (fun once reader => feelite_decnum.core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next once reader) :=
  Iff.rfl

def Satisfiable : Prop :=
  ∃ (Once : Type) (Chain : Type → Type)
    (startOnce : ExactDecimalRef → Result Once) (once : Iterator Once ExactDecimalRef)
    (startChain : ChainStart Once Chain) (nextChain : ChainNext Once Chain),
    IteratorContractsFor Once Chain startOnce once startChain nextChain

theorem satisfiable : Satisfiable := by
  refine ⟨Option ExactDecimalRef, fun I => Option (Option ExactDecimalRef) × I,
    once, onceReader _, (fun _ => chain), (fun left right => (chainReader left right).next), ?_⟩
  exact ⟨once_yields, fun reader front tail xs ys => once_chain_yields reader front tail xs ys⟩

private def operandOne : ExactDecimalRef :=
  ⟨Slice.from [1#u64] (by scalar_tac), 0#i64, false⟩

example : IteratorItems.Yields (Blanket (onceReader ExactDecimalRef)) (some operandOne) [operandOne] :=
  ⟨none, rfl, none, rfl⟩

example : IteratorItems.Yields (Blanket (chainReader (onceReader ExactDecimalRef) (onceReader ExactDecimalRef)))
    (some (some operandOne), some operandOne) [operandOne, operandOne] :=
  chain_yields _ _ [operandOne] [operandOne] _ _ ⟨none, rfl, none, rfl⟩ ⟨none, rfl, none, rfl⟩

#print axioms iteratorContracts_iff
#print axioms satisfiable

end Feelite.ProductIteratorWitness
