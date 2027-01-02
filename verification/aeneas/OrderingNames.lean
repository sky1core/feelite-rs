import OrderingMaps

namespace Feelite.OrderingInput

open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation (fetch)
open OperandCall.value (Value)

noncomputable section

variable {T I : Type} {it : InputIt T I} {env : Environment}
  {ctx : Lookup env} {table : ShapeTable ctx}
  {input : T} {cur : I} {seen : Bindings}

abbrev Arguments := List (Str × Value)

inductive Feed (iter : InputIt T I) (values : T) : I → Arguments → Prop where
  | start {first : I} (initial : iter.into_iter values = .ok first) : Feed iter values first []
  | next {prev pos : I} {rows : Arguments} {key : Str} {v : Value}
      (earlier : Feed iter values prev rows)
      (read : iter.iteratorInst.next prev = .ok (some (key, v), pos)) :
      Feed iter values pos ((key, v) :: rows)

def Valid (ctx : Lookup env) (table : ShapeTable ctx) (row : Str × Value) : Prop :=
  ∃ slot shape, ctx.Slot row.1 slot ∧ table.values.val[slot.val]? = some shape ∧
    host_shapes.Shape.check_prepared_value shape row.2 env.evaluation_limits.data_units = .ok (.Ok ())

def names (rows : Arguments) := rows.map (fun row => rawBytes row.1)

def supplied (rows : Arguments) := rows.map (fun row => (rawBytes row.1, row.2))

def Corresponds (ctx : Lookup env) (rows : Arguments) (seen : Bindings) : Prop :=
  ∀ {key i}, ctx.Slot key i → ∀ v, (i, v) ∈ seen ↔ (rawBytes key, v) ∈ supplied rows

theorem slot_iff {a b : Str} {i j : Usize} (first : ctx.Slot a i) (second : ctx.Slot b j) :
    i = j ↔ rawBytes a = rawBytes b := by
  constructor
  · rintro rfl
    obtain ⟨x, left, same⟩ := first
    obtain ⟨y, right, equal⟩ := second
    rw [left] at right
    cases right
    exact Eq.trans (Eq.symm same) equal
  · intro eq
    obtain ⟨y, right, equal⟩ := second
    exact unique_slot ctx.sorted first ⟨y, right, Eq.trans equal eq.symm⟩

variable {rows : Arguments}

theorem trace (feed : Feed it input cur rows) (distinct : (names rows).Nodup)
    (valid : ∀ r ∈ rows, Valid ctx table r) :
    ∃ stored, Prefix it input ctx table cur stored ∧ Corresponds ctx rows stored := by
  induction feed with
  | start made =>
    refine ⟨[], .start made, ?_⟩
    intro key i _ v
    simp [supplied]
  | @next prev pos items key item earlier read ih =>
    change (rawBytes key :: names items).Nodup at distinct
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp distinct
    obtain ⟨seen, before, matchesRows⟩ := ih unique
      (fun r h => valid r (List.mem_cons_of_mem _ h))
    obtain ⟨slot, shape, declared, index, accepted⟩ := valid _ List.mem_cons_self
    have free : ¬ Present seen slot := by
      rintro ⟨v, hit⟩
      have member := (matchesRows declared v).mp hit
      obtain ⟨pair, old, equal⟩ := List.mem_map.mp member
      exact absent (List.mem_map.mpr ⟨pair, old, congrArg Prod.fst equal⟩)
    refine ⟨(slot, item) :: seen, .accept before read declared free index accepted, ?_⟩
    intro other j found val
    change ((j, val) ∈ (slot, item) :: seen ↔
      (rawBytes other, val) ∈ (rawBytes key, item) :: supplied items)
    rw [List.mem_cons, List.mem_cons, matchesRows found val]
    simp only [Prod.mk.injEq, slot_iff found declared]

end
end Feelite.OrderingInput
