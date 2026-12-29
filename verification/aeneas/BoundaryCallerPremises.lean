import NumberDomainProbe

/-!
Contracts of the standard-library functions that `eval::numeric::integer_power_exponent` and
`eval::builtin_scalar::quantize_target` call and that have no body in the model.
-/

namespace Feelite.BoundaryCallerPremises

open Aeneas Aeneas.Std

abbrev UnsignedAbsFn := I64 → Result U64
abbrev NarrowFn := U64 → Result (core.result.Result U32 core.num.error.TryFromIntError)
abbrev OkFn := ∀ {T E : Type}, core.result.Result T E → Result (Option T)
abbrev AndThenFn :=
  ∀ {T U F : Type}, core.ops.function.FnOnce F T (Option U) → Option T → F → Result (Option U)
abbrev FilterFn :=
  ∀ {T P : Type}, core.ops.function.FnOnce P T Bool → Option T → P → Result (Option T)
abbrev OkOrElseFn :=
  ∀ {T E F : Type}, core.ops.function.FnOnce F Unit E → Option T → F →
    Result (core.result.Result T E)
abbrev ThenSomeFn := ∀ {T : Type}, Bool → T → Result (Option T)
abbrev ContainsU32Fn := core.ops.range.RangeInclusive U32 → U32 → Result Bool
abbrev ContainsI64Fn := core.ops.range.RangeInclusive I64 → I64 → Result Bool

def UnsignedAbsPremise (f : UnsignedAbsFn) : Prop :=
  ∀ v : I64, ∃ m : U64, f v = .ok m ∧ m.val = v.val.natAbs

def NarrowPremise (f : NarrowFn) : Prop :=
  ∀ v : U64,
    (v.val < 2 ^ 32 → ∃ n : U32, f v = .ok (.Ok n) ∧ n.val = v.val) ∧
    (2 ^ 32 ≤ v.val → ∃ error, f v = .ok (.Err error))

def okModel : OkFn := fun r =>
  match r with
  | .Ok v => .ok (some v)
  | .Err _ => .ok none

def andThenModel : AndThenFn := fun callback value g =>
  match value with
  | none => .ok none
  | some x => callback.call_once g x

def filterModel : FilterFn := fun callback value predicate =>
  match value with
  | none => .ok none
  | some x => do
    let keep ← callback.call_once predicate x
    .ok (if keep then some x else none)

def okOrElseModel : OkOrElseFn := fun callback value g =>
  match value with
  | some x => .ok (.Ok x)
  | none => do
    let error ← callback.call_once g ()
    .ok (.Err error)

def thenSomeModel : ThenSomeFn := fun flag value => .ok (if flag then some value else none)

def OkPremise (f : OkFn) : Prop :=
  ∀ {T E : Type} (r : core.result.Result T E), f r = okModel r

def AndThenPremise (f : AndThenFn) : Prop :=
  ∀ {T U F : Type} (callback : core.ops.function.FnOnce F T (Option U)) (value : Option T)
    (g : F), f callback value g = andThenModel callback value g

def FilterPremise (f : FilterFn) : Prop :=
  ∀ {T P : Type} (callback : core.ops.function.FnOnce P T Bool) (value : Option T)
    (predicate : P), f callback value predicate = filterModel callback value predicate

def OkOrElsePremise (f : OkOrElseFn) : Prop :=
  ∀ {T E F : Type} (callback : core.ops.function.FnOnce F Unit E) (value : Option T) (g : F),
    f callback value g = okOrElseModel callback value g

def ThenSomePremise (f : ThenSomeFn) : Prop :=
  ∀ {T : Type} (flag : Bool) (value : T), f flag value = thenSomeModel flag value

/-- A range that has not been iterated contains exactly the values between its bounds. -/
def ContainsU32Premise (f : ContainsU32Fn) : Prop :=
  ∀ low high v : U32, f ⟨low, high, false⟩ v = .ok (decide (low.val ≤ v.val ∧ v.val ≤ high.val))

def ContainsI64Premise (f : ContainsI64Fn) : Prop :=
  ∀ low high v : I64, f ⟨low, high, false⟩ v = .ok (decide (low.val ≤ v.val ∧ v.val ≤ high.val))

structure ExponentContractsFor (unsignedAbs : UnsignedAbsFn) (narrow : NarrowFn) (ok : OkFn)
    (andThen : AndThenFn) (contains : ContainsU32Fn) (thenSome : ThenSomeFn) : Prop where
  unsignedAbsHolds : UnsignedAbsPremise unsignedAbs
  narrowHolds : NarrowPremise narrow
  okHolds : OkPremise ok
  andThenHolds : AndThenPremise andThen
  containsHolds : ContainsU32Premise contains
  thenSomeHolds : ThenSomePremise thenSome

structure ScaleContractsFor (filter : FilterFn) (okOrElse : OkOrElseFn)
    (contains : ContainsI64Fn) : Prop where
  filterHolds : FilterPremise filter
  okOrElseHolds : OkOrElsePremise okOrElse
  containsHolds : ContainsI64Premise contains

noncomputable abbrev extractedOk : OkFn := fun r => feelite.core.result.Result.ok r
noncomputable abbrev extractedAndThen : AndThenFn := fun callback value g =>
  feelite.core.option.Option.and_then callback value g
noncomputable abbrev extractedFilter : FilterFn := fun callback value predicate =>
  feelite.core.option.Option.filter callback value predicate
noncomputable abbrev extractedOkOrElse : OkOrElseFn := fun callback value g =>
  feelite.core.option.Option.ok_or_else callback value g
noncomputable abbrev extractedThenSome : ThenSomeFn := fun flag value =>
  feelite.core.bool.Bool.then_some flag value

abbrev ExponentContracts := ExponentContractsFor feelite.core.num.I64.unsigned_abs
  feelite.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from extractedOk extractedAndThen
  (feelite.core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
    core.cmp.PartialOrdU32)
  extractedThenSome

abbrev ScaleContracts := ScaleContractsFor extractedFilter extractedOkOrElse
  (feelite.core.ops.range.RangeInclusive.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
    core.cmp.PartialOrdI64)

private def unsignedAbsModel : UnsignedAbsFn := fun v =>
  .ok (U64.ofNatCore v.val.natAbs (by scalar_tac))

private def narrowModel : NarrowFn := fun v =>
  if fits : v.val < 2 ^ 32 then .ok (.Ok (U32.ofNatCore v.val (by scalar_tac))) else .ok (.Err ())

theorem exponentPremisesJointlySatisfiable :
    ∃ (unsignedAbs : UnsignedAbsFn) (narrow : NarrowFn) (ok : OkFn) (andThen : AndThenFn)
      (contains : ContainsU32Fn) (thenSome : ThenSomeFn),
      ExponentContractsFor unsignedAbs narrow ok andThen contains thenSome :=
  ⟨unsignedAbsModel, narrowModel, okModel, andThenModel,
    fun range v => .ok (decide (range.start.val ≤ v.val ∧ v.val ≤ range.end.val)), thenSomeModel,
    ⟨fun _ => ⟨_, rfl, rfl⟩,
      fun _ => ⟨fun fits => ⟨_, dite_eq_left fits, rfl⟩,
        fun large => ⟨(), dite_eq_right (Nat.not_lt.mpr large)⟩⟩,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

theorem scalePremisesJointlySatisfiable :
    ∃ (filter : FilterFn) (okOrElse : OkOrElseFn) (contains : ContainsI64Fn),
      ScaleContractsFor filter okOrElse contains :=
  ⟨filterModel, okOrElseModel,
    fun range v => .ok (decide (range.start.val ≤ v.val ∧ v.val ≤ range.end.val)),
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

#print axioms exponentPremisesJointlySatisfiable
#print axioms scalePremisesJointlySatisfiable

end Feelite.BoundaryCallerPremises
