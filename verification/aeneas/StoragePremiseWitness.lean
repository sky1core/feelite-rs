import BoundaryFinalStatementTypes
import BoundaryCallerPremises
import RootPublicationTarget
import MedianSelection
import WordOperationModels
import Batteries.Tactic.OpenPrivate

namespace Feelite.StoragePremiseWitness

open Aeneas Aeneas.Std RestatementView
open feelite.number (WideNumber WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open private find_nonzero from MedianSelection

abbrev ReadWide := Pointer → Result WideNumber
abbrev CopyWide := Pointer → Result Pointer
abbrev NewWide := WideNumber → Result Pointer
abbrev GetMut := Pointer → Result (Option WideNumber × (Option WideNumber → Pointer))
abbrev ArcCopy := ∀ {α : Type}, feelite.alloc.rcs.arc.Arc α → Result (feelite.alloc.rcs.arc.Arc α)

def WideReadsFor (read : ReadWide) : Prop := ∀ p : Pointer, read p = .ok p.val
def WideCopyValueFor (copy : CopyWide) : Prop := ∀ p q, copy p = .ok q → q = p
def WideNewValueFor (create : NewWide) : Prop := ∀ w a, create w = .ok a → a = ⟨w⟩
def WideGetMutFor (get : GetMut) : Prop := ∀ p, ∃ out, get p = .ok out ∧
  ∀ w back, out = (some w, back) → w = p.val ∧ ∀ w', back (some w') = ⟨w'⟩
def StoreValueFor (get : GetMut) (create : NewWide) (copy : CopyWide) : Prop :=
  WideGetMutFor get ∧ WideNewValueFor create ∧ WideCopyValueFor copy

def CloneReturnsFor (copy : CopyWide) (p : Pointer) : Prop := ∃ q, copy p = .ok q
def NewReturnsFor (create : NewWide) (w : WideNumber) : Prop := ∃ a, create w = .ok a
def StoreReturnsValueFor (create : NewWide) (copy : CopyWide) (w : WideNumber) : Prop :=
  NewReturnsFor create w ∧ CloneReturnsFor copy ⟨w⟩
def StoreReturnsFor (create : NewWide) (copy : CopyWide) : Prop :=
  (∀ w, NewReturnsFor create w) ∧ (∀ p, CloneReturnsFor copy p)

def ReusableFor (get : GetMut) (slots : WideSlots) : Prop :=
  let cycle := slots.slots.val.drop slots.next.val ++ slots.slots.val.take slots.next.val
  ∃ (i : Nat) (p : Pointer) (w : WideNumber) (back : Option WideNumber → Pointer),
    cycle[i]? = some (some p) ∧
    (∀ j < i, ∃ q, cycle[j]? = some (some q)) ∧ get p = .ok (some w, back)

def StoreReturnsAtFor (get : GetMut) (create : NewWide) (copy : CopyWide)
    (s : WideSlots) (w : WideNumber) : Prop :=
  CloneReturnsFor copy ⟨w⟩ ∧ (¬ ReusableFor get s → NewReturnsFor create w)

theorem wideReads_iff : WideReads ↔ WideReadsFor deref := Iff.rfl
theorem wideCopyValue_iff : WideCopyValue ↔ WideCopyValueFor cloneWide := Iff.rfl
theorem wideNewValue_iff : WideNewValue ↔ WideNewValueFor newWide := Iff.rfl
theorem wideGetMut_iff : WideGetMut ↔ WideGetMutFor getMut := Iff.rfl
theorem storeValue_iff : StoreValue ↔ StoreValueFor getMut newWide cloneWide := Iff.rfl
theorem cloneReturns_iff (p : Pointer) : CloneReturns p ↔ CloneReturnsFor cloneWide p := Iff.rfl
theorem newReturns_iff (w : WideNumber) : NewReturns w ↔ NewReturnsFor newWide w := Iff.rfl
theorem storeReturns_iff : StoreReturns ↔ StoreReturnsFor newWide cloneWide := Iff.rfl
theorem storeReturnsFor_iff (w : WideNumber) :
    RestatementView.StoreReturnsFor w ↔ StoreReturnsValueFor newWide cloneWide w := Iff.rfl
theorem reusable_iff (s : WideSlots) : Reusable s ↔ ReusableFor getMut s := Iff.rfl
theorem storeReturnsAt_iff (s : WideSlots) (w : WideNumber) :
    StoreReturnsAt s w ↔ StoreReturnsAtFor getMut newWide cloneWide s w := Iff.rfl

def PublicationReturnsFor (get : GetMut) (create : NewWide) (copy : CopyWide)
    (slots : WideSlots) (v : FixedExactDecimal) : Prop :=
  SelectsNarrow v ∨ ∃ w,
    RootCall.number.decimal_text.stored_number v = .ok (some (.Wide w)) ∧
    StoreReturnsAtFor get create copy slots w

def PublicationReturnsValueFor (create : NewWide) (copy : CopyWide) (v : FixedExactDecimal) : Prop :=
  SelectsNarrow v ∨ ∃ w,
    RootCall.number.decimal_text.stored_number v = .ok (some (.Wide w)) ∧
    StoreReturnsValueFor create copy w

theorem publicationReturns_iff (slots : WideSlots) (v : FixedExactDecimal) :
    DecimalRootCaller.PublicationReturns slots v ↔
      PublicationReturnsFor getMut newWide cloneWide slots v := Iff.rfl

theorem publicationReturnsFor_iff (v : FixedExactDecimal) :
    DecimalRootCaller.PublicationReturnsFor v ↔
      PublicationReturnsValueFor newWide cloneWide v := Iff.rfl

def PublicationChoice (v : FixedExactDecimal) : Prop :=
  SelectsNarrow v ∨ ∃ w, RootCall.number.decimal_text.stored_number v = .ok (some (.Wide w))

def OperandSearchFor (find : SliceSearch.Find U64) : Prop := SliceSearch.LastIndex find

theorem operandSearch_iff :
    BoundaryFinalStatementTypes.OperandSearch ↔
      OperandSearchFor feelite.Feelite.DivisionWordSearch.find := Iff.rfl

def MedianOperandSearchFor (find : SliceSearch.Find U64) : Prop :=
  ∀ xs : Slice U64,
    let predicate := feelite.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    let call := find predicate ⟨xs, 0⟩ ()
    ∃ pos rest, call = .ok (pos, rest) ∧
      pos.map (fun i => i.val) = (xs.val.zipIdx.reverse.find? (fun (w, _) => w != 0#u64)).map Prod.snd

theorem medianOperandSearch_iff : MedianPair.OperandSearch ↔
    MedianOperandSearchFor feelite.Feelite.DivisionWordSearch.find := Iff.rfl

abbrev Convert := I64 → Result (core.result.Result I32 core.num.error.TryFromIntError)

def I64ToI32ContractFor (convert : Convert) : Prop :=
  ∀ e : I64,
    let fits := -(2 ^ 31 : Int) ≤ e.val ∧ e.val < 2 ^ 31
    (fits → ∃ x : I32, convert e = .ok (.Ok x) ∧ x.val = e.val) ∧
    (¬ fits → ∃ err, convert e = .ok (.Err err))

theorem i64ToI32_iff : PublicClassificationSpec.I64ToI32Contract ↔ I64ToI32ContractFor
    feelite.I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from := Iff.rfl

abbrev OptionBranch := ∀ {T : Type}, Option T →
  Result (core.ops.control_flow.ControlFlow (Option Never) T)
abbrev OptionResidual := ∀ T : Type, Option Never → Result (Option T)

def StorageBranchFor (branch : OptionBranch) : Prop :=
  ∀ (value : Option Classification), branch value =
    .ok (match value with | none => .Break none | some x => .Continue x)

def StorageFromResidualFor (fromResidual : OptionResidual) : Prop :=
  fromResidual feelite.number.NumberStorage none = .ok none

theorem storageBranch_iff :
    (∀ (value : Option Classification),
      feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch value =
        .ok (match value with | none => .Break none | some x => .Continue x)) ↔
    StorageBranchFor feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch := Iff.rfl

theorem storageFromResidual_iff :
    (feelite.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      feelite.number.NumberStorage none = .ok none) ↔
    StorageFromResidualFor
      feelite.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual := Iff.rfl

def OkOrElseFor (call : BoundaryCallerPremises.OkOrElseFn) : Prop :=
  ∀ {T E F : Type} (callback : core.ops.function.FnOnce F Unit E) (value : Option T) (g : F),
    call callback value g = BoundaryCallerPremises.okOrElseModel callback value g

theorem okOrElse_iff :
    BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse ↔
      OkOrElseFor BoundaryCallerPremises.extractedOkOrElse := Iff.rfl

abbrev BitWidthFor := feelite.Feelite.LimbDigitCount.BitWidth
abbrev FromU32For := feelite.Feelite.DecimalQuantizationPremises.U32ToI128Contract
abbrev TrailingZerosFor := feelite.Feelite.DecimalQuantizationPremises.TrailingZerosContract
abbrev FirstFor := IntegerProjectionPremises.FirstPremise
abbrev UnsignedAbsFor := BoundaryCallerPremises.UnsignedAbsPremise

theorem bitWidth_iff :
    feelite.Feelite.LimbDigitCount.BitWidth feelite.core.num.U64.bit_width ↔
      BitWidthFor feelite.core.num.U64.bit_width := Iff.rfl

theorem fromU32_iff :
    feelite.Feelite.DecimalQuantizationPremises.U32ToI128Contract feelite.I128.Insts.CoreConvertFromU32.from ↔
      FromU32For feelite.I128.Insts.CoreConvertFromU32.from := Iff.rfl

theorem trailingZeros_iff :
    feelite.Feelite.DecimalQuantizationPremises.TrailingZerosContract feelite.core.num.U64.trailing_zeros ↔
      TrailingZerosFor feelite.core.num.U64.trailing_zeros := Iff.rfl

theorem first_iff :
    feelite.Feelite.IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first ↔
      FirstFor feelite.core.slice.Slice.first := Iff.rfl

theorem unsignedAbs_iff :
    BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs ↔
      UnsignedAbsFor feelite.core.num.I64.unsigned_abs := Iff.rfl

abbrev WorkspaceFirstMutFor := feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise
abbrev FirstMutFor := feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutPremise

theorem workspaceFirstMut_iff :
    feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut ↔
      WorkspaceFirstMutFor feelite.core.slice.Slice.first_mut := Iff.rfl

theorem firstMut_iff :
    feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutPremise feelite.core.slice.Slice.first_mut ↔
      FirstMutFor feelite.core.slice.Slice.first_mut := Iff.rfl

private theorem workspaceFirstMut_satisfies :
    WorkspaceFirstMutFor feelite.Feelite.ExactDecimalArithmeticPremises.firstMutModel := by
  intro s
  exact ⟨_, rfl, by split <;> intros <;> rfl⟩

def bitWidthModel (x : U64) : Result U32 :=
  let width := if x.val = 0 then 0 else Nat.log 2 x.val + 1
  .ok (U32.ofNatCore width (by
    dsimp [width]
    split
    · decide
    · have wordBound : x.val < 2 ^ 64 := U64.lt_succ_max x
      have h := Nat.log_lt_of_lt_pow (b := 2) (x := 64) (by assumption) wordBound
      change Nat.log 2 x.val + 1 < 2 ^ 32
      omega))

def widenModel (x : U32) : Result I128 :=
  .ok (I128.ofIntCore x.val (by scalar_tac))

def absModel (v : I64) : Result U64 :=
  .ok (U64.ofNatCore v.val.natAbs (by scalar_tac))

def branchModel : OptionBranch := fun value =>
  .ok (match value with | none => .Break none | some x => .Continue x)

def fromResidualModel : OptionResidual := fun _ residual =>
  match residual with
  | none => .ok none
  | some impossible => nomatch impossible

def findModel : SliceSearch.Find U64 :=
  fun p it state => SliceSearch.model p it.slice.val.length it state

def convertModel : Convert := fun e =>
  if fits : -(2 ^ 31 : Int) ≤ e.val ∧ e.val < 2 ^ 31 then
    .ok (.Ok (I32.ofIntCore e.val fits))
  else .ok (.Err ())

private theorem median_search : MedianOperandSearchFor findModel := by
  intro xs
  let predicate := feelite.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
  obtain ⟨pos, rest, run, last⟩ := SliceSearch.model_satisfies predicate (· != 0#u64)
    (fun _ => rfl) xs
  exact ⟨pos, rest, run, (find_nonzero _ _ _ last).symm⟩

private theorem convert_satisfies : I64ToI32ContractFor convertModel := by
  intro e
  constructor
  · intro fits
    exact ⟨I32.ofIntCore e.val fits, dite_eq_left fits, I32.ofInt_val_eq fits⟩
  · intro outside
    exact ⟨(), dite_eq_right outside⟩

def readModel : ReadWide := fun p => .ok p.val
def newModel : NewWide := fun w => .ok ⟨w⟩
def cloneModel : ArcCopy := fun p => .ok p
def getMutModel : GetMut := fun p =>
  .ok (some p.val, fun w => match w with | none => p | some w => ⟨w⟩)

def Satisfiable : Prop :=
  ∃ (read : ReadWide) (get : GetMut) (create : NewWide) (copy : ArcCopy)
    (find : SliceSearch.Find U64) (convert : Convert) (branch : OptionBranch)
    (fromResidual : OptionResidual) (okOrElse : BoundaryCallerPremises.OkOrElseFn)
    (bitWidth trailing : U64 → Result U32) (widen : U32 → Result I128)
    (first : IntegerProjectionPremises.FirstFn) (abs : BoundaryCallerPremises.UnsignedAbsFn)
    (firstMut : feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutFn),
    WideReadsFor read ∧ WideCopyValueFor copy ∧ WideNewValueFor create ∧ WideGetMutFor get ∧
    StoreValueFor get create copy ∧ StoreReturnsFor create copy ∧
    (∀ w, StoreReturnsValueFor create copy w) ∧
    (∀ s w, StoreReturnsAtFor get create copy s w) ∧
    (∀ s v, PublicationChoice v → PublicationReturnsFor get create copy s v) ∧
    (∀ v, PublicationChoice v → PublicationReturnsValueFor create copy v) ∧
    OperandSearchFor find ∧ MedianOperandSearchFor find ∧ I64ToI32ContractFor convert ∧
    StorageBranchFor branch ∧ StorageFromResidualFor fromResidual ∧ OkOrElseFor okOrElse ∧
    BitWidthFor bitWidth ∧ FromU32For widen ∧ TrailingZerosFor trailing ∧ FirstFor first ∧ UnsignedAbsFor abs ∧
    WorkspaceFirstMutFor firstMut ∧ FirstMutFor firstMut

theorem satisfiable : Satisfiable := by
  have read : WideReadsFor readModel := fun _ => rfl
  have copy : WideCopyValueFor cloneModel := fun _ _ h => (Result.ok_injective h).symm
  have create : WideNewValueFor newModel := fun _ _ h => (Result.ok_injective h).symm
  have mutate : WideGetMutFor getMutModel := by
    intro p
    refine ⟨_, rfl, ?_⟩
    intro w back h
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  have returns : StoreReturnsFor newModel cloneModel := ⟨fun w => ⟨⟨w⟩, rfl⟩, fun p => ⟨p, rfl⟩⟩
  have atSlot : ∀ s w, StoreReturnsAtFor getMutModel newModel cloneModel s w :=
    fun _ w => ⟨returns.2 ⟨w⟩, fun _ => returns.1 w⟩
  have forValue : ∀ w, StoreReturnsValueFor newModel cloneModel w :=
    fun w => ⟨returns.1 w, returns.2 ⟨w⟩⟩
  refine ⟨readModel, getMutModel, newModel, cloneModel, findModel, convertModel,
    @branchModel, fromResidualModel, @BoundaryCallerPremises.okOrElseModel,
    bitWidthModel, (fun w => .ok (DecimalNormalization.trailingModel w)), widenModel,
    (fun s => .ok s.val[0]?), absModel, feelite.Feelite.ExactDecimalArithmeticPremises.firstMutModel, read, copy, create, mutate, ⟨mutate, create, copy⟩, returns, forValue, atSlot,
    ?_, ?_, SliceSearch.model_satisfies, median_search, convert_satisfies,
    ?_, rfl, fun _ _ _ => rfl, fun _ => ⟨_, rfl, rfl⟩, ?_,
    fun w => ⟨_, rfl, DecimalNormalization.trailing_correct w⟩, fun _ => rfl, fun _ => ⟨_, rfl, rfl⟩,
    workspaceFirstMut_satisfies, fun s _ => workspaceFirstMut_satisfies s⟩
  · intro s v h
    rcases h with narrow | ⟨w, selected⟩
    · exact Or.inl narrow
    · exact Or.inr ⟨w, selected, atSlot s w⟩
  · intro v h
    rcases h with narrow | ⟨w, selected⟩
    · exact Or.inl narrow
    · exact Or.inr ⟨w, selected, forValue w⟩
  · intro value
    cases value <;> rfl
  · intro x
    exact ⟨_, rfl, I128.ofInt_val_eq _⟩

#print axioms wideReads_iff
#print axioms wideCopyValue_iff
#print axioms wideNewValue_iff
#print axioms wideGetMut_iff
#print axioms storeValue_iff
#print axioms cloneReturns_iff
#print axioms newReturns_iff
#print axioms storeReturns_iff
#print axioms storeReturnsFor_iff
#print axioms reusable_iff
#print axioms storeReturnsAt_iff
#print axioms publicationReturns_iff
#print axioms publicationReturnsFor_iff
#print axioms operandSearch_iff
#print axioms medianOperandSearch_iff
#print axioms i64ToI32_iff
#print axioms storageBranch_iff
#print axioms storageFromResidual_iff
#print axioms okOrElse_iff
#print axioms bitWidth_iff
#print axioms fromU32_iff
#print axioms trailingZeros_iff
#print axioms first_iff
#print axioms unsignedAbs_iff
#print axioms workspaceFirstMut_iff
#print axioms firstMut_iff
#print axioms satisfiable

end Feelite.StoragePremiseWitness
