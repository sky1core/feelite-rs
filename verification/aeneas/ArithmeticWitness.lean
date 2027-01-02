import ArithmeticCalculation
import ArithmeticLowering
import NumberInputs

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open OutcomeCall.syntax.ast (Expr)
open BoundarySpec (Number)
open RestatementView (Run WideCopyValue CloneReturns cloneWide)
open OperandCall.value (Value)
open LinearArithmeticExtract.eval.linear (Lower Instr Site Operand LinearProgram)
open ExactOperators.Checks (symbol operatorName)

noncomputable section

private theorem copy_wide (p : RestatementView.Pointer) :
    LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p) =
      Std.bind (cloneWide p) (fun q => .ok (feelite.number.Repr.Wide q)) := by
  simp only [LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone,
    LinearArithmeticExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
  rfl

theorem copy_number (n : Number) :
    let copy := LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone n
    match n with
    | .Narrow _ => copy = .ok n
    | .Wide p => WideCopyValue → Run (CloneReturns p) copy (· = n) := by
  cases n with
  | Narrow n =>
    simp only [LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearArithmeticExtract.number.Repr.Insts.CoreCloneClone.clone,
      LinearArithmeticExtract.number.NarrowNumber.Insts.CoreCloneClone.clone, Std.bind_ok]
  | Wide p =>
    dsimp only
    rw [copy_wide]
    intro content
    refine ⟨?_, ?_⟩
    · intro out eq
      obtain ⟨q, cloned, returned⟩ := NumberStorageProof.bind_returned eq
      exact (Result.ok_injective returned).symm.trans
        (congrArg feelite.number.Repr.Wide (content p q cloned))
    · rintro ⟨q, cloned⟩
      exact ⟨.Wide q, by rw [cloned, Std.bind_ok]⟩

theorem copied_value {a b : Number}
    (copied : LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone a = .ok b)
    (content : RestatementView.IsNarrow b ∨ WideCopyValue) : b = a := by
  cases a with
  | Narrow n => exact Result.ok_injective (copied.symm.trans (copy_number (.Narrow n)))
  | Wide p =>
    rw [copy_wide] at copied
    obtain ⟨q, _, out⟩ := NumberStorageProof.bind_returned copied
    have shape : b = .Wide q := (Result.ok_injective out).symm
    have copiedContent : WideCopyValue := content.resolve_left (by
      intro narrow
      rw [shape] at narrow
      exact narrow)
    exact ((copy_number (.Wide p) copiedContent).1 b) (by rwa [copy_wide])

theorem increment (x : U32) (room : x.val < U32.max) :
    ∃ y : U32, (x + 1#u32 : Result U32) = .ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y, eq, val⟩ := NumberInputs.checked (U32.add_spec (x := x) (y := 1#u32) (by scalar_tac))
  exact ⟨y, eq, by simpa using val⟩

theorem guarded_count {e : Expr} {k : Nat} {op : Str} {x : Expected}
    (tree : Calculation e k op x) {destination : Option U32} {out : Operand}
    {code : List (Instr × Site)} (order : Order e destination out code) :
    code.length ≤ k := by
  induction tree generalizing destination out code with
  | number kind _ =>
    cases order with
    | number | copy => simp
    | negate kind' | binary kind' => cases kind.symm.trans kind'
  | sign kind _ ih =>
    cases order with
    | negate kind' child =>
      cases kind.symm.trans kind'
      simpa using Nat.succ_le_succ (ih child)
    | number kind' | copy kind' | binary kind' => cases kind.symm.trans kind'
  | apply kind _ _ ihLeft ihRight =>
    cases order with
    | binary kind' left right _ =>
      cases kind.symm.trans kind'
      have l := ihLeft left
      have r := ihRight right
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    | number kind' | copy kind' | negate kind' => cases kind.symm.trans kind'

theorem calculation_operation {e : Expr} {k : Nat} {op : Str} {x : Expected}
    (tree : Calculation e k op x) (s : Lower) :
    Lower.operation s e = .ok (.Static op, s) := by
  cases tree with
  | number kind _ => simp [Lower.operation, kind]
  | sign kind _ => simp [Lower.operation, kind]
  | @apply _ _ _ o _ _ _ _ _ _ kind _ _ =>
    have spelled : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
    simp [Lower.operation, kind, spelled]

theorem bind_result {A B : Type} {run : Result A} {f : A → Result B} {out : B}
    (done : Std.bind run f = .ok out) : ∃ value, run = .ok value ∧ f value = .ok out := by
  cases h : run using Result.cases with
  | ret value => exact ⟨value, rfl, by simpa only [h, Std.bind_ok] using done⟩
  | vis effect k => rw [h] at done; simp at done
  | div => rw [h] at done; simp at done

private theorem finish_output {s t : Lower} {mark dest : U32} {out : Operand}
    (done : Lower.finish_expr s mark dest = .ok (out, t)) : out = .Temp dest := by
  unfold Lower.finish_expr at done
  obtain ⟨_, _, done⟩ := bind_result done
  exact (Prod.mk.inj (Result.ok_injective (by simpa only [lift, Std.bind_ok] using done : _))).1.symm

theorem lowering_plan {e : Expr} {k : Nat} {op : Str} {x : Expected}
    (tree : Calculation e k op x) {s t : Lower} {destination : Option U32} {out : Operand}
    (done : Lower.lower_expr s e e.kind destination = .ok (out, t)) :
    Lowered e destination s out t := by
  induction tree generalizing s t destination out with
  | @number e n kind _ =>
    rw [Lower.lower_expr, ← withReserve] at done
    obtain ⟨⟨dest, next, registers⟩, alloc, done⟩ := bind_result (by simpa only [bind_tc_eq] using done)
    simp only [kind, Lower.place_constant, Lower.constant, Std.bind_assoc] at done
    obtain ⟨copied, clone, done⟩ := bind_result (by simpa only [bind_tc_eq] using done)
    obtain ⟨⟨index, constants⟩, constant, done⟩ := bind_result done
    simp only [Std.uncurry_apply_pair, Std.bind_ok, place_eq _ _ _ _ _ kind] at done
    obtain ⟨last, leaf, done⟩ := bind_result (by simpa only [bind_tc_eq] using done)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    exact .number kind alloc clone constant leaf
  | @sign e a _ _ _ kind _ ih =>
    rw [Lower.lower_expr, ← withReserve] at done
    obtain ⟨⟨dest, next, registers⟩, alloc, done⟩ := bind_result (by simpa only [bind_tc_eq] using done)
    simp only [kind, operand_eq, Lower.emit, Lower.operation, Std.bind_ok, Std.uncurry_apply_pair] at done
    obtain ⟨⟨operand, child⟩, lowered, done⟩ := bind_result done
    simp only [Std.uncurry_apply_pair] at done
    obtain ⟨⟨pc, emitted⟩, emit, done⟩ := bind_result done
    simp only [Std.uncurry_apply_pair] at done
    have result : out = .Temp dest := finish_output done
    subst out
    exact .negate kind alloc (ih lowered) emit done
  | @apply e a b o _ _ _ _ _ _ kind _ _ ihl ihr =>
    rw [Lower.lower_expr, ← withReserve] at done
    obtain ⟨⟨dest, next, registers⟩, alloc, done⟩ := bind_result (by simpa only [bind_tc_eq] using done)
    have spelled : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
    simp only [kind, operand_eq, Lower.emit, Lower.operation, spelled, Std.bind_ok, Std.uncurry_apply_pair] at done
    obtain ⟨⟨left, afterLeft⟩, loweredLeft, done⟩ := bind_result done
    simp only [Std.uncurry_apply_pair] at done
    obtain ⟨⟨right, afterRight⟩, loweredRight, done⟩ := bind_result done
    simp only [Std.uncurry_apply_pair] at done
    obtain ⟨⟨pc, emitted⟩, emit, done⟩ := bind_result done
    simp only [Std.uncurry_apply_pair] at done
    have result : out = .Temp dest := finish_output done
    subst out
    exact .binary kind alloc (ihl loweredLeft) (ihr loweredRight) spelled emit done


end
end Feelite.NestedArithmetic
