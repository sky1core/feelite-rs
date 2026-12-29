import LinearCompileCalls
import LexerInput

namespace Feelite.ComparisonCompile

open Aeneas Aeneas.Std
open CompileExtract.program (compile compile_with_options parse_input parse ParsedExpression read_source new_record)
open CompileExtract.compile_options (CompileOptions check_source_options MAX_SOURCE_ID_BYTES)
open ProgramExtract.program (Program SourceRecord)
open AtomExtract.compile_options (MAX_SOURCE_BYTES)
open NumericLexer (Valid)
open feelite.alloc.rcs.arc (Arc)
open feelite.diagnostic (Diagnostic)
open OutcomeCall.«syntax».ast (Expr)

noncomputable section

abbrev blank : Slice U8 := Std.Array.to_slice (Std.Array.empty U8)

def Within (s : Str) : Prop :=
  ∀ limit, MAX_SOURCE_BYTES = .ok limit → s.val.length ≤ limit.val

structure Bytes : Prop where
  defaultLabel : CompileExtract.Shared0Slice.Insts.CoreDefaultDefault.default U8 = .ok blank
  isEmpty : CompileExtract.core.str.Str.is_empty blank = .ok true
  unlabeled : CompileExtract.core.bool.Bool.then_some (T := Str) false blank = .ok none
  valid : ∀ s : Slice U8, Valid s.val → feelite.core.str.converts.from_utf8 s = .ok (.Ok s)

theorem source_room : ∃ limit, MAX_SOURCE_BYTES = .ok limit ∧ limit.val ≤ 65536 := by
  have bits : (10 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have spec := UScalar.ShiftLeft_IScalar_spec 64#usize 10#i32 (UScalar.size .Usize)
    (by decide) bits rfl
  unfold MAX_SOURCE_BYTES
  generalize 64#usize <<< 10#i32 = answer at spec ⊢
  cases answer with
  | ret k =>
    have value := ((WP.spec_ok k).1 spec).1
    change k.val = (64 * (2 : ℕ)^10) % UScalar.size .Usize at value
    exact ⟨k, rfl, value.le.trans (Nat.mod_le _ _)⟩
  | vis _ _ => simp only [WP.spec_vis] at spec
  | div => simp only [WP.spec_div] at spec
theorem options (lib : Bytes) (s : Slice U8) (plain : Valid s.val) (size : Within s) :
    check_source_options s ⟨blank⟩ = .ok (.Ok (s, none)) := by
  have fits : ¬ Slice.len blank > MAX_SOURCE_ID_BYTES := by
    change ¬ (Slice.len blank).val > MAX_SOURCE_ID_BYTES.val
    rw [Slice.len_val]
    change ¬ (0 : ℕ) > 4096
    decide
  have decode := lib.valid blank (by exact ⟨[], rfl⟩)
  obtain ⟨limit, run, _⟩ := source_room
  have bound : ¬ Slice.len s > limit := by
    change ¬ (Slice.len s).val > limit.val
    rw [Slice.len_val]
    exact Nat.not_lt.mpr (size _ run)
  simp only [check_source_options, ite_eq_right fits, decode, Std.bind_ok,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    lib.isEmpty, lib.unlabeled, decide_not, decide_true, Bool.not_true,
    run, ite_eq_right bound, lib.valid s plain]

theorem basic (lib : Bytes) (lexer : NumericLexer.Library)
    (env : ProgramExtract.environment.Environment) (s : Slice U8) (valid : Valid s.val) :
    compile env s = compile_with_options env s ⟨blank⟩ := by
  have same : LexerExtract.core.str.Str.as_bytes s = .ok s := lexer.asBytes s valid
  simp only [compile, same, Std.bind_ok, CompileOptions.Insts.CoreDefaultDefault.default,
    lib.defaultLabel]

end
end Feelite.ComparisonCompile
