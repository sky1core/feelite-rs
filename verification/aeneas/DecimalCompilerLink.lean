import DecimalProgram
import LinearCompileCalls
import RestatementView

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open BoundarySpec (Number)
open CompileExtract.program (compile_with_options parse_input parse ParsedExpression new_record)
open CompileExtract (cloneEnvironment)
open CompileExtract.compile_options (CompileOptions check_source_options)
open ProgramExtract.program (Program SourceRecord)
open ProgramExtract.environment (Environment)
open OutcomeCall.syntax.ast (ParsedTree)
open LinearDecimalExtract.eval.linear (LinearProgram)
open AtomExtract.syntax.token (CompileTokens)
open AtomExtract.syntax.parser (parse_declared)
open feelite.alloc.rcs.arc (Arc)

noncomputable section

open CompileExtract.program.parse_input.closure_1.Insts
  (CoreOpsFunctionFnOnceTupleShared3EnvironmentTupleShared4SliceArcStrShared5SliceShapeShared6SliceValidHostFunction)
open CompileExtract.alloc.rcs.arc.ArcStr.Insts (CoreConvertFromShared0Str)

private def empty (T : Type) := Std.Array.to_slice (Std.Array.empty T)

private theorem all (T : Type) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T))
      (Std.Array.empty T) () = .ok (empty T) := rfl

theorem compiled_literal (env : Environment) (options : CompileOptions)
    (raw : Slice U8) (source : Str) (tokens : CompileTokens)
    (names : Slice (Arc Str)) (shapes : Slice AtomExtract.host_shapes.Shape)
    (callbacks : Slice AtomExtract.host_callbacks.ValidHostFunction)
    (root : ParsedTree) (n : Number) (text : Arc Str) (record : Arc SourceRecord)
    (checked : check_source_options raw options = .ok (.Ok (source, none)))
    (scanned : LexerExtract.scan source = .ok (.Ok tokens))
    (fields : CompileExtract.core.option.Option.map_or
      CoreOpsFunctionFnOnceTupleShared3EnvironmentTupleShared4SliceArcStrShared5SliceShapeShared6SliceValidHostFunction
      (some env) (empty (Arc Str), empty AtomExtract.host_shapes.Shape,
        empty AtomExtract.host_callbacks.ValidHostFunction) () = .ok (names, shapes, callbacks))
    (parsed : parse_declared source tokens names shapes callbacks = .ok (.Ok root))
    (kind : root.root.kind = .Number n) (narrow : RestatementView.IsNarrow n)
    (cloned : CompileExtract.core.option.OptionShared0T.cloned cloneEnvironment (some env) = .ok (some env))
    (converted : CoreConvertFromShared0Str.from source = .ok text)
    (stored : new_record text none = .ok record) :
    let p : Program := ⟨DecimalProgram.literalProgram root.root.span n, some env, record⟩
    compile_with_options env raw options = .ok (.Ok p) ∧ LinearProgram.lower root = .ok p.program := by
  have copy : LinearDecimalExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n := by
    cases n with
    | Narrow n => exact DecimalProgram.copy (.Narrow n)
    | Wide _ => exact False.elim narrow
  have lowered := DecimalProgram.lowering root.root n kind (brackets := root.brackets)
  rw [copy, Std.bind_ok] at lowered
  refine ⟨?_, lowered⟩
  simp only [compile_with_options, parse, parse_input, ParsedExpression.compile, checked, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    scanned, core.result.Result.map_err, all, fields, Std.uncurry_apply_pair, core.option.Option.map,
    parsed, lowered, cloned, core.convert.IntoFrom.into, CoreConvertFromShared0Str, converted, stored]

end
end Feelite.DecimalLine
