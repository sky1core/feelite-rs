import ComparedSource
import PreparedInputCalls
import ProgramSource

namespace Feelite.ComparisonCompile

open Aeneas Aeneas.Std
open CompileExtract.program (compile compile_with_options parse_input parse ParsedExpression read_source new_record)
open CompileExtract.compile_options (CompileOptions check_source_options MAX_SOURCE_ID_BYTES)
open ProgramExtract.program (Program SourceRecord)
open ProgramProof (Inputs read Viewed)
open NumericLexer (Valid)
open feelite.alloc.rcs.arc (Arc)
open feelite.diagnostic (Diagnostic)
open OutcomeCall.«syntax».ast (ParsedTree)
open LinearExtract.eval.linear (LinearProgram)

noncomputable section

open ProgramExtract.environment (Environment)
open AtomExtract.«syntax».token (CompileTokens)
open AtomExtract.«syntax».parser (parse_declared)
open ProgramProof (Copied Handlers)
open PrepareInput (ArcClone environment_clone)

abbrev refOf {α : Type} (a : Arc α) :=
  PrepareInputExtract.alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global a

abbrev openFields :=
  parse_input.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3EnvironmentTupleShared4SliceArcStrShared5SliceShapeShared6SliceValidHostFunction

abbrev intoText := CompileExtract.alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from

structure Storage : Prop where
  mapSome : ∀ {T U F : Type} (fn : core.ops.function.FnOnce F T U) (x : T) (d : U) (f : F),
    CompileExtract.core.option.Option.map_or fn (some x) d f = fn.call_once f x
  cloned : ∀ {T : Type} (f : core.clone.Clone T) (x : T), f.clone x = .ok x →
    CompileExtract.core.option.OptionShared0T.cloned f (some x) = .ok (some x)
  view : ∀ {T : Type} (a : Arc (Slice T)),
    refOf a = PrepareInputExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a
  handlers : ∀ h : Arc Handlers, ∃ v, refOf h = .ok v ∧ read h = .ok v
  borrowed : ∀ x : Environment, Viewed (some x)
  text : ∀ s : Str, Valid s.val → ∃ t, intoText s = .ok t ∧ read t = .ok s
  record : ∀ t : Arc Str, ∃ a, CompileExtract.newArc (SourceRecord.mk t none) = .ok a ∧
    read a = .ok ⟨t, none⟩

def empty (T : Type) := Std.Array.to_slice (Std.Array.empty T)

private theorem all (T : Type) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T))
      (Std.Array.empty T) () = .ok (empty T) := rfl

theorem copied : Copied none := by
  intro _ h
  cases h

variable {s : Str} {table : CompileTokens} {env : Environment} {names : Slice (Arc Str)} {shapes : Slice AtomExtract.host_shapes.Shape}
  (namesRead : refOf env.names = .ok names) (shapesRead : refOf env.shapes = .ok shapes) {root : ParsedTree}

include namesRead shapesRead

theorem fields {cb : Handlers} (callbacks : refOf env.callbacks = .ok cb) :
    openFields.call_once () env = .ok (names, shapes, cb) := by
  unfold refOf at namesRead shapesRead callbacks
  simp only [openFields,
    parse_input.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3EnvironmentTupleShared4SliceArcStrShared5SliceShapeShared6SliceValidHostFunction,
    parse_input.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3EnvironmentTupleShared4SliceArcStrShared5SliceShapeShared6SliceValidHostFunction.call_once,
    namesRead, shapesRead, callbacks, Std.bind_ok]

theorem built (storage : Storage) (copy : ArcClone) {cb : Handlers}
    (callbacks : refOf env.callbacks = .ok cb)
    (checked : check_source_options s ⟨blank⟩ = .ok (.Ok (s, none)))
    (seen : LexerExtract.scan s = .ok (.Ok table))
    (ok : parse_declared s table names shapes cb = .ok (.Ok root))
    {program : LinearProgram} (lowered : LinearProgram.lower root = .ok program)
    {text : Arc Str} {record : Arc SourceRecord}
    (content : intoText s = .ok text)
    (stored : CompileExtract.newArc (SourceRecord.mk text none) = .ok record) :
    compile_with_options env s ⟨blank⟩ = .ok (.Ok ⟨program, some env, record⟩) := by
  have same := storage.cloned CompileExtract.cloneEnvironment env (environment_clone env copy)
  have useFields := fields namesRead shapesRead callbacks
  have applied := (storage.mapSome openFields env
    (empty (Arc Str), empty AtomExtract.host_shapes.Shape,
      empty AtomExtract.host_callbacks.ValidHostFunction) ()).trans useFields
  unfold openFields at applied
  unfold intoText at content
  simp only [compile_with_options, parse, parse_input, ParsedExpression.compile, checked, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    seen, core.result.Result.map_err, all, applied,
    Std.uncurry_apply_pair, core.option.Option.map, ok, lowered, same,
    core.convert.IntoFrom.into, CompileExtract.alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str,
    content, new_record, stored]

theorem source (lib : Bytes) (lexer : NumericLexer.Library) (storage : Storage)
    (copy : ArcClone) (valid : Valid s.val) (size : Within s)
    (seen : LexerExtract.scan s = .ok (.Ok table))
    {cb : Handlers} (callbacks : refOf env.callbacks = .ok cb) (deref : read env.callbacks = .ok cb)
    (ok : parse_declared s table names shapes cb = .ok (.Ok root))
    {program : LinearProgram} (lowered : LinearProgram.lower root = .ok program) :
    ∃ p : Program, compile env s = .ok (.Ok p) ∧
      p.program = program ∧ p.environment = some env ∧ read_source p = .ok s ∧
      ∃ i : Inputs p, i.source.source_id = none ∧ i.text = s := by
  obtain ⟨text, create, content⟩ := storage.text s valid
  obtain ⟨record, store, get⟩ := storage.record text
  let p : Program := ⟨program, some env, record⟩
  let input : Inputs p :=
    ⟨⟨text, none⟩, s, cb, get, content, storage.borrowed env, deref, copied⟩
  refine ⟨p, ?_, rfl, rfl, ?_, input, rfl, rfl⟩
  · rw [basic lib lexer env s valid]
    exact built namesRead shapesRead storage copy callbacks (options lib s valid size) seen ok lowered create store
  · unfold ProgramProof.read at content get
    simp only [p, read_source, get, content, Std.bind_ok]

end
end Feelite.ComparisonCompile
