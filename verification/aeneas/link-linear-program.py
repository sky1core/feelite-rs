# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statement, unrecorded
from prepare_bindings import bindings, decl, once, prepared_number_domain


BUDGET = ("std.collections.hash.map.HashMap", "core.hash.BuildHasherDefault", "slot_map.SlotHasher",
          "host_callbacks.ValidHostFunction", "environment.DivisionMode.Insts.CoreDefaultDefault.default",
          "evaluation_context.EvaluationContext", "evaluation_context.EvaluationContext.is_cancelled")


def require(condition, part):
    if not condition:
        raise ValueError("Unexpected linear Program " + part)


def compact(source):
    return " ".join(source.split())


def header(program, imports):
    head, _ = program.split("namespace ProgramExtract\n", 1)
    return once(head, "module\npublic import Aeneas\n@[expose] public section",
                imports) + "namespace ProgramExtract\n\n"


def export_alias(key, namespace, constructors):
    target = f"{namespace}.{key}"
    return (f"abbrev {key} := {target}\n\nnamespace {key}\n"
            f"export {target} ({constructors})\nend {key}")


def link_inputs(program, p, w, scale_source, here):
    domain = source_path(here, "NumberDomainProbe.lean").read_text()
    operand = source_path(here, "OperandCalls.lean").read_text()
    for key in ("alloc.rcs.arc.Arc", "diagnostic.Span", "diagnostic.Diagnostic", "environment.DivisionMode"):
        require(compact(statement(p[key])) == compact(decl(domain, key)), key + " input alias")
    key = "value.Value"
    require(compact(statement(p[key])) == compact(decl(operand, key)), key + " input alias")
    key = "core.option.Option.map_or"
    require(compact(statement(w[key])) == compact(decl(domain, key)), key + " input alias")
    key = "core.option.Option.Insts.CoreCloneClone.clone"
    head, sep, _ = decl(domain, key).partition(":=")
    require(sep, key + " shared body")
    stub = once(compact(head), "def " + key, "axiom " + key)
    stub = once(stub, " (self : Option T) : ", " : Option T → ")
    require(compact(statement(p[key])) == stub, key + " input signature")

    scale = "feelite_decnum.DecimalScale"
    scale_defs = declarations(scale_source.replace("@[global_simps, irreducible] def ", "@[global_simps, irreducible]\ndef "))
    require(statement(scale_defs["DecimalScale"]).replace("DecimalScale", scale) == statement(p[scale]),
            "default scale representation")
    default_scale = once(scale_defs["DecimalScale.DEFAULT"],
                         "def DecimalScale.DEFAULT : DecimalScale", f"def {scale}.DEFAULT : {scale}")
    require(statement(default_scale).startswith(f"def {scale}.DEFAULT : {scale} := "), "default scale definition")
    mode = "environment.DivisionMode"
    default_mode = mode + ".Insts.CoreDefaultDefault.default"
    require(compact(statement(w[default_mode])).startswith(f"def {default_mode} : Result {mode} := "),
            "default division mode definition")
    parts = [
        p["core.alloc.AllocatorClone"],
        p["core.hash.BuildHasherDefault"],
        p["core.iter.traits.iterator.Iterator.map.default"],
        p["core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next"],
        p["core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator"],
        p["core.option.Option.as_ref"],
        "abbrev core.option.Option.map_or {T U F : Type _} := @feelite.core.option.Option.map_or T U F",
        "abbrev core.option.Option.Insts.CoreCloneClone.clone {T : Type _} := @feelite.core.option.Option.Insts.CoreCloneClone.clone T",
        p["core.option.Option.Insts.CoreDefaultDefault.default"],
        p["std.collections.hash.map.HashMap"],
        p["alloc.alloc.Global.Insts.CoreAllocAllocatorClone"],
        "abbrev alloc.rcs.arc.Arc := feelite.alloc.rcs.arc.Arc",
        p["alloc.rcs.arc.Arc.ptr_eq"],
        p["alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone"],
        p["alloc.rcs.arc.Arc.Insts.CoreCloneClone"],
        p["alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"],
        p["alloc.rcs.arc.ArcSlice.Insts.CoreDefaultDefault.default"],
        p[scale],
        default_scale,
        "abbrev diagnostic.Span := feelite.diagnostic.Span",
        "abbrev diagnostic.Diagnostic := feelite.diagnostic.Diagnostic",
        p["diagnostic.Diagnostic.at_source"],
        export_alias(mode, "feelite", "Div DivRound Floor Ceil"),
        w[default_mode],
        p["host_shapes.Shape"],
        p["host_callbacks.ValidHostFunction"],
        p["environment.EnvironmentIdentity"],
        p["environment.EvaluationLimits"],
        p["environment.Environment"],
        "abbrev value.Value := OperandCall.value.Value",
        p["slot_map.SlotHasher"],
        p["environment.PreparedInputData"],
        p["environment.PreparedInput"],
        p["evaluation_context.ContextValue"],
        p["evaluation_context.CancellationSignal"],
        p["evaluation_context.EvaluationContext"],
        p["evaluation_context.CancellationSignal.is_cancelled"],
        p["Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0CancellationSignalBool.call_once"],
        p["Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0CancellationSignalBool"],
        p["evaluation_context.EvaluationContext.Insts.CoreDefaultDefault.default"],
        p["evaluation_context.EvaluationContext.new"],
        p["evaluation_context.EvaluationContext.is_cancelled"],
    ]
    return header(program, "import OutcomeCalls") + "\n\n".join(parts) + "\n\nend ProgramExtract\n"


def link(program, wrapper, linear, scale_source, budget, here):
    p = declarations(program)
    w = declarations(wrapper)
    for key in ("environment.Environment", "environment.PreparedInputData",
                "outcome.RuntimeFailure", "outcome.EvaluationOutcome", "std.collections.hash.map.HashMap",
                "slot_map.SlotHasher", "core.hash.BuildHasherDefault", "host_callbacks.ValidHostFunction",
                "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref", "environment.DivisionMode",
                "environment.EvaluationLimits"):
        require(compact(statement(p[key])) == compact(statement(w[key])), key)
    key = "eval.linear.LinearProgram"
    require(statement(p[key]) == f"axiom {key} : Type", key)
    fields = compact(decl(linear, key)).replace("OperandCall.value.Value", "value.Value")
    fields = fields.replace("OperandCall.alloc.rcs.arc.Arc", "alloc.rcs.arc.Arc")
    require(compact(statement(w[key])) == fields, "linear program fields")
    require(compact(statement(w["eval.source_eval.evaluate"])) ==
            "axiom eval.source_eval.evaluate : eval.state.Evaluation → eval.linear.LinearProgram → "
            "alloc.vec.Vec value.Value → Std.Usize → Result ((core.result.Result value.Value "
            "eval.failure.EvaluationFailure) × eval.state.Evaluation × (alloc.vec.Vec value.Value))",
            "evaluator signature")
    require(compact(statement(p["eval.evaluate_host_aware"])) ==
            "axiom eval.evaluate_host_aware : eval.linear.LinearProgram → "
            "Option (alloc.rcs.arc.Arc environment.PreparedInputData) → Option environment.Environment → "
            "evaluation_context.EvaluationContext → alloc.vec.Vec value.Value → number.WideSlots → "
            "Result ((core.result.Result outcome.EvaluationOutcome outcome.RuntimeFailure) "
            "× (alloc.vec.Vec value.Value) × number.WideSlots)",
            "public host-aware signature")

    scale = "feelite_decnum.DecimalScale"
    require(statement(w[scale]) == f"axiom {scale} : Type" and
            compact(statement(w[scale + ".DEFAULT"])) == f"axiom {scale}.DEFAULT : Result {scale}",
            "default decimal scale")
    wide = "number.WideSlots"
    default_wide = wide + ".Insts.CoreDefaultDefault.default"
    wide_instance = default_wide.removesuffix(".default")
    domain = source_path(here, "NumberDomainProbe.lean").read_text()
    require(compact(statement(p[wide])) == compact(statement(w[wide])) == compact(decl(domain, wide)),
            "wide slot representation")
    require(compact(statement(p[default_wide])) == compact(statement(w[default_wide])) ==
            f"def {default_wide} : Result {wide} := do ok {{ slots := "
            "(Array.make 8#usize [ none, none, none, none, none, none, none, none ]), next := 0#usize }",
            "wide slot initialization")
    require(compact(statement(w[wide_instance])) ==
            f"def {wide_instance} : core.default.Default {wide} := {{ default := {default_wide} }}",
            "wide slot default instance")
    take = "core.mem.take"
    require(compact(statement(w[take])) ==
            f"axiom {take} {{T : Type _}} (defaultDefaultInst : core.default.Default T) : T → Result (T × T)",
            "wide slot move")
    inputs = link_inputs(program, p, w, scale_source, here)
    for key in ("program.Program", "program.SourceRecord"):
        require(key in p, key)

    state = "eval.state.Evaluation"
    require(compact(statement(w[state])) == compact(decl(budget, state)), "evaluation state alias")
    limits = "environment.EvaluationLimits"
    require(compact(statement(p[limits])) == compact(decl(budget, limits)), "evaluation limits alias")
    key = state + ".with_context"
    slots = ("Option (std.collections.hash.map.HashMap Std.Usize value.Value "
             "(core.hash.BuildHasherDefault slot_map.SlotHasher) alloc.alloc.Global)")
    target = arrow_type(key, once(compact(decl(budget, key)), slots, "InputSlots"))
    target = once(target, "InputSlots", slots)
    require(compact(statement(w[key])) == f"axiom {key} : {target}", "evaluation state constructor alias")
    outcome = source_path(here, "OutcomeCalls.lean").read_text()
    runtime = "outcome.RuntimeFailure"
    result = "outcome.EvaluationOutcome"
    for key, model in ((runtime, source_path(here, "FailureConversions.lean").read_text()), (result, outcome)):
        require(compact(statement(p[key])) == compact(decl(model, key)), key + " alias")
    key = result + ".into_value_result"
    require(compact(statement(p[key])) == f"axiom {key} : {arrow_type(key, decl(outcome, key))}",
            "outcome value projection alias")
    key = "alloc.vec.Vec.Insts.CoreDefaultDefault.default"
    require(compact(statement(p[key])) ==
            compact(once(decl(linear, key), " := ok (alloc.vec.Vec.new T)", "")).replace("def ", "axiom ", 1),
            "empty vector alias")
    aliases = "\n\n".join((
        f"abbrev {state} := PowerBudgetExtract.{state}",
        f"abbrev {state}.with_context := PowerBudgetExtract.{state}.with_context",
        export_alias(runtime, "feelite",
                     "Diagnostic EnvironmentMismatch Cancelled HostPanic HostError InvalidHostReport HostInvalidValue"),
        export_alias(result, "OutcomeCall", "Value NullWithError WithWarnings Invalid"),
    )) + """

abbrev eval.linear.LinearProgram := LinearExtract.eval.linear.LinearProgram
abbrev eval.linear.Operation.text := LinearExtract.eval.linear.Operation.text
abbrev eval.source_eval.evaluate := LinearExtract.eval.source_eval.evaluate
abbrev alloc.vec.Vec.Insts.CoreDefaultDefault.default := LinearExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default
abbrev eval.publication.validate := PublicationExtract.eval.publication.validate
abbrev eval.semantic_outcome := OutcomeCall.eval.semantic_outcome
abbrev eval.failure.EvaluationFailure := feelite.eval.failure.EvaluationFailure
abbrev outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic :=
  PowerBudgetExtract.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic

"""
    parts = [f"abbrev {wide} := feelite.{wide}", p[default_wide], w[wide_instance], w[take]]
    for key in ("core.result.Result.and_then", "core.option.Option.map_or_else",
                *(k for k in w if k.startswith(("environment.EvaluationLimits.Insts.",
                                               "Tuple.Insts.CoreOpsFunctionFnOnceTupleEvaluationLimits",
                                               state + ".start", "eval.evaluate_host_aware."))),
                "eval.evaluate_host_aware"):
        text = w[key]
        require(statement(text).startswith("def") and "sorry" not in text, key + " body")
        if key == state + ".start":
            text = once(unrecorded(text, statement(text)), "let ds ← feelite_decnum.DecimalScale.DEFAULT",
                        "let ds := ProgramExtract.feelite_decnum.DecimalScale.DEFAULT")
        if key == "eval.evaluate_host_aware":
            require(text.count("eval.source_eval.evaluate") == 1, "host-aware evaluator call")
            text, count = re.subn(r"(?<![.\w])eval\.failure\.EvaluationFailure\.(Runtime|SemanticStop|SubsetStop|Failure)\b",
                                  r"feelite.eval.failure.EvaluationFailure.\1", text)
            require(count == 4, "host-aware error variants")
        parts.append(text)
    parts.append("abbrev outcome.EvaluationOutcome.into_value_result := OutcomeCall.outcome.EvaluationOutcome.into_value_result")
    for key, text in p.items():
        if key.startswith(("outcome.ValueEvaluationError", "program.",
                           "Tuple.Insts.CoreOpsFunctionFnOnceTupleDiagnosticValueEvaluationError",
                           "Tuple.Insts.CoreOpsFunctionFnOnceTupleRuntimeFailureValueEvaluationError")):
            if key == "program.Program":
                text = once(text, "source : alloc.rcs.arc.Arc program.SourceRecord",
                            "source : alloc.rcs.arc.Arc ProgramExtract.program.SourceRecord")
            elif key == "program.Evaluator.evaluate":
                text = once(once(text, "(program : program.Program)", "(program1 : program.Program)"),
                            "program.Program.run program input", "program.Program.run program1 input")
            parts.append(text)
    head = header(program, "import LinearModel\nimport NumberPublication\nimport ProgramInputs")
    return inputs, head + aliases + "\n\n".join(parts) + "\n\nend ProgramExtract\n"


def stage(here, parent, out):
    (out / "ProgramInputs.lean").write_text(source_path(here, "ProgramInputs.lean").read_text())
    exact = parent / "ExactProof"
    arc = "alloc.rcs.arc.Arc"
    number_module = "NormalizeReference/NumberDomainProbe.lean"
    (out / "NormalizeReference").mkdir()
    (out / number_module).write_text(prepared_number_domain(exact / number_module))
    values = (exact / "OperandCalls.lean").read_text()
    if (values.splitlines().count(f"abbrev {arc} := feelite.{arc}") != 1
            or values.count("rows : _root_.feelite.alloc.rcs.arc.Arc (value.CollectionBacking T)") != 1):
        raise ValueError("Expected the prepared operand Arc link")
    (out / "OperandCalls.lean").write_text(values)
    (out / "NumberDomainProbe.lean").write_text((exact / "NumberDomainProbe.lean").read_text())
    budget = (exact / "OperationBudgetProbe.lean").read_text()
    budget = once(budget, "import OperandCalls", "import ProgramInputs")
    limits = "environment.EvaluationLimits"
    body = decl(budget, limits)
    require(compact(body) == compact(decl((out / "ProgramInputs.lean").read_text(), limits)),
            "prepared evaluation limits alias")
    end = budget.index(body)
    block = budget[budget.rindex("/--", 0, end):end] + body
    budget = once(budget, block, f"abbrev {limits} := ProgramExtract.{limits}")
    for key in BUDGET:
        found, = re.finditer(r"(?m)^axiom " + re.escape(key) + r"(?=\s)[\s\S]*?(?=\n\n)", budget)
        start = budget.rindex("/--", 0, found.start())
        budget = budget[:start] + f"abbrev {key} := ProgramExtract.{key}" + budget[found.end():]
    (out / "OperationBudgetProbe.lean").write_text(budget)
    for directory, key in ((exact, "DirectCalls"), (exact, "NumberPublication"),
                           (parent / "LinearProof", "LinearModel"),
                           (here, "ProgramEvaluation")):
        file = key + ".lean"
        (out / file).write_text(source_path(directory, file).read_text())
    outcome = (parent / "LinearProof/OutcomeCalls.lean").read_text()
    require("PrepareInputExtract." not in outcome, "outcome's prepared-input references")
    (out / "OutcomeCalls.lean").write_text(once(outcome, "import PrepareInputProbe\n", ""))
    direct = (exact / "DirectCalls.lean").read_text()
    (out / "PrepareInputProbe.lean").write_text(bindings(here, direct))
    for key in ("LiteralCalls", "AtomCalls", "InputLookup", "FindProbe", "PlainCalls", "WidthCalls", "IdentifierCall",
                "LexerCalls", "ReferenceCalls", "ParserCalls", "LinearCompileCalls"):
        file = key + ".lean"
        (out / file).write_text(source_path(here, file).read_text())


if __name__ == "__main__":
    here = regenerated_models(__file__)
    if sys.argv[1] == "--stage":
        stage(here, *map(Path, sys.argv[2:]))
    else:
        program, wrapper, linear, scale, budget, out = map(Path, sys.argv[1:])
        inputs, evaluation = link(program.read_text(), wrapper.read_text(), linear.read_text(),
                                  scale.read_text(), budget.read_text(), here)
        (out / "ProgramInputs.lean").write_text(inputs)
        (out / "ProgramEvaluation.lean").write_text(evaluation)
