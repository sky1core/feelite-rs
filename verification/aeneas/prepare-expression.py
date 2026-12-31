# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import (arrow_type, copied, declarations, opaque_product, recorded, rewritten,
                                 statement, unrecorded_changes)
from linear_evaluation import GUARD, observed_evaluation, observed_steps, replace
from prepare_bindings import typed_none, qualify_collection_arc


def part(text, first, end):
    start = text.index(first)
    return text[start:text.index(end, start + len(first))]


def exact_stack_copy(here, model, namespace):
    proof = part((here / "ExactStack.lean").read_text(),
                 "theorem copy :", "open LinearExactExtract.eval.linear")
    return (f"import {model}\nimport RestatementView\n\n"
            "namespace Feelite.ExactStack\n\n"
            "open Aeneas Aeneas.Std RestatementView\n"
            "open feelite.number (Number Repr)\n\n"
            + proof.replace("LinearExactExtract.", namespace + ".")
            + "end Feelite.ExactStack\n")


def get(text, name):
    matches = list(re.finditer(r"(?m)^(?:def|abbrev|inductive|axiom|structure)\s+" +
                        re.escape(name) + r"(?=\s|$)", text))
    if len(matches) != 1:
        raise ValueError(f"Expected one declaration of {name}, got {len(matches)}")
    head, = matches
    return text[head.start():].split("\n\n", 1)[0].rstrip()


def compact(code):
    return " ".join(code.split())


def observed_slot_writeback(evaluation, host_source, state):
    host = get(host_source, "eval.evaluate_host_aware")
    start = "  let result ←\n"
    projected = evaluation[evaluation.index(start):]
    writeback = host[host.index(start):]
    unqualified, count = re.subn(r",\s+registers1, state\.wide_slots\)", ")", writeback)
    if count != 6 or compact(unqualified) != compact(projected):
        raise ValueError("Host outcome projection differs from the extracted writeback")
    header = evaluation[:evaluation.index(start)]
    header = replace(header, state + ".observed ", state + ".with_slots.observed ")
    header = replace(header,
                     "Result (core.result.Result outcome.EvaluationOutcome outcome.RuntimeFailure) := do",
                     "Result ((core.result.Result outcome.EvaluationOutcome outcome.RuntimeFailure) ×\n"
                     "    feelite.number.WideSlots) := do")
    return header + replace(writeback, "registers1, state.wide_slots", "state.wide_slots", 6)


def observe_linear(model, budget, execution):
    poll_type = "PowerBudgetExtract.Poll"
    cancel = "evaluation_context.EvaluationContext.is_cancelled"
    evaluate = "eval.source_eval.evaluate"
    state = "eval.evaluate_host_aware_from_state"

    if compact(get(budget, cancel)) != f"axiom {cancel} : evaluation_context.EvaluationContext → Result Bool":
        raise ValueError("Unexpected context check")
    sections = ["""import LinearExact
import OutcomeCalls
import NumberPublication

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.unusedVariables false

noncomputable section
namespace PowerBudgetExtract

abbrev Poll := evaluation_context.EvaluationContext → Result Bool

abbrev Polls := Poll

def Polls.fixed : Polls := evaluation_context.EvaluationContext.is_cancelled""",
        "end PowerBudgetExtract\n\nnamespace LinearExactExtract",
        *observed_steps(model),
        *observed_evaluation(model, ".observed", poll_type, "poll", "PowerBudgetExtract.Polls.fixed"),
        """end LinearExactExtract

namespace OutcomeCall

abbrev eval.state.Evaluation := PowerBudgetExtract.eval.state.Evaluation
abbrev outcome.RuntimeFailure := feelite.outcome.RuntimeFailure
abbrev eval.failure.EvaluationFailure := feelite.eval.failure.EvaluationFailure
abbrev eval.linear.LinearProgram := LinearExactExtract.eval.linear.LinearProgram
abbrev eval.linear.Operation.text := LinearExactExtract.eval.linear.Operation.text
abbrev eval.publication.validate := PublicationExtract.eval.publication.validate
abbrev eval.source_eval.evaluate := LinearExactExtract.eval.source_eval.evaluate
abbrev eval.source_eval.evaluate.answer := LinearExactExtract.eval.source_eval.evaluate.answer"""]
    declarations_by_name = declarations(execution)
    for key, body in declarations_by_name.items():
        if key == "core.result.Result.and_then" or key.startswith((
                "eval.evaluate_host_aware.closure", "outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic")):
            if ".closure.closure" in key:
                body = "set_option linter.dupNamespace false in\n" + body
            sections.append(body)
    evaluation = get(execution, state)
    observed = replace(evaluation, f"def {state}\n", f"def {state}.observed (poll : {poll_type})\n")
    observed = replace(observed, f"{evaluate}.answer initial ",
                       f"LinearExactExtract.{evaluate}.answer.observed poll initial ")
    host = source_path(regenerated_models(__file__), "ProgramEvaluation.lean").read_text()
    sections.extend([evaluation, observed, observed_slot_writeback(observed, host, state),
                     "end OutcomeCall"])
    return "\n\n".join(sections) + "\n"


def observe_instructions(observations):
    """`observe_linear` with one poll of the context for each instruction."""
    source = replace(observations, "abbrev Polls := Poll", "abbrev Polls := U32 → Poll")
    source = replace(source, "def Polls.fixed : Polls := evaluation_context",
                     "def Polls.fixed : Polls := fun _ => evaluation_context")
    start = source.index("def eval.source_eval.step.observed")
    execution = source[start:].replace("(poll : PowerBudgetExtract.Poll)", "(poll : PowerBudgetExtract.Polls)")
    return source[:start] + replace(execution, f"{GUARD}.observed poll budget ",
                                    f"{GUARD}.observed (poll machine.pc) budget ", 23)


def observed_calls(source, poll):
    """The proof `source` about the observed evaluation with `poll` instead of the evaluation."""
    source = re.sub(r"\b(step|(?:run_next|evaluate)\.answer) (?=(?:state|s|t)\b)", rf"\1.observed {poll} ", source)
    source = re.sub(r"\b((?:run_next|evaluate)\.answer)(?=_(?:next|start)\b)", r"\1.observed", source)
    source = source.replace("[step,", "[step.observed,")
    left = [line for line in source.splitlines() if not line.startswith("open ")
            and re.search(r"\b(step|(run_next|evaluate)\.answer)(?!\w|\.observed)", line)]
    if left:
        raise ValueError(f"evaluation calls without a poll: {left}")
    return source


def linear_delivery_source(here):
    source = (here / "OutcomeDelivery.lean").read_text().split("\n#print axioms", 1)[0]
    source = replace(source, "import OutcomeExecution", "import StackObservations")
    source = replace(source, "open OutcomeCall.eval.source_eval (evaluate)",
                     "open LinearExactExtract.eval.source_eval (evaluate)")
    source = replace(source, "open OutcomeCall.eval.linear (LinearProgram Operation)",
                     "open LinearExactExtract.eval.linear (LinearProgram Operation)")
    source = replace(source, "evaluate.answer state program", "evaluate.answer.observed poll state program", 6)
    source = replace(source, "evaluate_host_aware_from_state state program", "evaluate_host_aware_from_state.observed poll state program", 6)
    source = replace(source, "∀ {state next : Evaluation}", "∀ {poll : PowerBudgetExtract.Poll} {state next : Evaluation}", 5)
    source = replace(source, "variable {state next : Evaluation}",
                     "variable {poll : PowerBudgetExtract.Poll} {state next : Evaluation}")
    source = replace(source, "intro state next program", "intro poll state next program", 5)
    source = replace(source, "[evaluate_host_aware_from_state,", "[evaluate_host_aware_from_state.observed,", 2)
    source = replace(source, "Feelite.OutcomeDelivery", "Feelite.StackDelivery", 2)
    source = replace(source, "(semantic _ _)", "(OutcomeDelivery.semantic _ _)", 2)
    source = replace(source, "withError w d", "OutcomeDelivery.withError w d", 2)
    return source


def linear_delivery(here, dest):
    (dest / "StackDelivery.lean").write_text(linear_delivery_source(here))


def prepare_linear_exact(here, compiled, dest):
    dest.mkdir()
    model = source_path(here, "LinearExact.lean").read_text()
    budget = (compiled / "ExactProof/OperationBudgetProbe.lean").read_text()
    execution = source_path(here, "OutcomeExecution.lean").read_text()
    (dest / "LinearExact.lean").write_text(model)
    (dest / "StackObservations.lean").write_text(observe_linear(model, budget, execution))
    linear_delivery(here, dest)
    for name in ("OutcomeProjection", "ExactStack", "ExactEntry", "ExactDiagnostic", "ExactDelivery",
                 "ExactExpression"):
        (dest / (name + ".lean")).write_text(source_path(here, name + ".lean").read_text())
    print("\n".join(("LinearExact", "StackObservations", "OutcomeProjection", "StackDelivery",
                     "ExactStack", "ExactEntry", "ExactDiagnostic", "ExactDelivery", "ExactExpression")))


def program_renderer(here, *, operand, inputs, binary):
    render = original = source_path(here, "RenderCalls.lean").read_text()
    arc = "alloc.rcs.arc.Arc"
    binding = source_path(here, "PrepareInputProbe.lean").read_text()
    if (operand.splitlines().count(f"abbrev {arc} := feelite.{arc}") != 1
            or compact(get(render, arc)) != compact(get(binding, arc))):
        raise ValueError("Different renderer value type: " + arc)
    shared = ("value.Kinds", "value.LayoutUse", "value.ValueLayout", "value.CollectionBacking",
              "value.Collection", "value.FunctionValue", "value.Value", "value.Entry")
    for key in shared:
        body = get(render, key)
        if key == "value.ValueLayout":
            body = replace(body, "number.render_segments.DigitDomain", "feelite.number.render_segments.DigitDomain")
        if key == "value.Collection":
            body = qualify_collection_arc(body)
        if compact(body) != compact(get(operand, key)):
            raise ValueError("Different renderer value type: " + key)
    conversion_types = ("syntax.ast.ScalarConversion", "syntax.ast.Conversion")
    for key in conversion_types:
        if compact(get(render, key)) != compact(get(inputs, key)):
            raise ValueError("Different conversion type or label: " + key)
    share = "alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str"
    if compact(replace(get(render, share + ".from"), arc + " Str", "OperandCall." + arc + " Str")) != compact(
            get(binary, share + ".from")):
        raise ValueError("Different shared string constructor")
    deref = "alloc.string.String.Insts.CoreOpsDerefDerefStr.deref"
    if compact(get(render, deref)) != compact(get(binary, deref)):
        raise ValueError("Different string dereference")

    def region(start, end, code):
        nonlocal render
        render = replace(render, part(render, start, end), code + "\n\n")

    render = replace(render, "import NumberDomainProbe", "import OutcomeCalls\nimport NumberDomainProbe")
    region("structure " + arc + " ", "/-- [alloc::rcs::arc::{impl core::ops",
           "abbrev " + arc + " := OperandCall." + arc)
    region("/-- [alloc::rcs::arc::{impl core::convert", "/-- Trait implementation:",
           f"namespace {share}\nexport BinaryExtract.{share} («from»)\nend {share}")
    region("/-- [alloc::string::{impl core::ops::deref::Deref<str>", "/-- [alloc::vec::",
           f"abbrev {deref} := BinaryExtract.{deref}")
    region("/-- [feelite::value::Kinds]", "def value.Entry.name ",
           "\n".join("abbrev " + key + " := OperandCall." + key for key in shared))
    render = re.sub(r"RenderExtract\.value\.Value\.(Null|String|Number|Boolean|List|Context|Function)\b",
                    r"OperandCall.value.Value.\1", render)
    constructor = "OperandCall.value.Entry.mk"
    render = replace(render, "RenderExtract.value.Entry.mk", constructor, 4)
    for field in ("name", "value"):
        pair = "(" + constructor + " «name» value)"
        render = replace(render, pair + "." + field, "RenderExtract.value.Entry." + field + " " + pair)
    region("/-- [feelite::syntax::ast::ScalarConversion]", "/-- [feelite::eval::conversion::scalar]",
           "abbrev syntax.ast.ScalarConversion := OutcomeCall.syntax.ast.ScalarConversion")
    start = render.index("/-- [feelite::syntax::ast::Conversion]")
    end = render.index("/-- [feelite::eval::finish_conversion]", start)
    render = replace(render, "@[discriminant isize]\n" + get(render[start:end], "syntax.ast.Conversion"),
                     "abbrev syntax.ast.Conversion := OutcomeCall.syntax.ast.Conversion")
    render = re.sub(r"(\| )syntax\.ast\.ScalarConversion\.", r"\1OutcomeCall.syntax.ast.ScalarConversion.", render)
    render = replace(render, "| syntax.ast.Conversion.", "| OutcomeCall.syntax.ast.Conversion.", 4)
    render = re.sub(r"\bentry\.(name|value)\b",
                    r"(RenderExtract.value.Entry.\1 entry)", render)
    return unrecorded_changes(original, render)


def raw_probe(raw, probe):
    text = (raw / probe / (probe + ".lean")).read_text()
    return re.sub(r"(?m)^(@\[[^\n]*?\]) (def |axiom )", r"\1\n\2", text)


def content_path(raw, output):
    from link_aggregate import content_calls

    caller = raw_probe(raw, "ContentProbe")
    domain = raw_probe(raw, "NumberDomainProbe")
    inputs = raw_probe(raw, "PrepareInputProbe")
    binary = raw_probe(raw, "BinaryProbe")
    for other, keys in (
        (binary, ("value.Collection", "value.CollectionBacking", "value.Value", "value.Entry", "number.Number",
                  "alloc.rcs.arc.Arc", "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref",
                  "core.str.Str.len", "eval.data_units")),
        (inputs, ("value.LayoutUse", "value.ValueLayout", "value.Kinds", "value.Collection.layout")),
        (raw_probe(raw, "PublicationProbe"), ("core.result.Result.err", "number.render_segments.DigitDomain")),
        (domain, ("core.iter.traits.iterator.Iterator.fold.default", "number.render_segments.DigitDomain")),
    ):
        for key in keys:
            if compact(get(other, key)) != compact(get(caller, key)):
                raise ValueError("Different content declaration: " + key)

    layout = "value.Value.layout"
    method = "number.Number.public_domain"
    if get(caller, layout) != get(inputs, layout):
        raise ValueError("Different value layout")
    if compact(get(caller, method)) != f"axiom {method} : {arrow_type(method, get(domain, method))}":
        raise ValueError("Different public range call in layout")
    units = "eval.content_units"
    signature = compact(get(caller, units).split(":=", 1)[0])
    signature = replace(signature, "def ", "axiom ")
    signature = replace(signature, "(values : T1) :", ": T1 →")
    if signature != compact(get(binary, units)):
        raise ValueError("Different content call")
    output.write_text(content_calls(caller, replace))


def check_term_reader(caller, body, argument):
    signature = compact(body.split(":=", 1)[0])
    signature = replace(signature, "def ", "axiom ")
    signature = replace(signature, f"(count : Std.Usize) ({argument} : T1) :", ": Std.Usize → T1 →")
    if signature != compact(caller):
        raise ValueError("Different aggregate input: " + compact(caller)[:80])


def bind_variance(caller, preparation, linked):
    here = regenerated_models(__file__)
    plan = "eval.builtin_aggregate.variance.Plan"
    numerator = "eval.builtin_aggregate.variance.VarianceNumerator"
    for name in (plan, numerator):
        if compact(get(caller, name)) != "axiom " + name + " : Type":
            raise ValueError("Unexpected variance parameter: " + name)
        linked = replace(linked, recorded(linked, get(linked, name)), "abbrev " + name + " := RootCall." + name)
    prepare = plan + ".prepare"
    implementation = get(source_path(here, "VariancePrepareCalls.lean").read_text(), prepare)
    check_term_reader(get(caller, prepare), implementation, "input")
    stub = get(linked, prepare)
    signature = replace(stub, "axiom ", "def ")
    signature = replace(signature, "coreitertraitscollectIntoIteratorT1SharedANumberClause0_IntoIterInst", "reader")
    linked = replace(linked, recorded(linked, stub), signature + " :=\n  Feelite.SumLink.plan reader")
    for call, definition in ((plan + ".calculate", plan + ".calculate"),
                             (numerator + ".coefficient_words", numerator + ".coefficient_words"),
                             (numerator + ".exponent", numerator + ".impl.exponent")):
        if compact(get(caller, call)) != "axiom " + call + " : " + arrow_type(definition, get(preparation, definition)):
            raise ValueError("Different variance call: " + call)
        linked = replace(linked, recorded(linked, get(linked, call)), "abbrev " + call + " := RootCall." + definition)
    failure = "fixed_sqrt.FixedSqrtError"
    error = "feelite_decnum." + failure
    if compact(get(caller, error)).replace("feelite_decnum.", "") != compact(
            get(source_path(here, "DivisionProbe.lean").read_text(), failure)):
        raise ValueError("Different sample square root error")
    linked = replace(linked, recorded(linked, get(linked, error)), "abbrev " + error + " := _root_." + error)
    sample = "fixed_sqrt.sample_ratio.sample_ratio"
    ratio = "feelite_decnum." + sample
    if compact(get(caller, ratio)).replace("feelite_decnum.", "") != (
            "axiom " + sample + " : " + arrow_type(sample, get(source_path(here, "SampleRatioProbe.lean").read_text(), sample))):
        raise ValueError("Different sample square root")
    linked = replace(linked, recorded(linked, get(linked, ratio)) + "\n\n", "")
    return replace(linked, ratio, "Feelite.SumLink.sample")


def bind_sum(caller, raw, linked):
    preparation = raw_probe(raw, "RootCallerProbe")
    bands = raw_probe(raw, "BandSplitProbe")
    domain = raw_probe(raw, "NumberDomainProbe")
    store = source_path(regenerated_models(__file__), "SumStorage.lean").read_text()
    quotient = source_path(regenerated_models(__file__), "MeanQuotientCalculate.lean").read_text()
    product = source_path(regenerated_models(__file__), "ExactProductCallees.lean").read_text()
    middle = "eval.builtin_aggregate.median_pair"
    calculate = "fixed_division.mean_quotient.calculate"
    scale = "feelite_decnum.DecimalScale.get"
    prepare = "eval.builtin_aggregate.prepare_terms"
    expand = "eval.builtin_aggregate.expanded_sum"
    purpose = "eval.builtin_aggregate.SumPurpose"
    publish = "wide.mean.store_sum"
    coefficient = "feelite_decnum.Uint256"
    decimal = "feelite_decnum.fixed_exact.normalized.FixedExactDecimal"
    operand = "feelite_decnum.fixed_exact.normalized.ExactDecimalRef"
    error = "feelite_decnum.fixed_exact.normalized.FixedExactError"
    inner = "core.num.niche_types.NonZeroU64Inner"
    nonzero = "core.num.nonzero.NonZero"
    for a, b, names in (
        (preparation, domain, ("number.Number", "number.render_segments.DigitDomain")),
        (caller, preparation, (coefficient, decimal, operand)),
        (caller, bands, (coefficient, decimal, error, purpose, inner, nonzero)),
        (caller, domain, (coefficient, operand)),
    ):
        for name in names:
            if compact(get(a, name)) != compact(get(b, name)):
                raise ValueError("Different aggregate parameter: " + name)
    for name in ("number.Number", "number.render_segments.DigitDomain", "feelite_decnum.wide.Wide"):
        if compact(get(caller, name)) != "axiom " + name + " : Type":
            raise ValueError("Expected opaque aggregate parameter: " + name)
    check_term_reader(get(caller, prepare), get(preparation, prepare), "values")
    if compact(get(caller, expand)) != "axiom " + expand + " : " + arrow_type(expand, get(bands, expand)):
        raise ValueError("Different expanded sum call")
    for name in ("fixed_product_loop.body", "fixed_product_loop", "fixed_product",
                 "accumulate_loop.body", "accumulate_loop", "accumulate"):
        key = "fixed_exact.product." + name
        actual = compact(get(caller, "feelite_decnum." + key)).replace("feelite_decnum.", "")
        if actual != compact(get(product, key)):
            raise ValueError("Different product kernel body: " + key)
    for name, source in ((publish, store), (calculate, quotient)):
        if compact(get(caller, "feelite_decnum." + name)).replace("feelite_decnum.", "") != (
                "axiom " + name + " : " + arrow_type(name, get(source, name))):
            raise ValueError("Different aggregate kernel call: " + name)
    for name, source in ((middle, preparation), (scale, domain)):
        if compact(get(caller, name)) != "axiom " + name + " : " + arrow_type(name, get(source, name)):
            raise ValueError("Different aggregate access: " + name)
    for name, provider in ((inner, "_root_.feelite_decnum." + inner),
                           (nonzero, "_root_.feelite_decnum." + nonzero),
                           ("feelite_decnum.wide.Wide", "_root_.feelite_decnum.wide.Wide"),
                           (scale, "feelite." + scale),
                           (middle, "RootCall." + middle),
                           (prepare, "RootCall." + prepare)):
        linked = replace(linked, recorded(linked, get(linked, name)), "abbrev " + name + " := " + provider)
    linked = replace(linked, recorded(linked, get(linked, purpose)) + "\n\n", "")
    linked = linked.replace(purpose, "BandSplitExtract." + purpose)
    for name, provider in ((expand, "expand"), ("feelite_decnum." + publish, "store"),
                           ("feelite_decnum." + calculate, "calculate")):
        stub = get(linked, name)
        signature = replace(stub, "axiom ", "def ")
        if name == expand:
            signature = replace(signature, "feelite." + decimal, "_root_." + decimal)
        linked = replace(linked, recorded(linked, stub), signature + " :=\n  Feelite.SumLink." + provider)
    return bind_variance(caller, preparation, linked)


def aggregate_path(raw, output):
    from link_aggregate import aggregate_calls

    def read(probe):
        return raw_probe(raw, probe)

    caller = read("AggregateCaller")
    slots = "eval.builtin_binding.IntegerSlots"
    shared = [k for k in declarations(caller) if k.startswith(slots + ".bind.closure")]
    shared.extend((slots, "eval.builtin_binding.validate_call", "eval.BuiltinArguments",
                   "core.option.OptionResult.transpose", "eval.numeric.integer_argument", "diagnostic.Span",
                   "diagnostic.Diagnostic.new", "diagnostic.Diagnostic.at_operation",
                   "alloc.string.String.Insts.CoreConvertFromShared0Str", "eval.failure.EvaluationFailure",
                   "eval.state.Evaluation", "syntax.names.Builtin", "syntax.names.RegularBuiltin"))
    for probe, keys in (
        ("ScalarCaller", shared),
        ("ContentProbe", ("value.Value.layout", "number.Number.public_domain", "value.LayoutUse.scalar",
                          "value.ValueLayout.scalar", "value.LayoutUse.ATOM_BYTES", "value.Kinds.EMPTY",
                          "number.LOGICAL_NUMBER_BYTES", "core.result.Result.err", "value.Collection.layout")),
        ("BinaryProbe", ("core.array.iter.IntoIter", "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next",
                         "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter",
                         "value.Collection", "value.CollectionBacking", "value.Value", "value.Value.as_number",
                         "eval.content_units", "alloc.rcs.arc.Arc", "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref",
                         "eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from",
                         "eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure",
                         "eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic",
                         "eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from", "core.str.Str.len")),
        ("PrepareInputProbe", ("value.LayoutUse", "value.ValueLayout", "value.Collection.layout", "alloc.rcs.arc.Arc.new",
                               "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone", "alloc.alloc.Global.Insts.CoreAllocAllocatorClone")),
        ("OutcomeProbe", ("syntax.names.Aggregate", "syntax.names.NumericAggregate", "syntax.names.Extremum")),
        ("NumberDomainProbe", ("feelite_decnum.DecimalScale",
                               "feelite_decnum.fixed_exact.normalized.FixedExactDecimal",
                               "feelite_decnum.fixed_exact.normalized.FixedExactError")),
    ):
        other = read(probe)
        for key in keys:
            if compact(get(other, key)) != compact(get(caller, key)):
                raise ValueError("Different aggregate declaration: " + key)

    iterator = "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator"
    instance = compact(statement(declarations(caller)[iterator]))
    if instance != replace(compact(get(read("BinaryProbe"), iterator)), "def ", "impl_def "):
        raise ValueError("Different median array iterator")
    domain = read("NumberDomainProbe")
    vector_iter = "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter"
    for key, name in ((vector_iter, "RootCallers"), ("core.num.Usize.saturating_mul", "RoundedPowerDriverCallees")):
        provider = source_path(regenerated_models(__file__), name + ".lean").read_text()
        if compact(get(caller, key)) != compact(get(provider, key)):
            raise ValueError("Different aggregate list dependency: " + key)
    for key, stub, source in (
        ("number.Number.compare", caller, domain),
        ("number.Number.exact_operand_ref", caller, domain),
        ("feelite_decnum.fixed_compare.exact_decimal_order", caller, domain),
        ("eval.account_data", caller, read("OperationBudgetProbe")),
        ("diagnostic.Diagnostic.with_cause", caller, domain),
        ("eval.failure.semantic_stop", caller, domain),
        ("eval.numeric.store", caller, (source_path(regenerated_models(__file__), "RootCallers.lean")).read_text()),
        ("eval.numeric.store_exact", caller, domain),
        ("eval.numeric.range_overflow", caller, domain),
    ):
        if compact(get(stub, key)) != "axiom " + key + " : " + arrow_type(key, get(source, key)):
            raise ValueError("Different aggregate call: " + key)
    binary = (raw / "BinaryProbe" / "BinaryCalls.lean").read_text()
    for k in ("comparison.compare_strings", "Str.Insts.CoreCmpOrd.cmp"):
        if compact(get(binary, k)) != compact(get(caller, k)):
            raise ValueError("Different extremum string comparison: " + k)
    ordering = "core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq"
    if compact(get(caller, ordering)) != compact(get(source_path(regenerated_models(__file__), "DivisionProbe.lean").read_text(), ordering)):
        raise ValueError("Different extremum ordering equality")
    definitions = declarations(caller)
    def matching_signature(key, source):
        definition = get(source, key)
        actual = compact(statement(definitions[key]))
        if not actual.startswith("axiom " + key + " "):
            raise ValueError("Missing aggregate callee declaration: " + key)
        if actual != "axiom " + key + " : " + arrow_type(key, definition):
            raise ValueError("Different aggregate callee signature: " + key)

    for key in (
        "I128.Insts.CoreConvertFromU64.from", "feelite_decnum.decimal_factors.remove_factors", "feelite_decnum.decimal_limb.Uint256.mul_word",
        "feelite_decnum.decimal_limb.scaled_bit_bound", "feelite_decnum.decimal_limb.power10_u128",
        "feelite_decnum.decimal_limb.small_power10", "feelite_decnum.payload.read_u64",
        "feelite_decnum.payload.read_u128", "feelite_decnum.fixed_division.wide.divide_fixed",
        "feelite_decnum.fixed_exact.normalized.Width.for_bits",
        "feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_narrow",
        "feelite_decnum.fixed_exact.normalized.ExactDecimalRef.is_zero",
        "feelite_decnum.fixed_exact.normalized.ExactDecimalRef.bit_len",
        "U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read",
        "U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read",
        "feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read",
    ):
        matching_signature(key, domain)

    for key in (
        "feelite_decnum.fixed_exact.normalized.Width", "feelite_decnum.fixed_exact.normalized.ExactDecimalRef.parts",
        "feelite_decnum.fixed_division.CompactDivisionError", "feelite_decnum.fixed_division.CompactDivisionKind",
        "feelite_decnum.fixed_exact.normalized.Normalization",
        "U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization",
        "U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization",
        "feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization",
        "core.num.I128.unsigned_abs", "I128.Insts.CoreConvertFromU32.from",
    ):
        if compact(statement(definitions[key])) != compact(get(domain, key)):
            raise ValueError("Different aggregate dependency: " + key)

    normalize = "feelite_decnum.fixed_exact.normalized.normalize"
    generic = "{C : Type _} (NormalizationInst : feelite_decnum.fixed_exact.normalized.Normalization C)"
    normalized = replace(compact(get(domain, normalize)), f"def {normalize} {generic} ", f"def {normalize} ")
    if compact(statement(definitions[normalize])) != f"axiom {normalize} {generic} : " + arrow_type(
            normalize, normalized):
        raise ValueError("Different aggregate normalization call")
    maximum = "feelite_decnum.decimal_limb.MAX_POWER10_SHIFT"
    head = compact(get(domain, maximum)).split(" := ", 1)[0]
    if compact(statement(definitions[maximum])) != replace(head, f"def {maximum} : ", f"axiom {maximum} : Result "):
        raise ValueError("Different aggregate bound constant")
    clone = "number.Number.Insts.CoreCloneClone.clone"
    linear = (raw / "LinearProbe" / "LinearModel.lean").read_text()
    matching_signature(clone, get(linear, clone).replace("feelite.number.Number", "number.Number"))
    for key in ("core.num.nonzero.NonZero.get", "U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner"):
        reference = get(source_path(regenerated_models(__file__), "MeanQuotientCalculate.lean").read_text(), key)
        actual = compact(statement(definitions[key]))
        if key.startswith("U64."):
            old = "markerCopyInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy"
            actual = replace(actual, old, old.replace("markerCopyInst", "markerCopyInst1", 1))
        if actual != compact(reference):
            raise ValueError("Different aggregate nonzero dependency: " + key)
    linked = bind_sum(caller, raw, aggregate_calls(caller))
    linked = replace(linked, vector_iter, "RootCall." + vector_iter)
    for name, block in declarations(linked).items():
        if opaque_product(block):
            raise ValueError(f"Extracted aggregate declaration has no body: {name}")
    output.write_text(linked)


def link_list_layout(power, out, binary):
    publication = (power / "NumberPublication.lean").read_text()
    operand = (power / "OperandCalls.lean").read_text()
    for key in ("value.LayoutUse", "value.ValueLayout", "value.Kinds"):
        if compact(get(publication, key)) != compact(get(operand, key)):
            raise ValueError("Different publication backing: " + key)
    key = "value.Collection.layout"
    layout = recorded(binary, get(binary, key))
    stub = get(publication, key)
    if compact(stub) != ("axiom value.Collection.layout {T : Type _} : "
                         "OperandCall.value.Collection T → Result value.ValueLayout") or not compact(statement(layout)).startswith(
            "def value.Collection.layout {T : Type _} (self : OperandCall.value.Collection T) : "
            "Result OperandCall.value.ValueLayout := do "):
        raise ValueError("Different collection layout signatures")
    deref = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
    pointer = get(binary, deref)
    if not pointer.startswith("axiom ") or deref not in layout:
        raise ValueError("Missing collection dereference")
    block = recorded(binary, pointer)
    if block.count("@[rust_fun") != 1:
        raise ValueError("Unexpected Arc dereference declaration")
    publication = replace(publication, "namespace PublicationExtract",
                          "namespace BinaryExtract\n\n" + block + "\n\n" + layout +
                          "\n\nend BinaryExtract\n\nnamespace PublicationExtract")
    publication = replace(publication, recorded(publication, stub) + "\n\n", "")
    for arg in ("list", "context"):
        publication = replace(publication, key + " " + arg, "BinaryExtract." + key + " " + arg)
    (out / "NumberPublication.lean").write_text(publication)
    return replace(replace(binary, block + "\n\n", ""), layout + "\n\n", "")


def aggregate_binary(here, binary_source, power, out):
    binary = binary_source.read_text()
    binary = replace(binary, "import OperationBudgetProbe", "import OperationBudgetProbe\nimport NumberPublication")
    fragment = source_path(here, "ContentCalls.lean").read_text()
    binary = replace(binary, recorded(binary, get(binary, "eval.content_units")), fragment.rstrip())
    binary = link_list_layout(power, out, binary)
    (out / "BinaryCalls.lean").write_text(binary)


def count_path(raw, output):
    def read(probe):
        return declarations(raw_probe(raw, probe))

    caller = read("CountCaller")
    binding = read("CountBinding")
    listing = read("CountList")
    numeric = read("ScalarBinding")
    scalar = read("ScalarCaller")
    slots = "eval.builtin_binding.IntegerSlots"
    validate = "eval.builtin_binding.validate_call"
    entry = "eval.eval_builtin_values"
    check = "eval.builtin_binding.check_collection_arguments"
    evaluate = "eval.builtin_list.evaluate"
    count = "eval.builtin_list.count"
    matcher = "eval.builtin_binding.match_candidates"
    collection = "value.Collection.as_slice"
    view = "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0CollectionShared0Slice"
    deref = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
    binary = source_path(regenerated_models(__file__), "BinaryCalls.lean").read_text()
    pointer = get(binary, deref).replace("OperandCall.alloc.rcs.arc.Arc", "alloc.rcs.arc.Arc")
    if compact(statement(listing[deref])) != compact(pointer):
        raise ValueError("Count collection dereference differs")
    operand = {k: get(raw_probe(raw, "OperandProbe"), k) for k in ("value.Collection", "value.CollectionBacking")}
    common = ("value.Value", "diagnostic.Span", "eval.failure.EvaluationFailure",
              "alloc.rcs.arc.Arc", "syntax.names.ListBuiltin")
    for part, reference, keys in (
        (caller, scalar, common + ("eval.state.Evaluation", "syntax.names.Builtin",
                                   "syntax.names.RegularBuiltin", "syntax.names.CollectionBuiltin",
                                   "eval.BuiltinArguments", "value.Kinds", slots)),
        (binding, caller, common + ("syntax.names.CollectionBuiltin", "syntax.names.BulkListBuiltin",
                                    "eval.BuiltinArguments", "value.Kinds")),
        (listing, caller, common),
        (listing, operand, ("value.Collection", "value.CollectionBacking")),
        (listing, binding, ("eval.builtin_collection.failure",)),
    ):
        for key in keys:
            if statement(part[key]) != statement(reference[key]):
                raise ValueError("Count declaration differs: " + key)
    for stub, body, key in ((caller, binding, check), (caller, listing, evaluate),
                            (listing, read("IntegerValueProbe"), count),
                            (caller, scalar, slots + ".bind")):
        fn = statement(body[key]).replace("(«name» :", "(text :")
        if compact(statement(stub[key])) != "axiom " + key + " : " + arrow_type(key, fn):
            raise ValueError("Count call signature differs: " + key)

    shared = ("Shared0T.Insts.CoreMarkerCopy", "core.iter.traits.iterator.Iterator.copied.default",
              "core.iter.adapters.copied.Copied",
              "syntax.forms.Element", "syntax.forms.Formal", "eval.builtin_binding.ArgumentMatch",
              "eval.builtin_binding.check_match")
    for key in numeric:
        if any(key == root or key.startswith(root + ".") for root in shared):
            if statement(binding[key]) != statement(numeric[key]):
                raise ValueError("Common argument check differs: " + key)
    prefixes = {
        "OperandCall": ("value.Value", "value.Collection", count),
        "OutcomeCall": ("syntax.names", "alloc.rcs.arc.Arc"),
        "PowerBudgetExtract": ("eval.state.Evaluation",),
        "feelite": ("diagnostic.Span", "eval.failure.EvaluationFailure"),
        "ScalarExtract": shared,
    }

    def qualify(part, key):
        block = part[key]
        code = statement(block)
        if code.startswith("impl_def "):
            code = "def " + code.removeprefix("impl_def ")
        if "@[reducible" in block:
            code = "@[reducible]\n" + code
        head, tail = code.split(key, 1)
        if key == collection:
            tail = replace(tail, deref, "BinaryExtract." + deref)
        if key == evaluate:
            tail = replace(tail, "(integer :", "(_integer :")
        if key.startswith(check + ".closure.") and key.endswith((".call_mut", ".call_once")):
            tail = replace(tail, "(c :", "(_c :")
        for namespace, names in prefixes.items():
            pattern = r"(?<![.\w])(?:" + "|".join(map(re.escape, names)) + r")\b"
            def prefix(m):
                return m[0] if m[0] == collection else namespace + "." + m[0]
            tail = re.sub(pattern + r"(?:\.\w+)*", prefix, tail)
        linked = head + key + tail
        if code.split('"')[1::2] != linked.split('"')[1::2]:
            raise ValueError("Changed literal in count path")
        if key == matcher:
            return rewritten(block, statement(block), typed_none(linked, "ScalarExtract.eval.builtin_binding.ArgumentMatch"))
        return copied(block, key, linked)

    required = (
        "core.iter.adapters.flatten.FlatMap", "core.iter.traits.iterator.Iterator.flat_map.default",
        "core.option.Option.is_none_or", "eval.builtin_binding.Element.kind",
        "eval.builtin_binding.conforms", "syntax.forms.Form", "eval.builtin_binding.CollectionContract",
        "syntax.forms.collection_forms", "eval.builtin_binding.collection_contract", check)
    calls = (collection, view, "eval.builtin_collection.failure", "eval.builtin_collection.require_list_collection",
             "eval.builtin_collection.require_list", evaluate + ".closure")
    for part, keys in ((binding, (*required, matcher)), (listing, (*calls, evaluate)), (caller, (validate, entry))):
        if not set(keys) <= part.keys():
            raise ValueError("Incomplete count path")
    result = [qualify(binding, k) for k in binding if k == matcher or
              any(k == root or k.startswith(root + ".") for root in required)]
    result += [qualify(listing, k) for k in listing if k == evaluate or
               any(k == root or k.startswith(root + ".") for root in calls)]
    result += [qualify(caller, k) for k in (validate, entry)]
    output.write_text("\n\n".join(result) + "\n")


if __name__ == "__main__":
    if sys.argv[1] == "--linear-exact":
        prepare_linear_exact(Path(__file__).resolve().parent, *map(Path, sys.argv[2:]))
    elif sys.argv[1] == "--link-content":
        content_path(*map(Path, sys.argv[2:]))
    elif sys.argv[1] == "--link-count":
        count_path(*map(Path, sys.argv[2:]))
    elif sys.argv[1] == "--link-aggregate":
        aggregate_path(*map(Path, sys.argv[2:]))
    else:
        raise SystemExit("Unknown expression model stage")
