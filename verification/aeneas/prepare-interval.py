# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from contextlib import redirect_stdout
from importlib import import_module
from io import StringIO
from pathlib import Path
from textwrap import dedent, indent
import sys

from aeneas_declarations import unrecorded
from prepare_bindings import decl, once, prepared_number_domain


def layout_proofs(here, out):
    def write(name, text):
        (out / f"{name}.lean").write_text(text)
        print(out, name, sep="\t")

    mask = (here / "ValueMask.lean").read_text()
    mask = once(mask, "import AggregateCallDispatch\nimport DivisionProof",
                "import LinearInterval\nimport NumberInputs")
    write("ValueMask", once(mask, "DivisionProof.checked", "NumberInputs.checked"))

    binary = (here / "BinaryText.lean").read_text()
    facts = binary[binary.index("theorem total"):binary.index("def unitCount")]
    write("BinaryText", "import LinearInterval\n\nnamespace Feelite.BinaryText\n\n"
          "open Aeneas Aeneas.Std BinaryExtract\n\n" + facts + "end Feelite.BinaryText\n")

    proof = (here / "ModeLayout.lean").read_text()
    for name, count in (("value.Value.layout", 3), ("value.LayoutUse.scalar", 1),
                        ("value.ValueLayout.scalar", 1), ("number.LOGICAL_NUMBER_BYTES", 1),
                        ("value.Kinds.EMPTY", 1)):
        source = "BinaryExtract." + name
        if proof.count(source) != count:
            raise ValueError("Different layout proof dependency: " + name)
        proof = proof.replace(source, "StackExtract." + name)
    for original, replacement in (
        ("feelite.number.Number.public_domain", "StackExtract.number.Number.public_domain"),
        ("StackExtract.core.option.Option.map_or", "feelite.core.option.Option.map_or"),
        ("SumArguments.number_mask, Std.bind_ok, Std.uncurry_apply_pair, proj, direct, mask,",
         "SumArguments.number_mask, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair, proj, direct,"),
        ("  cases error x <;> rfl",
         "  cases error x <;> change Std.bind (.ok (4#u8)) _ = _ <;>\n"
         "    erw [Std.bind_ok, mask, Std.bind_ok, Std.bind_ok, mask, Std.bind_ok] <;> rfl"),
    ):
        proof = once(proof, original, replacement)
    proof = once(proof, "open StackExtract.eval.state.Evaluation (spend_memory list_from)",
                 "open LinearIntervalExtract.eval.state.Evaluation (spend_memory list_from)")
    for original, replacement in (
        ("StackExtract.eval.state.memory_diagnostic", "BinaryExtract.eval.state.memory_diagnostic"),
        ("StackExtract.eval.state.Evaluation.spend_memory.", "BinaryExtract.eval.state.Evaluation.spend_memory."),
        ("StackExtract.core.option.Option.ok_or_else", "PowerBudgetExtract.core.option.Option.ok_or_else"),
        ("StackExtract.core.mem.size_of", "LinearIntervalExtract.core.mem.size_of"),
    ):
        proof = proof.replace(original, replacement)
    proof = once(proof, "      StackExtract.value.ValueLayout.push v item .Number none) = .ok (add xs v x)",
                 "      StackExtract.value.ValueLayout.push_checked v item .Number none) = .ok (.Ok (), add xs v x)")
    proof = once(proof,
                 "  · simp only [number lib x reads, bind_tc_ok, Std.bind_ok, StackExtract.value.ValueLayout.push, lib.key,\n"
                 "      measured xs v h, Std.uncurry_apply_pair, pushed lib xs v h]",
                 "  · have depth : StackExtract.value.ValueLayout.check_depth "
                 "{ v with usage := next v, height := 2#usize } = .ok (.Ok ()) := rfl\n"
                 "    simp only [number lib x reads, bind_tc_ok, Std.bind_ok, StackExtract.value.ValueLayout.push_checked,\n"
                 "      lib.key, StackExtract.value.ValueLayout.with_child_size, measured xs v h, Std.uncurry_apply_pair,\n"
                 "      depth, core.result.Result.Insts.CoreOpsTry.branch, pushed lib xs v h]")
    proof = proof.replace("[spend_memory,", "[BinaryExtract.eval.state.Evaluation.spend_memory,")
    write("ModeLayout", proof)


def observations(here, out):
    model = source_path(here, "LinearInterval.lean").read_text()
    step = "eval.source_eval.step_outlined"
    tail = "eval.source_eval.begin_iteration.with_source"
    outlined = decl(model, step)
    header = "    let (source, machine1) ←\n      eval.source_eval.Machine.read machine program operand\n"
    _, sep, body = outlined.partition(header)
    if not sep:
        raise ValueError("Missing source operand read in step_outlined")
    body, sep, _ = body.partition("\n  | eval.linear.Outlined.IterationNext")
    if not sep or body.count("eval.source_eval.open_iteration site1 operation source") != 2:
        raise ValueError("Different iteration opening call in step_outlined")
    operation = "    let operation ← eval.linear.Operation.text site.operation program\n"
    observed = once(outlined, f"def {step}\n", f"def {step}.with_labels (operation : Str)\n")
    observed = once(observed, operation, "")
    bridge = f"""theorem {step}.operation_eq (state : PowerBudgetExtract.eval.state.Evaluation)
    (program : eval.linear.LinearProgram)
    (m : eval.source_eval.Machine) (site : eval.linear.Site) (dest : U32)
    (operand : eval.linear.Operand) (id : U32) :
    {step} state program m site (.BeginIteration dest operand id) = (do
      let operation ← site.operation.text program
      {step}.with_labels operation state program m site (.BeginIteration dest operand id)) := rfl"""
    body = indent(dedent(body), "  ")
    begin = f"""def {tail} (operation : Str) (state : PowerBudgetExtract.eval.state.Evaluation)
    (program : eval.linear.LinearProgram) (machine1 : eval.source_eval.Machine) (site : eval.linear.Site)
    (site1 : eval.linear.IterationSite) (dest : U32) (source : OperandCall.value.Value) :
    Result (core.result.Result Unit feelite.eval.failure.EvaluationFailure ×
      PowerBudgetExtract.eval.state.Evaluation × eval.source_eval.Machine) := do
{body}"""
    (out / "IntervalObservations.lean").write_text(
        "import LinearInterval\n\nopen Aeneas Aeneas.Std Result Error\n"
        "noncomputable section\n\nnamespace LinearIntervalExtract\n\n"
        "abbrev eval.source_eval.open_iteration.with_labels := @eval.source_eval.open_iteration\n"
        + observed + "\n\n" + bridge + "\n\n" + begin + "\n\nend LinearIntervalExtract\n")


def boundary_instructions(here, out):
    instructions = (here / "IntervalInstructions.lean").read_text()
    blocks = []
    for name in ("begin_firstRow", "begin_open_refused", "begin_null"):
        start = instructions.index(f"theorem {name} ")
        block = instructions[start:instructions.index("\n\n", start)]
        block = once(block, f"theorem {name} ", f"theorem {name}_labels ")
        block = once(block, " (label : site.operation.text p = .ok operation)", "")
        block = once(block, "step_outlined s p m site", "step_outlined.with_labels operation s p m site")
        block = once(block, "open_iteration point operation", "open_iteration.with_labels point operation")
        block = once(block, " := by\n",
                     " := by\n  change open_iteration point operation first ending = _ at openedAt\n")
        block = block.replace("[step_outlined, label,", "[step_outlined.with_labels,")
        blocks.append(block)
    (out / "IntervalBoundaryInstructions.lean").write_text(
        "import IntervalInstructions\nimport IntervalObservations\n\n"
        "open Aeneas Aeneas.Std\n\nnamespace Feelite.IntervalInstructions\n\n"
        "open OperandCall.value (Value)\nopen feelite.diagnostic (Span)\n"
        "open PowerBudgetExtract.eval.state (Evaluation)\n"
        "open LinearIntervalExtract.eval.linear (LinearProgram Operand Site IterationSite)\n"
        "open LinearIntervalExtract.eval.source_eval (Machine Iteration open_iteration step_outlined)\n"
        "noncomputable section\n\n" + "\n\n".join(blocks) + "\n\nend\nend Feelite.IntervalInstructions\n")


def public_proofs(here, checked, out):
    modules = import_module("prepare-program").modules
    linear = checked / "LinearProgramProof"

    def read(root, name):
        return source_path(root, f"{name}.lean").read_text()

    def write(name, text):
        (out / f"{name}.lean").write_text(text)

    observations(here, out)
    boundary_instructions(here, out)

    reference = Path("NormalizeReference/NumberDomainProbe.lean")
    (out / reference.parent).mkdir()
    (out / reference).write_text(prepared_number_domain(checked / reference))

    publication = once(read(linear, "NumberPublication"), "import OperandCalls",
                       "import OperandCalls\nimport DirectCalls")
    start = publication.index("axiom value.Collection.layout")
    end = publication.index("\n\n", start)
    layout = decl(read(here, "CollectionIndexCalls"), "value.Collection.layout")
    write("NumberPublication", publication[:start] + layout + publication[end:])

    observation_source = read(checked / "ExpressionProof", "StackObservations")
    _, separator, body = observation_source.partition("\nnamespace OutcomeCall\n")
    if not separator or body.count("\ndef eval.evaluate_host_aware_from_state.observed") != 1:
        raise ValueError("Missing the extracted evaluation publication wrapper")
    body = body.split("\ndef eval.evaluate_host_aware_from_state.observed", 1)[0].replace("LinearExactExtract", "LinearIntervalExtract")
    write("IntervalExecution", "import LinearInterval\n\nopen Aeneas Aeneas.Std Result\n"
          "noncomputable section\n\nnamespace OutcomeCall\n" + body + "\nend OutcomeCall\n")
    program = once(read(linear, "ProgramEvaluation"), "import LinearModel", "import IntervalExecution")
    write("ProgramEvaluation", program.replace("LinearExtract.", "LinearIntervalExtract."))

    start = read(here, "ProgramStart")
    start = start[:start.index("theorem fixed_host")] + start[start.index("def Viewed"):]
    start = once(start, "open PowerBudgetExtract (Polls)\n", "")
    start = once(start, "∀ (polls : Polls) (e : LinearProgram)", "∀ (e : LinearProgram)")
    start = once(start, "intro take polls e", "intro take e")
    write("ProgramStart", start.replace("LinearExactExtract", "LinearIntervalExtract").replace(".observed polls", "").replace(".observed", ""))
    source = read(here, "ProgramSource")
    source = once(source, "theorem host_result (take : ProgramTake) (polls : PowerBudgetExtract.Polls)",
                  "theorem host_result (take : ProgramTake)")
    source = once(source, "ProgramTake → ∀ (polls : PowerBudgetExtract.Polls)", "ProgramTake → ∀")
    source = once(source, "intro take polls p", "intro take p")
    write("ProgramSource", source.replace("LinearExactExtract", "LinearIntervalExtract").replace(".observed polls", "").replace(".observed", "")
          .replace("host take polls ", "host take ").replace("host_result take polls ", "host_result take "))
    invalid = once(read(here, "ProgramInvalid"), "open PowerBudgetExtract (Polls)\n", "")
    invalid = once(invalid, "ProgramTake → ∀ (polls : Polls)", "ProgramTake → ∀")
    invalid = once(invalid, "intro take polls p", "intro take p")
    write("ProgramInvalid", invalid.replace(".observed polls", "").replace(".observed", "")
          .replace("host_result take polls ", "host_result take ").replace("LinearExactExtract", "LinearIntervalExtract"))
    expression = import_module("prepare-expression")
    stack = expression.exact_stack_copy(here, "LinearInterval", "LinearIntervalExtract")
    source = read(here, "ExactStack")
    returns = "open OperandCall.value (Value)\n\n" + decl(source, "constantReturns")
    write("ExactStack", once(stack, "end Feelite.ExactStack", returns + "\n\nend Feelite.ExactStack"))

    with redirect_stdout(StringIO()):
        layout_proofs(here, out)
    modules((out, linear, checked / "ExpressionProof", checked, here),
            "IntervalLinearDispatch", "IntervalLinearRows", "IntervalLinearProgram",
            "NumberDomainCombine", "NumberDomainMultiply", "NumberDomainExchange")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    if sys.argv[1] == "--public":
        checked, out = map(Path, sys.argv[2:])
        if not out.is_dir():
            raise ValueError("Expected the interval public output directory")
        public_proofs(here, checked, out)
    else:
        out = Path(sys.argv[1])
        out.mkdir()
        layout_proofs(here, out)
        print(here, "IntervalBuilder", sep="\t")
        print(here, "IntervalMeasurement", sep="\t")
        print(here, "IntervalLinearRows", sep="\t")
