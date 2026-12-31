# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import sys

from prepare_bindings import decl, operands, once


FAMILY = "LinearCount"


def without(source, start, end):
    first = source.index(start)
    return source[:first] + source[source.index(end, first):]


def prepare(here, checked, out):
    def read(module):
        return source_path(here, module + ".lean").read_text()

    def write(module, source):
        (out / (module + ".lean")).write_text(source)

    boundaries = import_module("prepare-call-boundaries")
    ordering = import_module("prepare-ordering")
    public = checked / "LinearProgramProof"
    write("OperandCalls", operands(here))
    write("LinearExact", once(read("LinearExact"), "import DirectCalls", "import BinaryCalls"))
    expression = import_module("prepare-expression")
    write("ExactStack", expression.exact_stack_copy(here, "LinearExact", "LinearExactExtract"))
    projection = decl(read("ExactPublication"), "Projection")
    write("CountProjection", "import NumberPublication\n\n"
          "namespace Feelite.ExactOperators\n\n"
          "open Aeneas Aeneas.Std\n"
          "open feelite.number.render_segments (DigitDomain)\n"
          "open PublicationExtract.core.result.Result (err)\n\n"
          + projection + "\n\nend Feelite.ExactOperators\n")
    write("ScalarCalls", boundaries.scalar(here))
    write("CountCallDispatch", boundaries.dispatch(here, FAMILY))
    for module in ("OutcomeCalls", "ProgramInputs", "OperationBudgetProbe", "NumberPublication"):
        write(module, (public / (module + ".lean")).read_text())

    ordering.public_stage(here, checked, out, FAMILY)
    publication = (out / "OrderingPublication.lean").read_text()
    write("OrderingPublication", once(publication, "open OutcomeCall.eval.state (Evaluation)",
                                     "open PowerBudgetExtract.eval.state (Evaluation)"))
    polls = (checked / "ExpressionProof/StackObservations.lean").read_text()
    write("StackObservations", polls.split("namespace LinearExactExtract", 1)[0])
    write("OrderingObservations", ordering.observations(read(FAMILY), FAMILY))
    for module in ("NumberCopyConnections", "OrderingHost"):
        write(module, once(read(module), "import LinearOrdering", "import " + FAMILY))
    instructions = without(read("OrderingInstructions"), "theorem step_binary", "theorem step_finish")
    instructions = once(instructions, "open BinaryExtract.eval (operate_binary)\n\n", "")
    write("OrderingInstructions", instructions.replace("LinearOrderingExtract", FAMILY + "Extract"))
    loop = without(read("OrderingLoop"), "theorem binary_refused", "theorem input_cancelled")
    loop = without(loop, "theorem binary_cancelled", "theorem input_failed")
    loop = without(loop, "theorem binary_failed", "theorem finish_instruction")
    loop = once(loop, "open BinaryExtract.eval (operate_binary)\n", "")
    loop = once(loop, "open OperandCall.syntax.ast (Op)\n", "")
    write("OrderingLoop", loop.replace("LinearOrderingExtract", FAMILY + "Extract"))
    reads = read("OrderingReads").split("inductive Reading", 1)[0]
    write("OrderingReads", once(reads, "import OrderingLowering", "import OrderingHost")
          + "end\nend Feelite.OrderingEvaluation\n")

    call = without(read("CallInstructions"), "theorem read_constant", "def writeOutcome")
    call = without(call, "theorem step_copy", "theorem step_finish")
    call = once(call, "import LinearScalar", "import OrderingObservations")
    call = once(call, "def guarded (state", "def guarded (poll : PowerBudgetExtract.Poll) (state")
    call = call.replace("StepBudget.spend_step ", "StepBudget.spend_step.observed poll ")
    call = call.replace("guarded state", "guarded poll state")
    call = call.replace("    {next :", "    {poll : PowerBudgetExtract.Poll} {next :")
    call = without(call, "theorem step_finish", "def clearArguments")
    call = once(call, "CallSite Instr LinearProgram Operand Site", "Instr LinearProgram Site")
    write("CallInstructions", call.replace("LinearScalarExtract", FAMILY + "Extract"))
    registers = without(read("CallRegisters"), "theorem copy_admitted", "def oneWindow")
    registers = registers.split("def twoWindow", 1)[0] + "end\nend Feelite.CallInstructions\n"
    write("CallRegisters", registers.replace("LinearScalarExtract", FAMILY + "Extract"))
    lowering = without(read("CallLiteralLowering"), "structure Library", "theorem push_small")
    lowering = without(lowering, "theorem pull_left", "theorem argument_register")
    lowering = lowering.replace("open feelite.number (Number)\n", "")
    write("CallLiteralLowering", lowering.replace("LinearScalarExtract", FAMILY + "Extract"))
    builtin = without(read("BuiltinCallInstruction"), "theorem step_negate", "\nend\n")
    builtin = once(builtin, "(state : Evaluation)", "(poll : PowerBudgetExtract.Poll) (state : Evaluation)")
    builtin = builtin.replace("step state", "step.observed poll state")
    builtin = builtin.replace("StepBudget.spend_step ", "StepBudget.spend_step.observed poll ")
    builtin = builtin.replace("guarded state", "guarded poll state").replace("[step,", "[step.observed,")
    write("BuiltinCallInstruction", builtin.replace("LinearScalarExtract", FAMILY + "Extract"))



if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    checked, out = (Path(path).resolve() for path in sys.argv[1:3])
    out.mkdir()
    prepare(here, checked, out)
    import_module("prepare-program").modules(
        (out, checked, checked / "ExpressionProof", checked / "LinearProgramProof",
         here), *sys.argv[3:])
