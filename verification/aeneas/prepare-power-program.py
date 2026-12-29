# SPDX-License-Identifier: Apache-2.0
from importlib import import_module
from pathlib import Path
import sys

from prepare_bindings import prepared_number_domain

program = import_module("prepare-program")


def prepare(here, compiled, out, family):
    out.mkdir()
    public = compiled / "ProgramProof"
    linear = compiled / "LinearProgramProof"
    expression = compiled / "ExpressionProof"
    (out / "ExactStack.lean").write_bytes((here / "ExactStack.lean").read_bytes())
    model = (expression / "LinearExact.lean").read_text()
    (out / "LinearExact.lean").write_text(program.replace(model, "import DirectCalls", "import BinaryCalls"))
    number_module = Path("NormalizeReference/NumberDomainProbe.lean")
    (out / number_module.parent).mkdir()
    (out / number_module).write_text(prepared_number_domain(compiled / number_module))
    if family == "PowerEvaluation":
        binary = compiled / "BinaryCalls.lean"
    else:
        equality = compiled / "EqualityProof"
        binary = equality / "BinaryCalls.lean"
        for name in ("EqualityCalls", "EqualityDispatch", "EqualityBoundary"):
            (out / (name + ".lean")).write_bytes((equality / (name + ".lean")).read_bytes())
    (out / "BinaryCalls.lean").write_bytes(binary.read_bytes())
    program.modules((out, public, linear, expression, compiled, here), family,
                    "NumberDomainCombine", "NumberDomainMultiply", "NumberDomainExchange")


if __name__ == "__main__":
    compiled, out = map(Path, sys.argv[1:3])
    family = sys.argv[3]
    if family not in ("PowerEvaluation", "ProgramEquality"):
        raise ValueError("Unexpected public proof family: " + family)
    prepare(Path(__file__).resolve().parent, compiled, out, family)
