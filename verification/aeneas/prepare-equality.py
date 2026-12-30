# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

from aeneas_declarations import declarations, statement, unrecorded

source, dest = map(Path, sys.argv[1:])
text = source.read_text()
calls = declarations(text)
header = "import OperationBudgetProbe\n"
if text.count(header) != 1:
    raise ValueError("Unexpected binary imports")
text = text.replace(header, header + "import EqualityCalls\n")
for leaf in ("check_operands", "compare_expression"):
    name = "eval.builtin_collection_equal." + leaf
    previous = statement(calls[name])
    if not previous.startswith("axiom " + name + "\n") or text.count(previous) != 1:
        raise ValueError("Expected one opaque binary call to " + name)
    definition = "def " + previous.removeprefix("axiom ") + " :=\n  EqualityExtract." + name
    text = unrecorded(text, previous).replace(previous, definition)
dest.write_text(text)
