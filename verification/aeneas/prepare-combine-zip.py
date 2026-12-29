from pathlib import Path
import sys

from exact_arithmetic_repairs import COMBINE, COMBINED, instantiate, namespace, originals

here, out = map(Path, sys.argv[1:])
template = (here / "BorrowedCombine.lean.in").read_text()
chain = [COMBINE + suffix for suffix in ("_loop.body", "_loop", "")]
for probe, module in COMBINED.items():
    definitions = originals(here, probe, [namespace(probe) + name for name in chain])
    (out / (module + ".lean")).write_text(instantiate(template, probe).replace("@DEFINITIONS@", definitions))
