from proof_sources import source_path
from pathlib import Path
import sys

from exact_arithmetic_repairs import MULTIPLIED, MULTIPLY, instantiate, namespace, originals

here, out = map(Path, sys.argv[1:])
template = (here / "BorrowedProduct.lean.in").read_text()
value = (here / "MultiplyValue.lean.in").read_text()
chain = [MULTIPLY + suffix for suffix in ("_loop0_loop0.body", "_loop0_loop0", "_loop0.body", "_loop0", "")]
for probe, (module, proof) in MULTIPLIED.items():
    definitions = originals(here, probe, [namespace(probe) + name for name in chain])
    (out / (module + ".lean")).write_text(instantiate(template, probe).replace("@DEFINITIONS@", definitions))
    (out / (module + "Value.lean")).write_text(
        instantiate(value, probe).replace("@TYING@", module).replace("@EXACT@", proof))
exact = "fixed_exact.normalized."
coefficient = exact + "product_coefficient_words"
workspace = "ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace"
callers = {
    "ArithmeticProduct": originals(here, "ExactArithmeticProbe", [
        workspace + ".product", workspace, exact + "separated_sum", exact + "exact_arithmetic",
    ]),
    "ModuloProduct": originals(here, "ModuloProbe", [workspace + ".product", coefficient] + [
        "fixed_modulo." + name for name in (
        "multiply_mod", "shifted_remainder_loop.body", "shifted_remainder_loop",
        "shifted_remainder",
    )] + [
        "Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.shifted",
        "Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor",
        "fixed_modulo.modulo_aligned", "fixed_modulo.decimal_modulo",
    ]),
    "WideProduct": originals(here, "DivisionProbe", ["fixed_exp_log.wide_product"]) + "\n\n"
        + originals(here, "ExactProductCallees", [workspace + ".product", coefficient]),
}
variance = originals(here, "RootCallers", ["feelite_decnum.wide.mean.limb_workspace.multiply_into"])
for module, definitions in callers.items():
    src = source_path(here, module + ".lean.in").read_text().replace("@CALLERS@", definitions)
    (out / (module + ".lean")).write_text(src.replace("@VARIANCE@", variance))
