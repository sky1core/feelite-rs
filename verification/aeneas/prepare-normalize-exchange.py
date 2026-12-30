from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import TOKEN, statements
from exact_arithmetic_repairs import EXCHANGED, STRIP, instantiate, namespace, originals

here, out = map(Path, sys.argv[1:])
template = (here / "WithExchange.lean.in").read_text()
standalone = statements(source_path(here, "normalize-words-extracted.lean.in").read_text())
exact = "fixed_exact.normalized."
wide = "fixed_division.wide."
kernel = [STRIP + suffix for suffix in ("_loop.body", "_loop", "")]
padding = "decimal_factors.Uint256.remove_decimal_padding"
normalize = exact + "normalize_words"
array_normalize = "ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize"
normalizers = {
    "ExactArithmeticProbe": array_normalize,
    "DivisionProbe": normalize,
    "NumberDomainProbe": array_normalize,
}
callers = {
    "ExactArithmeticProbe": exact + "exact_arithmetic",
    "DivisionProbe": wide + "divide_fixed",
    "ModuloProbe": "fixed_modulo.decimal_modulo",
}


def exchange_chain(defs, prefix, roots):
    dependencies = {prefix + kernel[0]: set()}
    for name, declaration in defs.items():
        if name in dependencies or not declaration.startswith(("def", "impl_def")):
            continue
        references = set(TOKEN.findall(declaration)) - {name}
        if parents := references.intersection(dependencies):
            dependencies[name] = parents

    required = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in required:
            required.add(name)
            pending.extend(dependencies[name])
    return [name for name in defs if name in required]


for probe, module in EXCHANGED.items():
    prefix = namespace(probe)
    defs = statements(source_path(here, probe + ".lean").read_text())
    normalizer = normalizers.get(probe)
    root_name = callers.get(probe)
    roots = [prefix + kernel[-1]]
    if prefix + padding in defs:
        roots.append(prefix + padding)
    if normalizer:
        roots.append(normalizer)
    if root_name:
        roots.append(prefix + root_name)
    if not prefix:
        for name in kernel + [name for name in (padding, normalize) if name in defs]:
            if defs[name] != standalone[name]:
                raise ValueError(f"{probe} disagrees with the standalone extraction at {name}")
    chain = exchange_chain(defs, prefix, roots)
    body, rest = instantiate(template, probe).split("@NORMALIZATION@\n")
    normalized, root = rest.split("@CALLERS@\n")
    if normalizer:
        space = "feelite" if prefix else "feelite_decnum"
        body += normalized.replace("@NORMALIZER@", normalizer).replace("@NORMALIZER_MODEL@", space + "." + normalizer)
    if root_name:
        body += root.replace("@ROOT@", prefix + root_name)
    definitions = originals(here, probe, chain)
    definitions = re.sub(r"(?m)^impl_def(\s+[\w.]+)(\s+:)",
                         r"impl_def\1 [inst : Library]\2", definitions)
    (out / (module + ".lean")).write_text(body.replace("@DEFINITIONS@", definitions))
