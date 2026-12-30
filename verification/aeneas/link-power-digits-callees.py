from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, statements, unrecorded


def link(src: str) -> str:
    start = "namespace feelite_decnum\n"
    end = "end feelite_decnum\n"
    if src.count(start) != 1 or src.count(end) != 1:
        raise ValueError("Unexpected decimal probe namespace")
    header = src[:src.index(start)]
    declarations = re.split(r"(?=^/-- )", src[src.index(start) + len(start):src.index(end)], flags=re.M)
    if sum(bool(d.strip()) for d in declarations) != 27:
        raise ValueError("Unexpected decimal probe declaration count")
    names = (
        "core.option.Option.map_or",
        "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition",
        "core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT",
        "core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len",
        "core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT",
    )
    selected = []
    for name in names:
        pattern = rf"^(?:axiom|def|impl_def)\s+{re.escape(name)}(?:\s|$)"
        found = [d for d in declarations if re.search(pattern, d, re.M)]
        if len(found) != 1:
            raise ValueError(f"Expected a single declaration for {name}")
        selected.append(found[0].strip())
    first = next(i for i, d in enumerate(declarations) if re.search(r"^def Uint256\b", d, re.M))
    last = next(i for i, d in enumerate(declarations)
                if re.search(r"^def fixed_decimal_coefficient\.significant_digit_range\s+\(input", d, re.M))
    body = [d.strip() for d in declarations[first:last + 1]]
    if len(body) != 11:
        raise ValueError("Unexpected decimal range dependency count")
    if not re.search(r"^axiom fixed_decimal_coefficient\.coefficient_into_decimal\b", body[1], re.M):
        raise ValueError("Expected opaque decimal writer")
    name = "fixed_decimal_coefficient.coefficient_into_decimal"
    provider = source_path(regenerated_models(__file__), "BlockWriterProbe.lean").read_text()
    signature = arrow_type(name, statements(provider)[name])
    original = statements(src)[name]
    if original.split() != f"axiom {name} : {signature}".split():
        raise ValueError("Unexpected coefficient writer signature")
    body[1] = unrecorded(body[1], original).replace(original, original.replace("axiom ", "def ", 1) +
                                                    " :=\n  PowerWriter.feelite_decnum." + name)
    imports = "module\npublic import Aeneas\n@[expose] public section\n"
    if header.count(imports) != 1:
        raise ValueError("Unexpected digit imports")
    header = header.replace(imports, "import Aeneas\nimport BlockWriterProbe\n")
    if "Bound.from_nonzero_words" in "\n".join(body):
        raise ValueError("Found untranslated digit constructor")
    return (header + "namespace PowerDigits.feelite_decnum\n\n"
            + "\n\n".join(selected + body) + "\n\nend PowerDigits.feelite_decnum\n")


if __name__ == "__main__":
    source, output = map(Path, sys.argv[1:])
    output.write_text(link(source.read_text()))
