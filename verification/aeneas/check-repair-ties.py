"""Compare the definitions that repair-exact-arithmetic.py changed with the tying modules of exact_arithmetic_repairs;
print the tying modules. With --final HERE OUT, check that the Lean texts under OUT other than the tying modules
name the replaced iterator instance only in copies of its repaired declaration."""
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import statements
from exact_arithmetic_repairs import COMBINED, EXCHANGED, ITERATOR, MULTIPLIED, NEXT_FIELD, PROBES, ties

added_import = "public import Aeneas\npublic import MutableSliceZip\n"


def header(text):
    return text[:text.index("\n/--")]


def readers(name, declarations):
    use = re.compile(re.escape(name) + r"(?![.\w])")
    return sorted(other for other, text in declarations if other != name and use.search(text))


def instance(declarations):
    """The statement of the iterator instance with the next field that the repair writes."""
    return declarations[ITERATOR].replace(*NEXT_FIELD)


def repaired(here, out):
    modules = set()
    for probe in PROBES:
        raw = source_path(here, probe + ".lean").read_text()
        repair = (out / ("NumberDomainRepaired.lean" if probe == "NumberDomainProbe" else probe + ".lean")).read_text()
        if header(repair) != header(raw).replace("public import Aeneas\n", added_import, 1):
            raise SystemExit(f"{probe}: the repair changed the module header beyond the MutableSliceZip import")
        before, after = statements(raw), statements(repair)
        if set(after) - set(before):
            raise SystemExit(f"{probe}: the repair added {sorted(set(after) - set(before))}")
        changed = {name for name, text in before.items() if after.get(name) != text}
        tied = ties(probe)
        if changed != set(tied):
            raise SystemExit(f"{probe}: rewritten without a tying theorem: {sorted(changed - set(tied))}; "
                             f"listed but not rewritten: {sorted(set(tied) - changed)}")
        if ITERATOR in tied and after[ITERATOR] != instance(before):
            raise SystemExit(f"{probe}: the repair changed {ITERATOR} beyond its next field")
        for name, module in tied.items():
            if module is None:
                if readers(name, after.items()):
                    raise SystemExit(f"{probe}: {name} is read by {readers(name, after.items())}")
                continue
            if (out / (module + ".lean")).read_text().count(before[name]) != 1:
                raise SystemExit(f"{module} does not copy the extracted {name} of {probe} once")
            modules.add(module)
    print("\n".join(sorted(modules)))


def final(here, out):
    tying = set(COMBINED.values()) | {module for module, _ in MULTIPLIED.values()} | set(EXCHANGED.values())
    own = {instance(statements(source_path(here, probe + ".lean").read_text())) for probe in PROBES
           if ITERATOR in ties(probe)}
    use = re.compile(re.escape(ITERATOR) + r"(?![.\w])")
    declared = 0
    for path in sorted(out.rglob("*.lean")):
        if path.stem in tying:
            continue
        text = path.read_text()
        for declaration in own:
            declared += text.count(declaration)
            text = text.replace(declaration, "")
        if use.search(text):
            raise SystemExit(f"{path.relative_to(out)}: {ITERATOR} is named outside its own declaration")
    if not declared:
        raise SystemExit(f"No compiled text declares {ITERATOR}")


if sys.argv[1] == "--final":
    final(*map(Path, sys.argv[2:]))
else:
    repaired(*map(Path, sys.argv[1:]))
