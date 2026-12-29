"""Isolate the DivisionProbe name table so that the division proofs and the exact arithmetic proofs can be checked together."""
from proof_sources import source_path
from pathlib import Path
import re
import sys

tracked, generated, out, work = map(Path, sys.argv[1:5])
out.mkdir(parents=True, exist_ok=True)
roots = sys.argv[5:] or ["NormalizeWideContract"]
done = {}
import_line = re.compile(r"^(?:public )?import (\S+)$", re.M)

def visit(module):
    if module in done:
        return done[module]
    rel = Path(*module.split(".")).with_suffix(".lean")
    order = (generated, work, tracked) if module == "DivisionProbe" else (work, tracked, generated)
    source = next((source_path(base, rel) for base in order if source_path(base, rel).is_file()), None)
    if source is None:
        return False
    data = source.read_text()
    dependencies = import_line.findall(data)
    moves = {dep for dep in dependencies if visit(dep)}
    move = bool(moves) or module == "DivisionProbe"
    done[module] = move
    if not move:
        return False
    if module == "DivisionProbe":
        # These generated global instance names also occur in the actual
        # arithmetic probe. As in normalize-scale-reference.py, remove only
        # duplicate, unused registrations from this isolated loading view.
        for item in ("decimal_factors.DecimalFactor", "fixed_exact.normalized.ExactDecimal",
                     "fixed_exact.normalized.FixedExactError",
                     "fixed_exact.normalized.StoredCoefficient",
                     "fixed_exact.normalized.Width", "radix_carry.LimbOp"):
            pattern = r"@\[discriminant isize\]\n(?=inductive " + re.escape(item) + r" where)"
            data, count = re.subn(pattern, "", data)
            if count != 1:
                raise ValueError(f"{source}: expected one unused discriminator on {item}")
    # Use renamed module files only on paths depending on DivisionProbe.
    data = import_line.sub(
        lambda m: m.group(0).replace(m.group(1), "NormalizeDivisionReference." + m.group(1))
        if m.group(1) in moves else m.group(0), data)
    edits = set()
    for private_ref in re.finditer(r"(?:\bfrom |Lean\.mkPrivateNameCore `)([\w.]+)", data):
        if private_ref.group(1) in done and done[private_ref.group(1)]:
            edits.add((private_ref.start(1), private_ref.end(1),
                       "NormalizeDivisionReference." + private_ref.group(1)))
    for a, b, replacement in sorted(edits, reverse=True):
        data = data[:a] + replacement + data[b:]
    # Rename Lean occurrences only, not strings including Rust-name metadata.
    segments = re.split(r'("(?:[^"\\]|\\.)*")', data)
    for i in range(0, len(segments), 2):
        segments[i] = re.sub(r"(?<![.\w])feelite_decnum\b",
                             "NormalizeDivisionReference.feelite_decnum", segments[i])
    module_path = out / "NormalizeDivisionReference" / rel
    module_path.parent.mkdir(parents=True, exist_ok=True)
    module_path.write_text("".join(segments))
    print(str(module_path))
    return True

for root in roots:
    visit(root)
