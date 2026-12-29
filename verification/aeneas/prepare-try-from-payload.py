"""Copy the emitted error enum and i128 conversions unchanged into a module beside each repaired probe."""
from proof_sources import source_path
from pathlib import Path
import sys

from normalize_try_from import DECL, ENUM, PROBES

here, out = map(Path, sys.argv[1:])
template = (here / "TryFromPayload.lean.in").read_text()
for marker in ("@PROBE@", "@ERROR_KIND@", "@CONVERSIONS@"):
    if template.count(marker) != 1:
        raise ValueError(f"expected one {marker} in the template")


def original(probe):
    source = source_path(here, probe + ".lean").read_text()
    enums = ENUM.findall(source)
    matched = list(DECL.finditer(source))
    if len(enums) != 1 or sorted(match[1].split(".")[0] for match in matched) != ["I64", "U64"]:
        raise ValueError(f"expected one error enum and the two i128 conversions in {probe}")
    return enums[0].rstrip("\n"), "\n\n".join(match[0] for match in matched)


originals = {probe: original(probe) for probe in PROBES}
for probe, (enum, conversions) in originals.items():
    module = template.replace("@PROBE@", probe).replace("@ERROR_KIND@", enum)
    (out / (probe.removesuffix("Probe") + "TryFromPayload.lean")).write_text(
        module.replace("@CONVERSIONS@", conversions))
