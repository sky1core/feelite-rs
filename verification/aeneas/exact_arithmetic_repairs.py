"""The definitions that repair-exact-arithmetic.py rewrites in each probe, and the generated module
whose theorem equates each rewritten definition with its extracted text."""
from proof_sources import source_path
from pathlib import Path

from aeneas_declarations import statements
import normalize_try_from

PROBES = ("ExactArithmeticProbe", "DivisionProbe", "ModuloProbe", "QuantizeProbe", "NumberDomainProbe")
COMBINE = "radix_carry.combine_equal_width"
MULTIPLY = "fixed_exact.normalized.mul_active"
STRIP = "decimal_factors.strip_decimal_trailing_zeros"
ITERATOR = "core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT"
NEXT_FIELD = ("next := core.slice.iter.IteratorIterMut.next", "next := Feelite.MutableSliceZip.forwardNext")
# The library's swap returns the two exchanged values; the extraction expects a backward function as well.
EXCHANGE = (
    ("let (words1, scratch2, swap_back) := core.mem.swap words scratch1",
     "let (words1, scratch2) := core.mem.swap words scratch1"),
    ("let (s4, s5) := swap_back (s3, s2)", "let (s4, s5) := core.mem.swap s3 s2"),
)
CONVERSIONS = tuple(kind + ".Insts.CoreConvertTryFromI128TryFromIntError.try_from" for kind in ("I64", "U64"))
ERROR_KIND = "core.num.error.IntErrorKind"

COMBINED = {probe: probe.removeprefix("Exact").removesuffix("Probe") + "Combine" for probe in PROBES
            if probe != "QuantizeProbe"}
# The tying module of mul_active and the module that proves mulActiveExact on the repaired probe.
MULTIPLIED = {
    "ExactArithmeticProbe": ("ArithmeticMultiply", "ActiveLimbMultiplyOuter"),
    "DivisionProbe": ("DivisionMultiply", "DivisionExtractedWords.ActiveLimbMultiplyOuter"),
    "ModuloProbe": ("ModuloMultiply", "ModuloExtractedWords.ActiveLimbMultiplyOuter"),
    "NumberDomainProbe": ("NumberDomainMultiply", "CoreWorld.ActiveLimbMultiplyOuter"),
}
EXCHANGED = {
    "ExactArithmeticProbe": "ArithmeticExchange",
    "DivisionProbe": "DivisionExchange",
    "ModuloProbe": "ModuloExchange",
    "QuantizeProbe": "QuantizeExchange",
    "NumberDomainProbe": "NumberDomainExchange",
}
CONVERTED = {probe: probe.removesuffix("Probe") + "TryFromPayload" for probe in normalize_try_from.PROBES}
PLACES = (
    (COMBINED, (COMBINE + "_loop.body", COMBINE)),
    ({probe: tying for probe, (tying, _) in MULTIPLIED.items()},
     (MULTIPLY + "_loop0_loop0.body", MULTIPLY + "_loop0.body")),
    (EXCHANGED, (STRIP + "_loop.body",)),
)


def namespace(probe):
    return "feelite_decnum." if probe == "NumberDomainProbe" else ""


def markers(probe):
    space = "feelite" if probe == "NumberDomainProbe" else "feelite_decnum"
    return {"@PROBE@": probe, "@SPACE@": space, "@RAW@": namespace(probe),
            "@MODEL@": space + "." + namespace(probe)}


def instantiate(template, probe):
    for marker, value in markers(probe).items():
        template = template.replace(marker, value)
    return template


def ties(probe):
    """Each rewritten definition with its tying module; the iterator instance is read by no repaired definition."""
    found = {namespace(probe) + name: modules[probe]
             for modules, names in PLACES if probe in modules for name in names}
    if probe in CONVERTED:
        found.update({name: CONVERTED[probe] for name in CONVERSIONS + (ERROR_KIND,)})
    if probe != "QuantizeProbe":
        found[ITERATOR] = None
    return found


def originals(here, probe, names):
    """The extracted definitions of the probe, each found once and unchanged in the committed text."""
    raw = source_path(Path(here), probe + ".lean").read_text()
    defs = statements(raw)
    for name in names:
        if raw.count(defs[name]) != 1:
            raise ValueError(f"expected one unchanged definition of {name} in {probe}")
    return "\n\n".join(defs[name] for name in names)

