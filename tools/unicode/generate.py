#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate FEELite's pinned tables directly from Unicode and W3C data.

Normal generation and --check are offline. --fetch obtains the exact upstream
inputs recorded in sources.json and refuses any changed upstream bytes.
"""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DATA = HERE / "data"
UNICODE = DATA / "17.0.0"
LIMIT = 0x110000


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def xml_name_classes(raw):
    text = raw.decode("utf-8")
    result = {}
    for name in ("BaseChar", "Ideographic", "CombiningChar", "Digit", "Extender"):
        production = re.search(
            rf'<prod\b[^>]*id="NT-{name}"[^>]*>(.*?)</prod>', text, re.S
        )
        if production is None:
            raise ValueError(f"missing XML production {name}")
        rhs = re.search(r"<rhs>(.*?)</rhs>", production[1], re.S)
        if rhs is None:
            raise ValueError(f"missing XML production body {name}")
        result[name] = [
            [int(first, 16), int(last or first, 16)]
            for first, last in re.findall(r"#x([0-9A-Fa-f]+)(?:-#x([0-9A-Fa-f]+))?", rhs[1])
        ]
        if not result[name]:
            raise ValueError(f"empty XML production {name}")
    return encoded(result)


def xsd_blocks(raw):
    text = raw.decode("utf-8")
    # The XML source retains deleted text as change markup; omit that text.
    text = re.sub(r'<phrase\s+diff="del">.*?</phrase>', "", text, flags=re.S)
    result = defaultdict(list)
    for row in re.findall(r"<tr>(.*?)</tr>", text, re.S):
        cells = [re.sub(r"<[^>]+>", "", cell).strip() for cell in re.findall(r"<td[^>]*>(.*?)</td>", row, re.S)]
        for i in range(len(cells) - 2):
            if re.fullmatch(r"#x[0-9A-Fa-f]+", cells[i]) and re.fullmatch(r"#x[0-9A-Fa-f]+", cells[i + 1]):
                name = cells[i + 2]
                if re.fullmatch(r"[A-Za-z0-9-]+", name):
                    result[name].append([int(cells[i][2:], 16), int(cells[i + 1][2:], 16)])
    if "Specials" not in result:
        raise ValueError("missing XSD block table")
    return encoded(result)


def source_inputs(fetch):
    records = json.loads((HERE / "sources.json").read_text())["inputs"]
    transforms = {"copy": lambda b: b, "xml-names": xml_name_classes, "xsd-blocks": xsd_blocks}
    for entry in records:
        path = DATA / entry["file"]
        if fetch:
            with urlopen(entry["url"], timeout=60) as response:
                raw = response.read()
            source_digest = entry["sha256"] if entry["transform"] == "copy" else entry["source_sha256"]
            if hashlib.sha256(raw).hexdigest() != source_digest:
                raise ValueError(f"upstream content changed: {entry['url']}")
            raw = transforms[entry["transform"]](raw)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        if hashlib.sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
            raise ValueError(f"source digest mismatch: {path}")


def merge(intervals):
    result = []
    for low, high in sorted(intervals, key=lambda pair: (pair[0], pair[1])):
        if not 0 <= low <= high < LIMIT:
            raise ValueError("invalid Unicode interval")
        if result and low <= result[-1][1] + 1:
            result[-1] = (result[-1][0], max(high, result[-1][1]))
        else:
            result.append((low, high))
    return result


def unicode_records():
    categories = ["Cn"] * LIMIT
    lower, upper = {}, {}
    pending = None
    for line in (UNICODE / "UnicodeData.txt").read_text().splitlines():
        row = line.split(";")
        cp, name, category = int(row[0], 16), row[1], row[2]
        if name.endswith(", First>"):
            if pending is not None:
                raise ValueError("nested Unicode range")
            pending = (cp, category)
        elif name.endswith(", Last>"):
            if pending is None or pending[1] != category:
                raise ValueError("unpaired Unicode range")
            start = pending[0]
            categories[start:cp + 1] = [category] * (cp - start + 1)
            pending = None
        else:
            categories[cp] = category
        if row[12]:
            upper[cp] = (int(row[12], 16),)
        if row[13]:
            lower[cp] = (int(row[13], 16),)
    if pending is not None:
        raise ValueError("unfinished Unicode range")
    for line in (UNICODE / "SpecialCasing.txt").read_text().splitlines():
        fields = [field.strip() for field in line.split("#", 1)[0].split(";")]
        if len(fields) >= 5 and fields[0] and not fields[4]:
            cp = int(fields[0], 16)
            lower[cp] = tuple(int(value, 16) for value in fields[1].split())
            upper[cp] = tuple(int(value, 16) for value in fields[3].split())
    return categories, lower, upper


def property_ranges(categories):
    result = defaultdict(list)
    begin = 0
    for cp in range(1, LIMIT + 1):
        if cp == LIMIT or categories[cp] != categories[begin]:
            result[categories[begin]].append((begin, cp - 1))
            begin = cp
    # XML Schema 1.0 Appendix F defines these categories. Cs and the UCD
    # aggregate LC are not productions of its IsCategory grammar.
    del result["Cs"]
    for group in "CLMNPSZ":
        result[group] = merge(interval for name, ranges in list(result.items()) if len(name) == 2 and name.startswith(group) for interval in ranges)
    return dict(result)


def add_blocks(properties):
    # XML Schema permits the Unicode Database's complete block repertoire,
    # with spaces removed from canonical names. Use every block in the pinned
    # UCD version, excluding the surrogate blocks forbidden by Appendix F.
    blocks = {}
    for line in (UNICODE / "Blocks.txt").read_text().splitlines():
        text = line.split("#", 1)[0].strip()
        if not text:
            continue
        bounds, canonical = (part.strip() for part in text.split(";"))
        low, high = (int(part, 16) for part in bounds.split(".."))
        if low <= 0xDFFF and 0xD800 <= high:
            continue
        name = "".join(canonical.split())
        if not re.fullmatch(r"[A-Za-z0-9-]+", name):
            raise ValueError(f"invalid canonical block name: {canonical}")
        blocks[name] = [(low, high)]
    # Preserve the names AND ranges explicitly defined by the selected XSD
    # edition. Other blocks use the current pinned UCD ranges. This includes
    # all blocks from both official sources without a hand-selected whitelist.
    blocks.update(json.loads((DATA / "xsd-blocks.json").read_text()))
    for name, ranges in blocks.items():
        properties["Is" + name] = merge(ranges)


def shorthand_ranges(properties):
    xml = json.loads((DATA / "xml-name-classes.json").read_text())
    initial = merge(xml["BaseChar"] + xml["Ideographic"] + [(0x3A, 0x3A), (0x5F, 0x5F)])
    name = merge(initial + xml["Digit"] + xml["CombiningChar"] + xml["Extender"] + [(0x2D, 0x2E)])
    return {
        "d": properties["Nd"],
        "w": merge(properties["L"] + properties["M"] + properties["N"] + properties["S"]),
        "s": [(0x9, 0xA), (0xD, 0xD), (0x20, 0x20)],
        "i": initial,
        "c": name,
    }


def case_tables(lower, upper):
    candidates = set(lower) | set(upper)
    for mapping in (lower, upper):
        candidates.update(value[0] for value in mapping.values() if len(value) == 1)
    mappings = [(cp, lower.get(cp, (cp,)), upper.get(cp, (cp,))) for cp in sorted(candidates)]
    expanded = sorted({value for _, lo, up in mappings for value in (lo, up) if len(value) != 1})
    identifiers = {value: LIMIT + i for i, value in enumerate(expanded)}

    def identifier(value):
        return value[0] if len(value) == 1 else identifiers[value]

    by_lower, by_upper = defaultdict(set), defaultdict(set)
    for cp, lo, up in mappings:
        by_lower[lo].add(cp)
        by_upper[up].add(cp)
    cases, variants = [], []
    for cp, lo, up in mappings:
        equivalents = sorted((by_lower[lo] | by_upper[up]) - {cp})
        start = len(variants)
        variants.extend(equivalents)
        cases.append((cp, identifier(lo), identifier(up), start, len(variants)))
    if len(variants) >= 65536:
        raise ValueError("case variant indexes need a wider representation")
    return cases, variants


def rust_array(name, rust_type, rows, render, width=4, *, visibility=""):
    lines = ["#[rustfmt::skip]", f"{visibility}static {name}: &[{rust_type}] = &["]
    for i in range(0, len(rows), width):
        lines.append("    " + " ".join(render(value) + "," for value in rows[i:i + width]))
    return "\n".join(lines + ["];", ""])


HEADER = """// SPDX-License-Identifier: Unicode-3.0
// Generated by tools/unicode/generate.py from pinned Unicode 17.0.0 and W3C data.
// Source URLs and exact input hashes: tools/unicode/sources.json.
// Copyright © 1991-2025 Unicode, Inc. See LICENSES/Unicode-LICENSE.txt.
"""


def generated():
    categories, lower, upper = unicode_records()
    properties = property_ranges(categories)
    add_blocks(properties)
    shorthands = shorthand_ranges(properties)
    ranges, names, shorts = [], [], []
    for name, values in sorted(properties.items()):
        first = len(ranges)
        ranges.extend(values)
        names.append((name, first, len(ranges)))
    for name, values in shorthands.items():
        first = len(ranges)
        ranges.extend(values)
        shorts.append((name, first, len(ranges)))
    cases, variants = case_tables(lower, upper)
    data = HEADER + rust_array("RANGES", "(u32, u32)", ranges, lambda r: f"(0x{r[0]:x}, 0x{r[1]:x})")
    data += rust_array("PROPERTIES", "(&str, usize, usize)", names, lambda r: f'("{r[0]}", {r[1]}, {r[2]})', 1)
    data += rust_array("SHORTHANDS", "(char, usize, usize)", shorts, lambda r: f"('{r[0]}', {r[1]}, {r[2]})", 1)
    data += rust_array("CASES", "(u32, u32, u32, u16, u16)", cases, lambda r: f"(0x{r[0]:x}, 0x{r[1]:x}, 0x{r[2]:x}, {r[3]}, {r[4]})", 2)
    data += rust_array("CASE_VARIANTS", "u32", variants, lambda cp: f"0x{cp:x}", 12)
    return data


def casing_context():
    properties = {"Cased": [], "Case_Ignorable": []}
    for line in (UNICODE / "DerivedCoreProperties.txt").read_text().splitlines():
        fields = line.partition("#")[0].split(";")
        if len(fields) < 2 or fields[1].strip() not in properties:
            continue
        bounds = fields[0].strip().split("..")
        properties[fields[1].strip()].append((int(bounds[0], 16), int(bounds[-1], 16)))
    data = HEADER
    for name, intervals in properties.items():
        data += rust_array(
            name.upper(), "(u32, u32)", merge(intervals),
            lambda r: f"(0x{r[0]:x}, 0x{r[1]:x})", visibility="pub(super) ",
        )
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download and verify pinned official inputs")
    parser.add_argument("--check", action="store_true", help="check that checked-in generated tables are exact")
    args = parser.parse_args()
    source_inputs(args.fetch)
    for filename, source in [
        ("regex/unicode_tables_data.rs", generated()),
        ("casing_context.rs", casing_context()),
    ]:
        path = ROOT / "core/src/eval" / filename
        data = source.encode("utf-8")
        if args.check:
            if path.read_bytes() != data:
                raise SystemExit(f"generated Unicode table differs: {path.relative_to(ROOT)}")
        else:
            path.write_bytes(data)
        print(f"{path.relative_to(ROOT)}: {len(data)} bytes, sha256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
