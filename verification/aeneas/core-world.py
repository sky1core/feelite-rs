#!/usr/bin/env python3
"""Rewrite proof modules checked against another extracted model so that Lean
checks the same proof text against the Core-crate model.

usage: core-world.py SOURCE_DIR MODEL[,MODEL...] CORE_MODEL OUTPUT_DIR [--share-number-contracts]
    [--generated MODULE[,MODULE...]] ROOT...

Each MODEL is an extracted model that the ported modules import. Its import is
replaced by CORE_MODEL. A decnum-crate MODEL declares `namespace
feelite_decnum`; references to its declarations are requalified to their
names in CORE_MODEL. A Core-crate MODEL declares `namespace feelite`; its
references need no change. A declaration that CORE_MODEL lacks is not
rewritten; a ported module that refers to it fails the Lean check.

Each generated MODULE is read from OUTPUT_DIR, where the Lean check writes it,
and must not exist in SOURCE_DIR. A module named `NormalizeDivisionReference.X`
is the copy of X that normalize-division-reference.py renames to load it beside
a second decnum model; both models are CORE_MODEL here, so it stands for the
port of X.
"""
import os
from proof_sources import source_path
import re
import sys

REFERENCE = "NormalizeDivisionReference."


def fail(message):
    sys.exit(message)


def declared(path, namespace):
    text = open(path, encoding="utf-8").read()
    start = f"namespace {namespace}\n"
    end = f"end {namespace}"
    if text.count(start) != 1 or text.count(end) != 1:
        return None
    body = text.split(start, 1)[1].rsplit(end, 1)[0]
    names = re.findall(
        r"^(?:noncomputable )?(?:def|axiom|structure|inductive|abbrev|impl_def)\s+(\S+)",
        body,
        flags=re.M,
    )
    if not names:
        fail(f"{path}: no declarations")
    return set(names)


def unreferenced(name):
    return name[len(REFERENCE):] if name.startswith(REFERENCE) else name


def main():
    if len(sys.argv) < 6:
        fail(__doc__)
    source, decnum_path, core_path, output = sys.argv[1:5]
    roots = sys.argv[5:]
    share_contracts = roots[0] == "--share-number-contracts"
    if share_contracts:
        roots = roots[1:]
    generated = set()
    if roots[:1] == ["--generated"]:
        if len(roots) < 2:
            fail(__doc__)
        generated = set(roots[1].split(","))
        roots = roots[2:]
    if not roots:
        fail(__doc__)
    for module in sorted(generated):
        if source_path(source, module + ".lean").exists():
            fail(f"generated module {module} also exists in {source}")
        if not os.path.exists(os.path.join(output, module + ".lean")):
            fail(f"generated module {module} is missing in {output}")

    def path_of(module):
        if module.startswith("QuantizeExtractedWords."):
            return os.path.join(output, module.replace(".", "/") + ".lean")
        return source_path(output if module in generated else source, module + ".lean")

    def local_module(name):
        target = unreferenced(name)
        if target.startswith("QuantizeExtractedWords.") and os.path.isfile(path_of(target)):
            return target
        if target in generated or source_path(source, target + ".lean").exists():
            return target
        if target != name:
            fail(f"{name}: no module {target} to port")
        return None

    def local_imports(module):
        found = []
        for line in open(path_of(module), encoding="utf-8"):
            match = re.fullmatch(r"import (\S+)\n", line)
            target = local_module(match.group(1)) if match else None
            if target:
                found.append(target)
        return found

    decnum_paths = decnum_path.split(",")
    decnum_models = {os.path.splitext(os.path.basename(path))[0] for path in decnum_paths}
    core_model = os.path.splitext(os.path.basename(core_path))[0]
    decnum = set()
    for path in decnum_paths:
        names = declared(path, "feelite_decnum")
        if names is None and declared(path, "feelite") is None:
            fail(f"{path}: expected one namespace feelite_decnum or feelite")
        decnum |= names or set()
    with open(core_path, encoding="utf-8") as source_model:
        first_line = source_model.readline()
    if first_line == "import NormalizeReference.NumberDomainProbe\n":
        core_path = os.path.join(os.path.dirname(core_path), "NormalizeReference", "NumberDomainProbe.lean")
    core = declared(core_path, "feelite")
    if core is None:
        fail(f"{core_path}: expected one namespace feelite")
    product = set()
    moved = set()
    for name in sorted(decnum):
        if "feelite_decnum." + name in core:
            product.add(name.split(".")[0])
        elif name in core:
            moved.add(name.split(".")[0])
    if product & moved:
        fail(f"ambiguous first components: {sorted(product & moved)}")

    shared = {"SeparateTraversal", "FixedLimbDivision", "SliceSearch", "IteratorOrder",
              "WordDivisionModel", "WordDivisionTraversal"}
    preported = set()
    modules = []

    def visit(module):
        if module in modules or module in decnum_models or module in shared or module in preported:
            return
        if module == "DecimalPowerTable":
            table = os.path.join(output, "CoreWorld", module + ".lean")
            if not os.path.isfile(table):
                fail(f"{table}: expected the table from port-domain-digit-count.py")
            preported.add(module)
            return
        for dependency in local_imports(module):
            visit(dependency)
        modules.append(module)

    for root in roots:
        visit(root)
    ported = set(modules) | preported
    target = os.path.join(output, "CoreWorld")
    os.makedirs(target, exist_ok=True)
    qualified = re.compile(r"(?<![.\w])feelite_decnum\.([A-Za-z_][A-Za-z0-9_]*)")

    def requalify(match):
        first = match.group(1)
        if first in product:
            return match.group(0)
        if first in moved:
            return first
        fail(f"unclassified reference feelite_decnum.{first}")

    for module in modules:
        lines = open(path_of(module), encoding="utf-8").read().split("\n")
        header = []
        index = 0
        while index < len(lines) and (lines[index].startswith("import ") or not lines[index].strip()):
            line = lines[index]
            match = re.fullmatch(r"import (\S+)", line)
            if match:
                name = unreferenced(match.group(1))
                if name in decnum_models:
                    line = f"import {core_model}"
                elif name in ported:
                    line = f"import CoreWorld.{name}"
                elif name != match.group(1):
                    fail(f"{module}: {match.group(1)} is not ported")
            header.append(line)
            index += 1
        body = "\n".join(lines[index:])
        if module == "DivisionQuantumScalarWidth":
            start = "\nprivate theorem powersBridge : "
            stop = "\ntheorem powers10_correct :"
            rewrite = "  rw [powersBridge]\n"
            if any(body.count(part) != 1 for part in (start, stop, rewrite)):
                fail(f"{module}: unexpected table proof")
            body = body[:body.index(start)] + body[body.index(stop):]
            body = body.replace(rewrite, "")
        if module in {"NormalizeArithmeticContract", "ArithmeticNormalizePadding"}:
            # These proofs compare two isolated decnum extractions which
            # both map to the Core extraction.
            body = body.replace(REFERENCE + "feelite_decnum.", "feelite_decnum.")
        if module == "NormalizeArithmeticContract":
            body = body.replace(", castU64Same, castI64Same]", "]")
        if module == "WordDivisionQuantizeContract":
            body = body.replace("open Aeneas Aeneas.Std\n",
                                "open Aeneas Aeneas.Std _root_.Feelite.WordDivisionModel\n")
        if module == "QuantizeExtractedWordProof":
            body = body.replace("SliceSearch.val_zero_iff_bne_false",
                                "_root_.Feelite.SliceSearch.val_zero_iff_bne_false")
            body = body.replace("WordDivisionTraversal.agrees", "_root_.Feelite.WordDivisionTraversal.agrees")
            body = body.replace("wordsValue_lt from DecimalQuantizationPremises", "wordsValue_lt from CoreWorld.DecimalQuantizationPremises")
        body = re.sub(r"(?ms)^section ExtractedStandardBodies\n.*?^end ExtractedStandardBodies\n", "", body)
        if module == "DivisionCorePremises":
            cast = "I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from"
            model = f"""  exponentCast := fun e =>
    if h : -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63 then .ok (.Ok (I64.ofIntCore e.val h)) else .ok (.Err ())
"""
            replacements = (
                ("structure Dependencies where\n", f"structure Dependencies where\n  exponentCast : I128 → Result (core.result.Result I64 core.num.error.TryFromIntError)\n"),
                ("structure StandardLibraryContracts (d : Dependencies) : Prop where\n",
                 "structure StandardLibraryContracts (d : Dependencies) : Prop where\n  exponentCast : ExponentCast d.exponentCast\n"),
                ("noncomputable def extracted : Dependencies where\n",
                 f"noncomputable def extracted : Dependencies where\n  exponentCast := {cast}\n"),
                ("private noncomputable def model : Dependencies where\n",
                 "private noncomputable def model : Dependencies where\n" + model),
                ("  constructor\n  · intro x\n    exact ⟨_, rfl, I128.ofInt_val_eq _⟩",
                 """  constructor
  · intro e
    exact ⟨fun fits => ⟨_, dite_eq_left (show -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63 from fits), I64.ofInt_val_eq _⟩,
      fun outside => ⟨(), dite_eq_right (show ¬ (-(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63) from outside)⟩⟩
  · intro x
    exact ⟨_, rfl, I128.ofInt_val_eq _⟩"""),
            )
            for old, new in replacements:
                if body.count(old) != 1:
                    fail(f"{module}: unexpected exponent cast site {old!r}")
                body = body.replace(old, new)
        if module == "DivisionExactArithmetic":
            start = body.index("theorem exponentCastHolds")
            proof = body.index(" := by\n", start)
            end = body.index("\ntheorem reduced_quotient_below_min", proof)
            body = (body[:start] + body[start:proof].replace("exponentCastHolds", "exponentCastHolds (c : Contracts)") +
                    " := c.1.exponentCast\n" + body[end:])
            body = body.replace("(exponent : I128) (negative : Bool)\n    (below", "(exponent : I128) (negative : Bool) (c : Contracts)\n    (below", 1)
            body = body.replace("(exponentCastHolds exponent)", "(exponentCastHolds c exponent)", 1)
        if module == "DivisionExact":
            body = body.replace("(exponentCastHolds e)", "(exponentCastHolds c e)")
            body = body.replace("reduced_quotient_below_min inst n e negative below", "reduced_quotient_below_min inst n e negative c below", 1)
        body = qualified.sub(requalify, body)
        body = re.sub(r"(?m)^open Feelite$", "open _root_.feelite.Feelite", body)
        body = re.sub(r"(?m)^open (?!private\b).+$", lambda m: re.sub(
            r"(?<![.\w])feelite_decnum\b", "_root_.feelite.feelite_decnum", m[0]), body)

        def private_source(m):
            name = unreferenced(m.group(2))
            if name in ported:
                return m.group(1) + "CoreWorld." + name
            if name != m.group(2):
                fail(f"{module}: private names of unported {m.group(2)}")
            return m.group(0)

        body = re.sub(r"(open private [^\n]* from )(\S+)", private_source, body)
        body = re.sub(
            r"(Lean\.mkPrivateNameCore `)(\S+)(\s+`)",
            lambda m: m.group(1) + "CoreWorld." + unreferenced(m.group(2)) + m.group(3) + "feelite."
            if unreferenced(m.group(2)) in ported else fail(f"{module}: private name in unported {m.group(2)}"),
            body,
        )
        preamble = "\n".join(header).rstrip("\n") + "\n\n"
        if body.startswith("noncomputable section\n") and not re.search(r"(?m)^end\s*$", body):
            preamble += "noncomputable section\n\n"
            body = body.removeprefix("noncomputable section\n").lstrip("\n")
        text = preamble + "namespace feelite\n\n" + body.rstrip("\n") + "\n\nend feelite\n"
        if share_contracts and module == "NumberContractDefinitions":
            reference = os.path.join(output, "NormalizeReference", "CoreWorld", module + ".lean")
            reference_text = text.replace("import NumberDomainProbe\n", "import NormalizeReference.NumberDomainProbe\n", 1)
            with open(reference, encoding="utf-8") as ref:
                if ref.read() != reference_text:
                    fail("Different number contracts in the normalization and Core models")
            text = ("import NumberDomainProbe\nimport NormalizeReference.CoreWorld.NumberContractDefinitions\n"
                    "namespace feelite\n#print axioms Feelite.NumberMagnitude.contracts_defeq\nend feelite\n")
        destination = os.path.join(target, module.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(destination), exist_ok=True)
        with open(destination, "w", encoding="utf-8") as out:
            out.write(text)
    print("\n".join(module.replace(".", "/") for module in modules))


if __name__ == "__main__":
    main()
