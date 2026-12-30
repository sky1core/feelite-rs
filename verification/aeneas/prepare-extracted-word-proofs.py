"""Load common word proofs against the registered probe of the caller."""
from proof_sources import source_path
from pathlib import Path
import sys
import re

source, out = map(Path, sys.argv[1:3])
if sys.argv[3:] == ["--modulo-table"]:
    text = (source / "DecimalPowerTable.lean").read_text()
    replacements = (
        ("import LimbDigitsCall\nimport DivisionWordProofs", "import DecimalModuloWords", 1),
        ("open feelite_decnum (Uint256)", "open feelite_decnum", 1),
        ("Feelite.DecimalPowerTable", "Feelite.ModuloDecimalPowerTable", 3),
        ("open DivisionCorePremises", "open DecimalModuloPremises", 1),
        ("open DivisionProof", "open DecimalModuloProof", 1),
        ("open LimbDigitsCall\n", "", 1),
    )
    for before, after, count in replacements:
        if text.count(before) != count:
            raise ValueError(f"Unexpected modulo power table proof shape: {before!r}")
        text = text.replace(before, after)
    (out / "ModuloDecimalPowerTable.lean").write_text(text)
    sys.exit(0)

if sys.argv[3:] == ["--integer-table"]:
    text = (source / "DecimalPowerTable.lean").read_text()
    replacements = (
        ("import LimbDigitsCall\nimport DivisionWordProofs", "import IntegerProjectionWords", 1),
        ("open feelite_decnum (Uint256)", "open feelite_decnum", 1),
        ("Feelite.DecimalPowerTable", "Feelite.IntegerProjectionDecimalPowerTable", 3),
        ("open DivisionCorePremises (radix wordsValue)\n"
         "open DivisionProof (checked words_append words_cons words_nil)\nopen LimbDigitsCall",
         "open Feelite.NumberMultiply (radix)\nopen Feelite.IntegerProjectionPremises (wordsValue)\n"
         "open Feelite.IntegerProjectionProofs (ok_of_spec words_append)", 1),
        ("words_cons, words_nil, Nat.mul_zero, Nat.add_zero]",
         "show ∀ w : U64, wordsValue [w] = w.val from fun w => by simp [wordsValue]]", 1),
        ("checked", "ok_of_spec", 14),
    )
    for before, after, count in replacements:
        if text.count(before) != count:
            raise ValueError(f"Unexpected power table proof shape: {before!r}")
        text = text.replace(before, after)
    (out / "IntegerProjectionDecimalPowerTable.lean").write_text(text)
    sys.exit(0)

groups = {
    "Quantize": (
        "QuantizeExtractedWordProof",
    ),
    "Division": (
        "ExactCombineBody",
        "ExactCombineModular",
        "NormalizeExtractedBridge",
        "ActiveLimbMultiplyActual",
        "ActiveLimbMultiplyValue",
        "ActiveLimbMultiplyOuter",
        "DivisionExtractedWordProof",
    ),
    "Modulo": (
        "ExactCombineBody",
        "ExactCombineModular",
        "ActiveLimbMultiplyActual",
        "ActiveLimbMultiplyValue",
        "ActiveLimbMultiplyOuter",
        "ModuloExtractedWordProof",
        "ModuloRemainingPremiseWitness",
    ),
}

for world in sys.argv[3:] or list(groups):
    modules = groups[world]
    local_root = out / (world + "ExtractedWords")
    local_root.mkdir(parents=True, exist_ok=True)
    if world == "Quantize":
        probe = out / "QuantizeProbe.lean"
        model = probe.read_text()
        registration = "@[discriminant isize]\ninductive quantize.RoundingMode where"
        if model.count(registration) != 1 or re.search(
                r"\b(?:read_discriminant|instDiscriminantRoundingModeIsize)\b", model):
            raise ValueError("Expected one unused quantize rounding mode discriminator")
        probe.write_text(model.replace(registration, "inductive quantize.RoundingMode where"))

        text = (source / "DecimalPowerTable.lean").read_text()
        replacements = (
            ("import LimbDigitsCall\nimport DivisionWordProofs", "import DecimalQuantizationWords", 1),
            ("Feelite.DecimalPowerTable", "Feelite.QuantizePowerTable", 3),
            ("open feelite_decnum (Uint256)", "open feelite_decnum", 1),
            ("open DivisionCorePremises (radix wordsValue)\n"
             "open DivisionProof (checked words_append words_cons words_nil)\nopen LimbDigitsCall",
             "open Feelite.DecimalQuantizationPremises (radix wordsValue)\n"
             "open Feelite.DecimalQuantizationProof (result_witness wordsValue_append)", 1),
            ("words_append", "wordsValue_append", 1),
            ("words_cons, words_nil, Nat.mul_zero, Nat.add_zero]",
             "show ∀ word : U64, wordsValue [word] = word.val from fun word => by simp [wordsValue]]", 1),
            ("checked", "result_witness", 14),
        )
        for before, after, count in replacements:
            if text.count(before) != count:
                raise ValueError(f"Unexpected power table proof shape: {before!r}")
            text = text.replace(before, after)
        destination = local_root / "PowerTable.lean"
        destination.write_text(text)
        print(destination)

        text = (source / "DivisionIncrement.lean").read_text()
        start = text.index("private theorem words_set_balance ")
        end = text.index("theorem increment_correct ", start)
        proof = text[start:end]
        proof = proof.replace(":= checked run", ":= result_witness run")
        destination = local_root / "IncrementSlice.lean"
        destination.write_text(
            "import DecimalQuantizationWords\n\nnamespace Feelite.QuantizeIncrementSlice\n\n"
            "open Aeneas Aeneas.Std Result ControlFlow\n"
            "open Feelite.DecimalQuantizationPremises Feelite.DecimalQuantizationProof feelite_decnum\n\n"
            "@[simp] private theorem words_cons (word : U64) (words : List U64) :\n"
            "    wordsValue (word :: words) = word.val + radix * wordsValue words := rfl\n\n"
            + proof + "end Feelite.QuantizeIncrementSlice\n"
        )
        print(destination)
    for module in modules:
        file = source_path(source, module + ".lean")
        text = file.read_text()
        def imports(m):
            name = m[1]
            if name == "ExactArithmeticProbe":
                name = world + "Probe"
            elif name in modules:
                name = local_root.name + "." + name
            return "import " + name
        text = re.sub(r"^import ([\w.]+)$", imports, text, flags=re.M)
        destination = local_root / file.name
        destination.write_text(text)
        print(destination)
