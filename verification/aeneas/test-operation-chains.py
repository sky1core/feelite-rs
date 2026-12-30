# SPDX-License-Identifier: Apache-2.0
from hashlib import sha256
from pathlib import Path
import runpy
import unittest


here = Path(__file__).resolve().parent
module = runpy.run_path(str(here / "check-operation-chains.py"))
check, check_composition_inputs = module["check"], module["check_composition_inputs"]
status = (here / "operation-chain-status.tsv").read_text()
script = (here / "check-lean.sh").read_text()
runner = (here / "lean-checks.py").read_text()
mapping = (here / "operation-chains.tsv").read_text()


class OperationEvidence(unittest.TestCase):
    def test_checked_status_must_match_evidence(self):
        changed = status.replace("checked: `Number::compare`", "checked: `Other::compare`", 1)
        self.assertNotEqual(status, changed)
        with self.assertRaisesRegex(ValueError, "Kernel: expected evidence"):
            check(changed, mapping, script, runner)

    def test_tables_keep_trusted_bindings(self):
        trusted = runpy.run_path(str(here / "check-trusted-paths.py"))
        lines = trusted["table"]()
        rows = module["table"]((here / "trusted-library-contracts.tsv").read_text(),
                               "trusted-library-contracts.tsv", ["Function", "Trusted behavior"])
        self.assertTrue(all(text in rows for _, kind, text in lines.values() if kind == "row"))
        opened = module["table"]((here / "open-library-premises.tsv").read_text(),
                                 "open-library-premises.tsv", ["Rust path", "Documented behavior"])
        self.assertEqual({path.strip("`") for path in opened},
                         {path for path, (_, kind, _) in lines.items() if kind == "open"})

    def test_arithmetic_requires_basic_even_after_repinning(self):
        root = "ProgramExact:Feelite.ProgramProof.basic"
        self.assertEqual(mapping.count(root), 1)
        for replacement in ("", "ProgramExact:Feelite.ProgramProof.context",
                            "ProgramExact:Feelite.ProgramProof.fresh",
                            "integer-projection-final:Feelite.IntegerProjectionProofs.integerParity_holds"):
            with self.subTest(replacement=replacement):
                changed = mapping.replace(root, replacement)
                pinned = script.replace(sha256(mapping.encode()).hexdigest(),
                                        sha256(changed.encode()).hexdigest())
                with self.assertRaisesRegex(ValueError, "Dispatch: (export registration|duplicate theorem)"):
                    check(status, changed, pinned, runner)

    def test_composition_inputs_are_pinned_and_registered(self):
        files = {f"composition/{path.name}" for path in (here / "composition").iterdir()}
        check_composition_inputs(script, files)
        lines = script.splitlines(keepends=True)
        for name in ("composition/ProgramExact.json", "AxiomsProgramExact.txt"):
            with self.subTest(unpinned=name):
                kept = [line for line in lines if not line.endswith(f" {name} \\\n")]
                self.assertEqual(len(kept), len(lines) - 1)
                with self.assertRaisesRegex(ValueError, f"without a hash line.*'{name}'"):
                    check_composition_inputs("".join(kept), files)
        with self.assertRaisesRegex(ValueError, "extra .*'composition/Unregistered.json'"):
            check_composition_inputs(script, files | {"composition/Unregistered.json"})


if __name__ == "__main__":
    unittest.main()
