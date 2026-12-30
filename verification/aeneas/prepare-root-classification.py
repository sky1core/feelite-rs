# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

source, output = map(Path, sys.argv[1:])
folder = output / "RootReference"
folder.mkdir(parents=True, exist_ok=True)
modules = ("RestatementView", "OrderRestatementView", "PublicClassificationSpec", "PublicClassificationSpecIndependent",
           "PublicClassificationPremises", "BoundaryCallerPremises", "NumberStorageSpec", "NumberStorageProof",
           "PublicClassificationFinalStatementTypes", "PublicClassificationDigits", "PublicClassificationSpecEquivalence", "PublicClassificationProof",
           "DecimalClassification", "DecimalStoredNumber")
for module in modules:
    name = module + ".lean"
    body = source_path(source, name).read_text()
    body = body.replace("import NumberDomainProbe\n", "import NormalizeReference.NumberDomainProbe\n")
    body = body.replace("import NumberProbe\n", "import NormalizeReference.NumberDomainProbe\n")
    for dependency in modules:
        body = body.replace(f"import {dependency}\n", f"import RootReference.{dependency}\n")
        body = body.replace(f" from {dependency}\n", f" from RootReference.{dependency}\n")
    (folder / name).write_text(body)
(folder / "NumberParts.lean").write_text("import NumberParts\n")
print(" ".join("RootReference/" + name for name in (*modules, "NumberParts")))
