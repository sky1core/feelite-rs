from proof_sources import source_path
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parent
model = source_path(source, "RoundedPowerDriverCallees.lean")
proof = source / "RoundedPowerStageBoundArithmetic.lean"
lean = str(Path(sys.argv[1]).resolve())
lean_path = os.environ["LEAN_PATH"]
original = model.read_text()
mutations = {
    "ignore_digit_width": ("ok (i8, width)", "ok (i8, i2)"),
    "ignore_precision": ("ok (i8, width)", "ok (i8, i5)"),
    "ignore_exponent": ("let i5 ← i3 * i4", "let i5 ← i3 * 1#u128"),
    "include_trailing_zeros": (
        "let i3 ← lift (UScalar.cast .U128 digits)",
        "let untrimmed ← 78#usize - r.start\n  let i3 ← lift (UScalar.cast .U128 untrimmed)",
    ),
    "no_progress": ("ok (i8, width)", "ok (0#usize, width)"),
}


def run(working, module, paths, build=False):
    command = [lean]
    if build:
        command += ["-o", module + ".olean"]
    command += [module + ".lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    return subprocess.run(command, cwd=working, env=env, capture_output=True, text=True)


def output(result):
    return result.stdout + result.stderr


def require_clean(result):
    log = output(result)
    if result.returncode != 0 or re.search(r"error:|warning:|sorryAx", log):
        raise RuntimeError(log)


with TemporaryDirectory(prefix="stage-bound-check-") as tmp:
    base = Path(tmp)
    for name, change in [("control", None), *mutations.items()]:
        view = source_path(base, name)
        view.mkdir()
        changed = original
        if change is not None:
            old, new = change
            if changed.count(old) != 1:
                raise ValueError(f"unexpected target for {name}")
            changed = changed.replace(old, new, 1)
        (view / model.name).write_text(changed)
        (view / proof.name).write_bytes(proof.read_bytes())
        paths = [view, lean_path]
        require_clean(run(view, model.stem, paths, build=True))
        result = run(view, proof.stem, paths)
        if change is None:
            require_clean(result)
            print("control: unchanged extraction and proof accepted", flush=True)
        else:
            hits = re.findall(r"^RoundedPowerStageBoundArithmetic\.lean:\d+:\d+: error(?:\([^)]*\))?:.*$", output(result), re.M)
            if result.returncode == 0 or not hits:
                raise RuntimeError(f"{name} did not yield proof rejection:\n{output(result)}")
            print(f"{name}: {hits[0]}", flush=True)
