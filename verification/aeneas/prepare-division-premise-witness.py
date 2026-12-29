"""Reuse the word carry and borrow witnesses without importing the exact probe."""
from pathlib import Path
import sys

source, template, destination = map(Path, sys.argv[1:])
text = source.read_text()
start = "private def B : Nat"
stop = "private theorem mulBound"
if text.count(start) != 1 or text.count(stop) != 1:
    raise ValueError("unexpected word arithmetic witness model source")
models = text[text.index(start):text.index(stop, text.index(start))].strip()

out = template.read_text()
if out.count("@MODEL_HELPERS@") != 1:
    raise ValueError("unexpected premise witness template")
destination.write_text(out.replace("@MODEL_HELPERS@", models))
