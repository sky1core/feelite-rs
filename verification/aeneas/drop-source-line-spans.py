# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import sys

SPAN = re.compile(rb", lines [0-9]+:[0-9]+-[0-9]+:[0-9]+")
for name in sys.argv[1:]:
    path = Path(name)
    path.write_bytes(b"\n".join(
        SPAN.sub(b"", line) if line.lstrip().startswith(b"Source: '") else line
        for line in path.read_bytes().split(b"\n")
    ))
