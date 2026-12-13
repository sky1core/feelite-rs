# SPDX-License-Identifier: Apache-2.0
import resource
import subprocess
import sys
import time

start = time.monotonic()
print("START", sys.argv[1], flush=True)
try:
    status = subprocess.call(sys.argv[2:])
except OSError as err:
    print(err, file=sys.stderr)
    status = 127
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
if sys.platform == "darwin":
    rss //= 1024
print(f"RESULT {sys.argv[1]} wall_s={time.monotonic()-start:.3f} "
      f"max_rss_kib={rss} exit={status}", flush=True)
sys.exit(status if status >= 0 else 128 - status)
