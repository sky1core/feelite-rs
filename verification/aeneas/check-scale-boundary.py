import hashlib
import random
import sys
from pathlib import Path

R = 1 << 64
CAP = 1 << 256

def words(n):
    return [(n >> (64*i)) % R for i in range(4)]

def generate(dst):
    rng = random.Random(0x4475)
    shifts = list(range(81)) + [255, 1 << 63, R-1]
    pairs = set()
    for k in shifts:
        boundary = (CAP-1) // 10**k if k <= 78 else 0
        cs = {0, 1, 2, R-1, R, R+1, R**2-1, R**2, R**2+1, R**3-1, R**3, R**3+1,
              CAP-1, CAP-2, *(boundary+d for d in range(-2,4)),
              *(rng.randrange(CAP) for _ in range(32))}
        pairs.update((k,c) for c in cs if 0 <= c < CAP)
    rows = ["scale\t" + "\t".join(map(str, [k,*words(c)])) for k,c in sorted(pairs)]
    for n in [0,1,2,3,4,5,63,64,127]:
        for edit in ["-", "0", str(R-1), "13"]:
            for pattern in [list(range(n)), [R-1]*n, [rng.randrange(R) for _ in range(n)]]:
                rows.append("first\t" + "\t".join(map(str,[edit,*pattern])))
    dst.write_text("\n".join(rows) + "\n")

def check(src, out):
    fixture = src.read_text().splitlines()
    reply = out.read_text().splitlines()
    if len(fixture) != len(reply):
        raise SystemExit(f"Row count differs: expected {len(fixture)}, got {len(reply)}")
    counts = {"scale":0, "first":0}
    for case, line in zip(fixture, reply):
        if not line.startswith(case + "\t"):
            raise SystemExit(f"Wrong case for reply: {case!r}: {line!r}")
        request, observed = case.split("\t"), line[len(case)+1:].split("\t")
        kind = request[0]
        counts[kind] += 1
        if kind == "scale":
            exp = int(request[1])
            x = sum(int(w) * R**i for i,w in enumerate(request[2:]))
            # For x > 0 and exp >= 78, 10**78 > 2**256. Avoid allocating enormous powers.
            result = x * 10**exp if exp < 78 else 0 if x == 0 else CAP
            fits = result < CAP
            want = [str(int(fits)), *map(str, words(result if fits else 0))]
        else:
            old = request[2:]
            changed = [request[1], *old[1:]] if old and request[1] != "-" else old
            want = ["|", old[0] if old else "-", *changed]
        if observed != want:
            raise SystemExit(f"Wrong result for {case!r}: got {observed!r}, expected {want!r}")
    print(f"scale={counts['scale']} first_mut={counts['first']} mismatches=0")
    print(f"fixture_sha256={hashlib.sha256(src.read_bytes()).hexdigest()}")
    print(f"result_sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")

if sys.argv[1] == "generate":
    generate(Path(sys.argv[2]))
elif sys.argv[1] == "check":
    check(Path(sys.argv[2]),Path(sys.argv[3]))
else:
    raise SystemExit("unknown mode")
