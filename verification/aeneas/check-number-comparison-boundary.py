import hashlib
import random
import sys
from pathlib import Path

R = 1 << 64
CAP = 1 << 256
MIN, MAX = -(1 << 63), (1 << 63) - 1

def encode(x, domain):
    c,e,n = x
    return [*((c >> (64*i)) % R for i in range(4)), e, n, domain]

def generate(dst):
    rng = random.Random(0x44753)
    values = sorted({(c,e,n) for c,e in [
        (0,MIN),(0,0),(0,MAX),(1,MIN),(1,MAX),(CAP-1,MIN),(CAP-1,0),
        (1,77),(2,77),(1,78),(10,MIN),(1,MIN+1),(1,0),(10,-1),
        (R-1,0),(R,0),(R+1,0),(R**3-1,0),(R**3,0),(R**3+1,0)
    ] for n in [0,1]})
    cases = {(a,b) for a in values for b in values}
    for exp in range(81):
        base = min(CAP-1, (CAP-1)//10**exp)
        for c in sorted({0,1,2,base,max(0,base-1),min(CAP-1,base+1)}):
            for n in [0,1]:
                a,b = (c,exp,n), (CAP-1,0,n)
                cases.update({(a,b),(b,a)})
    for _ in range(650):
        a = rng.randrange(CAP), rng.randint(MIN,MAX), rng.randrange(2)
        b = rng.randrange(CAP), rng.choice([a[1],a[1]-1,a[1]+1,0,MIN,MAX]), rng.randrange(2)
        cases.add((a,b))
    rows = ["\t".join(map(str,encode(a,i)+encode(b,j))) for a,b in sorted(cases)
            for i in range(4) for j in range(4)]
    dst.write_text("\n".join(rows) + "\n")

def sign(n):
    return (n > 0) - (n < 0)

def decode(xs):
    c = sum(w * R**i for i,w in enumerate(xs[:4]))
    return c,xs[4],xs[5],xs[6]

def expected(x,y):
    cx, ex, nx, _ = x
    cy, ey, ny, _ = y
    sx = 0 if not cx else -1 if nx else 1
    sy = 0 if not cy else -1 if ny else 1
    if sx != sy:
        return sign(sx-sy)
    if sx == 0:
        return 0
    xs, ys = str(cx), str(cy)
    dx, dy = len(xs)+ex, len(ys)+ey
    if dx != dy:
        return sx * sign(dx-dy)
    width = max(len(xs),len(ys))
    xn, yn = int(xs.ljust(width,"0")), int(ys.ljust(width,"0"))
    return sx * sign(xn-yn)

def check(src,out):
    cases,replies = src.read_text().splitlines(),out.read_text().splitlines()
    if len(cases) != len(replies):
        raise SystemExit(f"Row count differs: expected {len(cases)}, got {len(replies)}")
    counts = [[0]*4 for _ in range(4)]
    for case,reply in zip(cases,replies):
        if not reply.startswith(case + "\t"):
            raise SystemExit(f"Wrong case for reply: {case!r}: {reply!r}")
        raw = list(map(int,case.split()))
        x,y = decode(raw[:7]),decode(raw[7:])
        opt = expected(x,y)
        if list(map(int, reply[len(case)+1:].split())) != [opt, opt]:
            raise SystemExit(f"Wrong comparison for {case!r}: {reply!r}, expected {opt} twice")
        counts[x[3]][y[3]] += 1
    if len({n for row in counts for n in row}) != 1:
        raise SystemExit(f"Cached-domain pair counts differ: {counts}")
    print(f"Number.compare={len(cases)} fixed_parts_order={len(cases)} domain_pairs=16 cases_per_pair={counts[0][0]} mismatches=0")
    print(f"fixture_sha256={hashlib.sha256(src.read_bytes()).hexdigest()}")
    print(f"result_sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")

if sys.argv[1]=="generate":
    generate(Path(sys.argv[2]))
elif sys.argv[1]=="check":
    check(Path(sys.argv[2]),Path(sys.argv[3]))
else:
    raise SystemExit("unknown mode")
