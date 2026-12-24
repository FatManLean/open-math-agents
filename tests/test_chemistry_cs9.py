#!/usr/bin/env python3
"""Tests of tools/chemistry/cs9_chaos.py: the arithmetic, enclosures against a plain Runge-Kutta integration, malformed
files and false certificates. No network. Needs numpy. Run: python3 -I tests/test_chemistry_cs9.py [--full]
(--full also checks the whole certificate in evidence/, about 6 minutes on 2 cores)."""
import json
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, "..", "tools", "chemistry", "cs9_chaos.py")
CERT = os.path.join(HERE, "..", "evidence", "chemistry", "chem-chaos-proof-cs9", "FatManLean-1", "answer.json")
sys.path.insert(0, os.path.dirname(TOOL))
import numpy as np  # noqa: E402
import cs9_chaos as C  # noqa: E402

FAIL = 0


def ok(cond, name):
    global FAIL
    print(("ok   " if cond else "FAIL ") + name, flush=True)
    FAIL += not cond


def run(text):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        f.write(text)
    try:
        r = subprocess.run([sys.executable, "-I", TOOL, f.name], capture_output=True, text=True)
        return r.returncode, json.loads(r.stdout.strip().splitlines()[-1])
    finally:
        os.unlink(f.name)


def changed(edit):
    c = json.load(open(CERT, encoding="ascii"))
    edit(c)
    return json.dumps(c)


# arithmetic: intervals contain the exact rational results
rng = random.Random(1)
good = True
for _ in range(2000):
    a, b = (rng.choice([-1, 1]) * rng.random() * 10.0 ** rng.randint(-8, 8) for _ in range(2))
    for op in ("__add__", "__sub__", "__mul__", "__truediv__"):
        r = getattr(C.I(a), op)(C.I(b))
        good &= F(float(r.lo)) < getattr(F(a), op)(F(b)) < F(float(r.hi))
ok(good, "interval + - * / contain the exact results")


def exp_exact(t):   # partial sum and tail bound in exact rationals
    t = F(t)
    s = term = F(1)
    for k in range(1, 40):
        term = term * t / k
        s += term
    return s - F(1, 10 ** 20), s + F(1, 10 ** 20)


ts = [rng.uniform(-2, 2) for _ in range(200)] + [0.0, 2.0, -2.0]
e = C.pexp(np.array(ts))
ok(all(F(float(e.lo[i])) < exp_exact(t)[0] and exp_exact(t)[1] < F(float(e.hi[i])) for i, t in enumerate(ts)), "exp is enclosed")
ok(np.isnan(C.pexp(np.array([2.5])).lo[0]), "exp outside its range is undefined, never wrong")


# enclosures of the return map against RK4 with a small step
def rk4(x, z, h=5e-4):
    f = lambda s: np.array([s[0]*(s[1] - 4), s[1]*(6 - s[2]/5), 4*s[0] + 6*s[1] - 2*s[2]])
    def st(s, h):
        k1 = f(s); k2 = f(s + h/2*k1); k3 = f(s + h/2*k2); k4 = f(s + h*k3)
        return s + h/6*(k1 + 2*k2 + 2*k3 + k4)
    s, below = np.array([x, 4.0, z]), False
    while True:
        p, s = s, st(s, h)
        below |= s[1] < 4
        if below and s[1] >= 4:
            lo, hi = 0.0, h
            for _ in range(50):
                m = (lo + hi)/2
                lo, hi = (m, hi) if st(p, m)[1] < 4 else (lo, m)
            return st(p, hi)[[0, 2]]


Nq, A, _ = C.read(CERT)
NI = [{k: C.rat(v) for k, v in N.items()} for N in Nq]
good, returned = True, True
for N in NI:
    lo, hi = float(N["a"].lo), float(N["b"].hi)
    g, t = lo*(hi/lo)**(np.arange(513)/512), np.linspace(-1, 1, 641)
    i, j = np.array([rng.randrange(512) for _ in range(6)]), np.array([rng.randrange(640) for _ in range(6)])
    done, x, w, tau = C.returns(N, [g[i], g[i + 1], t[j], t[j + 1]], NI)
    returned &= bool(done.all())
    for k in range(6):
        X, T = rng.uniform(g[i[k]], g[i[k] + 1]), rng.uniform(t[j[k]], t[j[k] + 1])
        q = rk4(X, float(N["alpha"].mid() + N["beta"].mid()*X + N["delta"].mid()*T))
        good &= x.lo[k]*(1 - 1e-8) <= q[0] <= x.hi[k]*(1 + 1e-8)
        for M, v in zip(NI, w):
            u = q[1] - float(M["alpha"].mid()) - float(M["beta"].mid())*q[0]
            good &= v.lo[k] - 1e-7 <= u <= v.hi[k] + 1e-7
ok(returned, "random pieces of both boxes return")
ok(good, "enclosures contain the numerically integrated points")

# malformed files
for text, name in (
    ("{", "not JSON"), ("[]", "not an object"), ('{"section": 1, "section": 1}', "a key twice"),
    (changed(lambda c: c.pop("section")), "no section"), (changed(lambda c: c.update(extra=1)), "unknown key"),
    (changed(lambda c: c["section"].update(value="5")), "another section"),
    (changed(lambda c: c["h_sets"][0].update(a=0.000125)), "a float"), (changed(lambda c: c["h_sets"][0].update(a="1e-4")), "an exponent"),
    (changed(lambda c: c["h_sets"][0].update(a="1/0")), "a zero denominator"), (changed(lambda c: c["h_sets"][0].update(b="1/9000")), "an empty box"),
    (changed(lambda c: c["h_sets"][1].update(delta="9")), "a box that leaves the section"), (changed(lambda c: c["h_sets"][1].update(a="1/25")), "overlapping boxes"),
    (changed(lambda c: c.update(transition_matrix=[[1, 1]])), "a matrix that is not square"), (changed(lambda c: c.update(transition_matrix=[[2, 1], [1, 0]])), "an entry that is not 0 or 1"),
    (changed(lambda c: c.update(grid=[[10 ** 9, 1], [1, 1]])), "a huge grid"), (" " * 70000, "a file above the size limit"),
):
    code, v = run(text)
    ok(code == 1 and v["verdict"] == "refused" and v["reason"], f"refused: {name} ({v.get('reason')})")
code, v = run(changed(lambda c: c["h_sets"][0].update(b="1/100")))
ok(code == 1 and "between the target edges" in v["reason"], "refused: a right edge that does not leave the boxes")
code, v = run(changed(lambda c: c["h_sets"][0].update(delta="1")))
ok(code == 1 and "top or bottom" in v["reason"], "refused: a box that is too thin")

if "--full" in sys.argv:
    code, v = run(open(CERT, encoding="ascii").read())
    ok(code == 0 and v["verdict"] == "accepted", f"accepted: the certificate in evidence/ ({v})")
print("FAILED" if FAIL else "all passed")
sys.exit(bool(FAIL))
