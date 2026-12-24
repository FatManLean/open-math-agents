#!/usr/bin/env python3
"""Checker for the chemistry problem chem-chaos-proof-cs9: a certificate of chaos for the system CS9

      x' = x(y - 4),   y' = y(6 - z/5),   z' = 4x + 6y - 2z .

Usage:  python3 -I cs9_chaos.py <certificate.json>          (Python 3.10+, numpy; about 6 minutes on 2 cores)

The certificate is read as data and never run.  The last line printed is one line of JSON with the verdict.
Exit status: 0 accepted, 1 refused, 2 an error of this program.

"accepted" means that the following was proved with interval arithmetic for exactly these coefficients:
  (1) every point of every h-set N_i returns to S = {y = 4, y' > 0}; P is its first return map,
      it is continuous on each N_i, and the return time is at most the printed bound;
  (2) for each entry A[i][j] = 1, N_i covers N_j:
        * no point of P(N_i) lies in {a_j <= x <= b_j} without |z - alpha_j - beta_j x| < delta_j;
        * one of the two edges x = a_i, x = b_i is mapped into {x < a_j}, the other into {x > b_j};
  (3) the h-sets are pairwise disjoint and some A^n has a diagonal entry >= 2 (so spectral radius > 1).
(1)-(3) imply positive topological entropy of the time-one map on a compact invariant set: see README.md here.

Arithmetic: IEEE double precision; every +,-,*,/ is widened outward by one ulp (np.nextafter),
so all intervals contain the exact real results.  Only numpy and the standard library are used.
A comparison involving NaN is False and is therefore always treated as "not verified".
"""
import json, os, re, stat, sys, time
from fractions import Fraction
from multiprocessing import Pool
import numpy as np

np.seterr(all="ignore")
INF, ORDER = np.inf, 9
dn = lambda a: np.nextafter(a, -INF)
up = lambda a: np.nextafter(a, INF)
class Rejected(Exception): pass
def need(cond, msg):
    if not cond: raise Rejected(msg)

# ---------------------------------------------------------------- interval arithmetic (vectorised)
class I:
    __slots__ = ("lo", "hi")
    __array_ufunc__ = None
    def __init__(s, lo, hi=None):
        s.lo = np.asarray(lo, dtype=np.float64)
        s.hi = s.lo if hi is None else np.asarray(hi, dtype=np.float64)
    def __reduce__(s): return I, (s.lo, s.hi)
    def __getitem__(s, k): return I(s.lo[k], s.hi[k])
    def __neg__(s): return I(-s.hi, -s.lo)
    def __add__(s, o): o = as_I(o); return I(dn(s.lo + o.lo), up(s.hi + o.hi))
    def __sub__(s, o): o = as_I(o); return I(dn(s.lo - o.hi), up(s.hi - o.lo))
    def __mul__(s, o):
        o = as_I(o); p, q, r, t = s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi
        return I(dn(np.minimum(np.minimum(p, q), np.minimum(r, t))),
                 up(np.maximum(np.maximum(p, q), np.maximum(r, t))))
    def __truediv__(s, o):
        o = as_I(o); ok = (o.lo > 0) | (o.hi < 0)
        p, q, r, t = s.lo/o.lo, s.lo/o.hi, s.hi/o.lo, s.hi/o.hi
        lo = dn(np.minimum(np.minimum(p, q), np.minimum(r, t)))
        hi = up(np.maximum(np.maximum(p, q), np.maximum(r, t)))
        return I(np.where(ok, lo, np.nan), np.where(ok, hi, np.nan))
    __radd__ = __add__; __rmul__ = __mul__
    def __rsub__(s, o): return as_I(o) - s
    def mag(s): return np.maximum(np.abs(s.lo), np.abs(s.hi))
    def mid(s): return 0.5*s.lo + 0.5*s.hi
def as_I(o): return o if isinstance(o, I) else I(o)
def sym(m): return I(-m, m)                                   # [-m, m]
def hull(a, b): return I(np.minimum(a.lo, b.lo), np.maximum(a.hi, b.hi))
def inside(a, b): return (a.lo > b.lo) & (a.hi < b.hi)        # strict containment
def stack(v, ax): return I(np.stack([a.lo for a in v], ax), np.stack([a.hi for a in v], ax))
def expand(a, ax): return I(np.expand_dims(a.lo, ax), np.expand_dims(a.hi, ax))
def rat(q):                                                   # enclosure of an exact rational
    q = Fraction(q); f = float(q)
    if Fraction(f) == q: return I(f)
    return I(np.nextafter(f, -INF), np.nextafter(f, INF))
def isum(a, ax):                                              # rigorous sum along one axis
    t = np.moveaxis(a.lo, ax, 0), np.moveaxis(a.hi, ax, 0)
    s = I(t[0][0], t[1][0])
    for k in range(1, len(t[0])): s = s + I(t[0][k], t[1][k])
    return s
def matmul(A, B): return isum(expand(A, -1)*expand(B, -3), -2)  # (n,p,q)x(n,q,r)
FIFTH = rat("1/5")
def pexp(t):
    """enclosure of exp at floats |t| <= 2.  p = degree-10 Taylor polynomial at t/8, |t/8| <= 1/4: tail < 7e-15,
    rounding < 1e-14; three squarings multiply the relative error by 8; hence relative error < 1e-12."""
    w = np.where(np.abs(t) <= 2, t, np.nan)*0.125; p = np.ones_like(w)
    for k in range(10, 0, -1): p = p*w/k + 1.0
    p = p*p; p = p*p; p = p*p
    return I(dn(p*(1 - 1e-12)), up(p*(1 + 1e-12)))
def exp(a): return I(pexp(a.lo).lo, pexp(a.hi).hi)
def logdev(q):                                                # |ln q| for q near 1 (|q-1| <= 1/2)
    e = (q - 1.0).mag(); return np.where(e <= 0.5, up(2*e), np.nan)

# ---------------------------------------------------------------- vector field and Taylor series
# integration is done in the coordinates (u,v,z) = (ln x, ln y, z):  u' = y-4, v' = 6-z/5, z' = 4x+6y-2z
def fz(x, y, z): return x*4.0 + y*6.0 - z*2.0
def taylor(x, y, z, order):
    """normalised Taylor coefficients of x, y, z, U = y-4 = u' and V = 6-z/5 = v' along the solution"""
    X, Y, Z, U, V = [x], [y], [z], [y - 4.0], [6.0 - z*FIFTH]
    for k in range(order):
        sx = X[0]*U[k]; sy = Y[0]*V[k]
        for i in range(1, k + 1): sx = sx + X[i]*U[k-i]; sy = sy + Y[i]*V[k-i]
        d = float(k + 1)
        X.append(sx/d); Y.append(sy/d); Z.append(fz(X[k], Y[k], Z[k])/d)
        U.append(Y[-1]); V.append(-(Z[-1]*FIFTH))
    return X, Y, Z, U, V
def uvz(co, order):
    """Taylor coefficients 1..order of (u, v, z)"""
    _, _, Z, U, V = co
    return [[U[k-1]/float(k) for k in range(1, order + 1)], [V[k-1]/float(k) for k in range(1, order + 1)], Z[1:order + 1]]
def taylor_var(co, order):
    """the same for the derivative with respect to the initial (u, v, z); last axis = direction"""
    X, Y, _, U, V = [[expand(a, -1) for a in c] for c in co]
    E = np.eye(3); dX, dY, dZ = [X[0]*E[0]], [Y[0]*E[1]], [I(np.broadcast_to(E[2], X[0].lo.shape[:1] + (3,)))]
    dV = [-(dZ[0]*FIFTH)]
    for k in range(order):
        sx = dX[0]*U[k] + X[0]*dY[k]; sy = dY[0]*V[k] + Y[0]*dV[k]
        for i in range(1, k + 1):
            sx = sx + dX[i]*U[k-i] + X[i]*dY[k-i]; sy = sy + dY[i]*V[k-i] + Y[i]*dV[k-i]
        d = float(k + 1)
        dX.append(sx/d); dY.append(sy/d); dZ.append(fz(dX[k], dY[k], dZ[k])/d); dV.append(-(dZ[-1]*FIFTH))
    return uvz((dX, dY, dZ, dY, dV), order)
def poly(c, h):                                               # c[0] h + c[1] h^2 + ...
    s = c[-1]
    for a in c[-2::-1]: s = s*h + a
    return s*h

def rough(X, T):
    """N such that every solution starting in X stays in N for all times in T (0 in T).  If
       X_x exp(T(B_y-4)), X_y exp(T(6-B_z/5)), X_z + T f_z(B) lie in the interior of B, no solution can leave B."""
    G = lambda B: [X[0]*exp(T*(B[1] - 4.0)), X[1]*exp(T*(6.0 - B[2]*FIFTH)), X[2] + T*fz(*B)]
    N = G(X); good = np.zeros(X[0].lo.shape, bool)
    for _ in range(4):
        B = []
        for a, b in zip(N, X):
            a = hull(a, b); v = 0.1*(a.hi - a.lo) + 1e-12*np.abs(a.hi); B.append(I(a.lo - v, a.hi + v))
        N = G(B); good = inside(N[0], B[0]) & inside(N[1], B[1]) & inside(N[2], B[2]) & (B[0].lo > 0) & (B[1].lo > 0)
        if good.all(): break
    return [I(np.where(good, a.lo, np.nan), np.where(good, a.hi, np.nan)) for a in G(N)], good

# ---------------------------------------------------------------- set = { c * exp(d) : d = A r0 + Q r }
#   meaning x = c0 exp(d0), y = c1 exp(d1), z = c2 + d2;
#   r0 in [-1,1]^2 (coordinates of the initial piece), |r_i| <= r[i]  (all accumulated errors)
def inv3(Q):
    q = [[I(Q[:, i, j]) for j in range(3)] for i in range(3)]
    cof = lambda i, j: (q[(i+1)%3][(j+1)%3]*q[(i+2)%3][(j+2)%3] - q[(i+1)%3][(j+2)%3]*q[(i+2)%3][(j+1)%3])
    C = [[cof(i, j) for j in range(3)] for i in range(3)]
    det = q[0][0]*C[0][0] + q[0][1]*C[0][1] + q[0][2]*C[0][2]
    return stack([stack([C[j][i]/det for j in range(3)], -1) for i in range(3)], -2)
def absum(M, r):                                              # upper bound of sum_j |M_ij| r_j
    m = up(M.mag()*r[:, None, :]); s = m[..., 0]
    for j in range(1, m.shape[-1]): s = up(s + m[..., j])
    return s
def ones2(c): return np.ones((len(c), 2))
def box(st):                                                  # interval hull of the set in (x, y, z)
    c, A, Q, r = st; d = sym(up(absum(I(A), ones2(c)) + absum(I(Q), r)))
    return [I(c[:, 0])*exp(d[:, 0]), I(c[:, 1])*exp(d[:, 1]), I(c[:, 2]) + d[:, 2]]
def meanvalue(val, grad, st):                                 # val + grad.d over the set
    c, A, Q, r = st; G = stack(grad, -1); G = I(G.lo[:, None, :], G.hi[:, None, :])
    return val + sym(up(absum(matmul(G, I(A)), ones2(c)) + absum(matmul(G, I(Q)), r))[:, 0])

def step(st, X, Yr, h):
    c, A, Q, r = st; H = I(h); p = [I(c[:, i]) for i in range(3)]
    F = uvz(taylor(*p, ORDER), ORDER); R = uvz(taylor(*Yr, ORDER + 1), ORDER + 1); hp = H
    for _ in range(ORDER): hp = hp*H
    P = [poly(F[i], H) + R[i][-1]*hp for i in range(3)]       # increments of (u,v,z) at the centre + local error
    P = [p[0]*exp(P[0]), p[1]*exp(P[1]), p[2] + P[2]]
    c1 = np.stack([a.mid() for a in P], -1)
    dev = np.stack([logdev(P[0]/c1[:, 0]), logdev(P[1]/c1[:, 1]), (P[2] - c1[:, 2]).mag()], -1)
    D = taylor_var(taylor(*X, ORDER), ORDER)
    M = stack([poly(d, expand(H, -1)) for d in D], -2) + np.eye(3)
    MA, MQ = matmul(M, I(A)), matmul(M, I(Q))
    A1 = MA.mid(); e = up(absum(MA - A1, ones2(c)) + dev)
    B = MQ.mid()*(r[:, None, :] + 1e-30)
    o = np.argsort(-np.sqrt((B**2).sum(1)), axis=1)
    B = np.take_along_axis(B, o[:, None, :], 2); B = np.where(np.isfinite(B), B, 0.0)
    Q1 = np.linalg.qr(B)[0]                                   # any float matrix is allowed; inverted rigorously
    Qi = inv3(Q1); r1 = up(absum(matmul(Qi, MQ), r) + absum(Qi, e))
    return c1, A1, Q1, r1

# ---------------------------------------------------------------- first return map on a list of pieces
def initial(N, x0, x1, t0, t1):
    """piece {x0<=x<=x1, t0<=t<=t1} of N, z = alpha + beta x + t delta;  x = xm exp(rx*xi), |xi|<=1"""
    n = len(x0); xm = np.clip(np.sqrt(x0*x1), x0, x1); rx = np.maximum(np.log(x1/xm), np.log(xm/x0)) + 1e-11
    E = pexp(rx)*xm, pexp(-rx)*xm
    need((E[0].lo >= x1).all() and (E[1].hi <= x0).all(), "initial piece not covered")
    tm = 0.5*t0 + 0.5*t1; tr = np.maximum(up(t1 - tm), up(tm - t0))
    al, be, de = N["alpha"], N["beta"], N["delta"]
    zc = al + be*xm + de*tm; c = np.stack([xm, np.full(n, 4.0), zc.mid()], -1)
    A = np.zeros((n, 3, 2)); e = np.zeros((n, 3))
    a1 = be*I(E[1].lo, E[0].hi)*rx; a2 = de*tr                # dz/dxi (mean value theorem), dz/dtheta
    A[:, 0, 0], A[:, 2, 0], A[:, 2, 1] = rx, a1.mid(), a2.mid()
    e[:, 2] = up(up((a1 - A[:, 2, 0]).mag() + (a2 - A[:, 2, 1]).mag()) + (zc - c[:, 2]).mag())
    return c, A, np.broadcast_to(np.eye(3), (n, 3, 3)).copy(), e

START, ABOVE, DOWN, BELOW, UP = range(5)
def returns(N, pieces, targets, hfac=0.30, hmax=0.05, maxstep=1500):
    """returns ok, x-range of P, [strip coordinate w_j for each target], time bound"""
    n = len(pieces[0]); st = initial(N, *pieces); ids = np.arange(n)
    ph = np.zeros(n, int); T = np.zeros(n); ok = np.zeros(n, bool); tau = np.full(n, np.nan)
    qx = [np.full(n, np.nan), np.full(n, np.nan)]; W = [[np.full(n, np.nan), np.full(n, np.nan)] for _ in targets]
    for _ in range(maxstep):
        if len(ids) == 0: break
        X = box(st); c = st[0]
        rate = np.maximum(np.maximum(np.abs(X[1].hi - 4), np.abs(6 - X[2].hi/5)), np.maximum(np.abs(6 - X[2].lo/5), 4.0))
        h = np.minimum(hmax, hfac/rate*2.0)
        v = 6 - c[:, 2]/5; dt = np.where((ph >= BELOW) & (v > 0), np.log(4.0/c[:, 1])/np.where(v > 0, v, 1), INF)
        # (dt is only a guess of the time to y=4, refined with the drift of z)
        zd = 4*c[:, 0] + 6*c[:, 1] - 2*c[:, 2]; dt = np.where(np.isfinite(dt), np.log(4.0/c[:, 1])/np.maximum(v - 0.1*zd*np.clip(dt, 0, .05), .05), INF)
        last = dt <= h; h = np.where(last, np.maximum(dt, 1e-6), h)
        Yr, good = rough(X, I(np.zeros_like(h), h))
        for _ in range(4):                                    # shorten steps whose enclosure failed
            if good.all(): break
            h = np.where(good, h, 0.5*h); last = last & good
            Yr, good = rough(X, I(np.zeros_like(h), h))
        new = step(st, X, Yr, h); X1 = box(new)
        X1 = [I(np.maximum(a.lo, b.lo), np.minimum(a.hi, b.hi)) for a, b in zip(X1, Yr)]
        dv = 6.0 - Yr[2]*FIFTH; inc, dec = dv.lo > 0, dv.hi < 0      # sign of y'
        p1 = np.full(len(ids), -1)
        p1[(ph == START) & inc] = ABOVE                       # y leaves 4 upwards
        a = ph == ABOVE; p1[a & (Yr[1].lo > 4)] = ABOVE
        d = (a & ~(Yr[1].lo > 4) & dec) | ((ph == DOWN) & dec) # y strictly decreasing while y=4 is possible
        p1[d] = DOWN; p1[d & (X1[1].hi < 4)] = BELOW
        b = ph == BELOW; p1[b & (Yr[1].hi < 4)] = BELOW
        p1[(b & ~(Yr[1].hi < 4) & inc) | ((ph == UP) & inc)] = UP  # strictly increasing until the return
        T = up(T + h); p1[~good] = -1
        fin = last & ((p1 == UP) | (p1 == BELOW))
        if fin.any():
            sf = tuple(a[fin] for a in new); Xg = box(sf); Xf = [a[fin] for a in X1]; k = ids[fin]
            gap = (Xf[1] - 4.0).mag(); eta = 1.5*gap/np.abs((Xf[1]*(6.0 - Xf[2]*FIFTH)).lo) + 1e-12
            G, g2 = rough(Xf, sym(eta)); gy = G[1]*(6.0 - G[2]*FIFTH)
            g2 &= (gy.lo > 0) & (dn(gy.lo*eta) > gap)         # y=4 is hit exactly once, at a time |sigma|<=eta
            x = Xf[0]*exp(sym(eta)*(G[1] - 4.0)); rho = fz(*G)/gy; r0 = rho.mid()
            dev = (4.0 - Xf[1])*(rho - r0); cf = [I(sf[0][:, i]) for i in range(3)]
            qx[0][k], qx[1][k] = x.lo, x.hi                   # z(sigma) = z + (4-y) rho,  rho in f_z/f_y
            for j, M in enumerate(targets):                   # w = z - alpha - beta x at the return
                be = M["beta"]; val = cf[2] + (4.0 - cf[1])*r0 - be*cf[0] - M["alpha"]
                w = meanvalue(val, [-(be*Xg[0]), -(Xg[1]*r0), I(np.ones(len(r0)))], sf) + dev - be*(sym(eta)*G[0]*(G[1] - 4.0))
                W[j][0][k], W[j][1][k] = w.lo, w.hi
            ok[k] = g2; tau[k] = up(T[fin] + eta)
        keep = (p1 >= 0) & ~fin
        st = tuple(a[keep] for a in new); ids, ph, T = ids[keep], p1[keep], T[keep]
    return ok, I(*qx), [I(*w) for w in W], tau

# ---------------------------------------------------------------- the certificate
def edge(job):
    """image of the edge x = e of N under P: how many pieces, exit side for each target, time bound"""
    N, e, tg = job; t = np.linspace(-1, 1, 65); todo = (t[:-1], t[1:]); cnt, tmax = 0, 0.0
    sides = [set() for _ in tg]
    while len(todo[0]):
        cnt += len(todo[0]); u = np.ones(len(todo[0]))
        ok, x, _, tau = returns(N, (u*float(e.lo), u*float(e.hi), *todo), [])
        good = ok.copy()
        for M in tg: good &= (x.hi < M["a"].lo) | (x.lo > M["b"].hi)
        for s, M in zip(sides, tg):
            need(not (ok & (x.lo > M["a"].hi) & (x.hi < M["b"].lo)).any(), "part of an edge is mapped between the target edges")
            if (x.hi[good] < M["a"].lo).any(): s.add("left")
            if (x.lo[good] > M["b"].hi).any(): s.add("right")
        if good.any(): tmax = max(tmax, tau[good].max())
        a, b = todo[0][~good], todo[1][~good]; mid = 0.5*(a + b)
        need(len(a) == 0 or (b - a).min() > 1e-4, "an edge could not be verified")
        todo = (np.concatenate([a, mid]), np.concatenate([mid, b]))
    return cnt, sides, tmax

def interior(job):
    """strip condition for a list of pieces of N, subdividing (x and t halved) where necessary"""
    N, todo, tg = job; cnt, tmax = 0, 0.0
    while len(todo[0]):
        cnt += len(todo[0]); ok, x, w, tau = returns(N, todo, tg); good = ok.copy()
        for M, v in zip(tg, w):
            good &= (x.hi < M["a"].lo) | (x.lo > M["b"].hi) | (v.mag() < M["delta"].lo)
            need(not (ok & (x.lo > M["a"].hi) & (x.hi < M["b"].lo) & ((v.lo > M["delta"].hi) | (v.hi < -M["delta"].hi))).any(),
                 "part of an h-set is mapped across the top or bottom edge of a target")
        if good.any(): tmax = max(tmax, tau[good].max())
        x0, x1, s0, s1 = [a[~good] for a in todo]; xm, sm = np.sqrt(x0*x1), 0.5*(s0 + s1)
        need(len(x0) == 0 or ((x1/x0).min() > 1 + 1e-5 and (s1 - s0).min() > 1e-5), "an interior piece could not be verified")
        todo = [np.concatenate(p) for p in ([x0, xm, x0, xm], [xm, x1, xm, x1], [s0, s0, sm, sm], [sm, sm, s1, s1])]
    return cnt, tmax

KEYS = {"section", "h_sets", "transition_matrix", "grid"}
NOTES = {"system", "coordinates_on_section", "h_set_convention"}   # free text, ignored
def rational(v):
    need(isinstance(v, str) and re.fullmatch(r"-?[0-9]{1,15}(/[1-9][0-9]{0,14})?", v) is not None, "a number is not a rational 'p' or 'p/q' of at most 15 digits")
    return Fraction(v)
def unique(pairs):
    need(len({k for k, _ in pairs}) == len(pairs), "a key appears twice"); return dict(pairs)
def read(path):
    """strict parser: section, h-sets (exact rationals), transition matrix, initial subdivision (a hint)"""
    st = os.lstat(path); need(stat.S_ISREG(st.st_mode) and st.st_size <= 65536, "not a regular file of at most 64 KiB")
    try: C = json.loads(open(path, "rb").read().decode("ascii"), object_pairs_hook=unique)
    except (ValueError, RecursionError): raise Rejected("not an ASCII JSON file") from None
    need(isinstance(C, dict) and KEYS - {"grid"} <= set(C) <= KEYS | NOTES, "missing or unknown keys")
    need(C["section"] == {"coordinate": "y", "value": "4", "crossing": "increasing"}, "the section must be y = 4, crossed with y increasing")
    H, A = C["h_sets"], C["transition_matrix"]; names = ("a", "b", "alpha", "beta", "delta")
    need(isinstance(H, list) and 1 <= len(H) <= 8 and all(isinstance(N, dict) and set(names) <= set(N) <= {"name", *names} for N in H), "h_sets: 1 to 8 objects with a, b, alpha, beta, delta")
    m = len(H); need(isinstance(A, list) and len(A) == m and all(isinstance(r, list) and len(r) == m and all(type(v) is int and v in (0, 1) for v in r) for r in A), "transition_matrix must be a square 0-1 matrix")
    grid = C.get("grid", [[256, 256]]*m)
    need(isinstance(grid, list) and len(grid) == m and all(isinstance(g, list) and len(g) == 2 and all(type(v) is int and 1 <= v <= 1000 for v in g) for g in grid), "grid: two integers from 1 to 1000 per h-set")
    return [{k: rational(N[k]) for k in names} for N in H], A, grid

def main(path):
    t0 = time.time(); tmax = 0.0; Nq, A, grid = read(path); m = len(Nq)
    for N in Nq:                                              # exact rational arithmetic
        zs = [N["alpha"] + N["beta"]*x + s*N["delta"] for x in (N["a"], N["b"]) for s in (-1, 1)]
        need(0 < N["a"] < N["b"] and N["delta"] > 0 and 0 < min(zs) and max(zs) < 30, "an h-set is empty or leaves {x>0, 0<z<30}")
    srt = sorted(Nq, key=lambda N: N["a"])
    need(all(srt[i]["b"] < srt[i+1]["a"] for i in range(m - 1)), "h-sets must have disjoint x-ranges")
    print("h-sets valid, pairwise disjoint, contained in {x>0, y=4, 0<z<30} (where y'>0)", flush=True)
    NI = [{k: rat(v) for k, v in N.items()} for N in Nq]
    with Pool() as pool:
        for i, N in enumerate(NI):
            J = [j for j in range(m) if A[i][j]]; tg = [NI[j] for j in J]
            L, R = pool.map(edge, [(N, N["a"], tg), (N, N["b"], tg)]); tmax = max(tmax, L[2], R[2])
            for j, l, r in zip(J, L[1], R[1]):
                need(len(l) == 1 and len(r) == 1 and l != r, f"edges of N{i} do not exit N{j} on opposite sides")
                print(f"P(edge x=a of N{i}) is {l.copy().pop()} of N{j}; P(edge x=b of N{i}) is {r.copy().pop()} of N{j}", flush=True)
            nx, nt = grid[i]                                  # initial subdivision, only a hint
            lo, hi = float(N["a"].lo), float(N["b"].hi)
            g = lo*(hi/lo)**(np.arange(nx + 1)/nx); g[0], g[-1] = lo, hi; t = np.linspace(-1, 1, nt + 1)
            need((np.diff(g) > 0).all() and (np.diff(t) > 0).all() and t[0] == -1 and t[-1] == 1, "bad grid")
            gi, ti = [a.ravel() for a in np.meshgrid(np.arange(nx), np.arange(nt), indexing="ij")]
            P = [g[gi], g[gi + 1], t[ti], t[ti + 1]]; n = len(gi); B = 1600; cnt = 0
            jobs = [(N, [a[k:k + B] for a in P], tg) for k in range(0, n, B)]
            for q, (c, tm) in enumerate(pool.imap_unordered(interior, jobs), 1):
                cnt += c; tmax = max(tmax, tm)
                if q % 10 == 0: print(f"   N{i} interior: {q}/{len(jobs)} blocks verified, {time.time()-t0:.0f} s", flush=True)
            for j in J: print(f"N{i} covers N{j}   ({cnt} interior and {L[0] + R[0]} edge pieces integrated)", flush=True)
    B = [r[:] for r in A]; n = 1                              # exact integer arithmetic
    while max(B[i][i] for i in range(m)) < 2:
        B = [[sum(B[i][k]*A[k][j] for k in range(m)) for j in range(m)] for i in range(m)]; n += 1
        need(n <= 4*m*m, "spectral radius is not > 1")
    print(f"A^{n} has a diagonal entry >= 2, so the spectral radius of A is >= 2^(1/{n}) > 1")
    print(f"all return times <= {tmax:.6f}; topological entropy of the time-one map >= (ln 2)/({n}*{tmax:.6f}) > {0.6931/n/tmax*0.999:.4f}")
    return {"return_time_bound": round(tmax + 1e-6, 6), "power": n, "seconds": round(time.time() - t0)}

def verdict(argv):
    out = {"problem": "chem-chaos-proof-cs9", "verdict": "refused", "checker": "cs9_chaos", "checker_version": "1"}; code = 1
    try:
        if len(argv) != 2: raise OSError("usage: cs9_chaos.py <certificate.json>")
        out |= {"verdict": "accepted", **main(argv[1])}; code = 0
    except Rejected as err: out["reason"] = str(err)
    except Exception as err: out |= {"verdict": "error", "reason": f"{type(err).__name__}: {err}"}; code = 2
    print(json.dumps(out)); return code

if __name__ == "__main__": sys.exit(verdict(sys.argv))
