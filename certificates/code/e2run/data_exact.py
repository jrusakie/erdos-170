# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/data_exact.py -- the data constants of main-06 section 1, recomputed in EXACT rationals from the certified per-box table of L1
(data/l1fin/table_K80.npz; each entry means 'functional >= value' on its box, values are float64 numbers taken exactly).

Nothing is rounded: for every quantity the maximum (minimum for the lower end of a1) over the
12 boxes is kept as an exact Fraction and written as 'p/q' together with its box.  Reads only the table; writes data/e2run/data_exact.json.
usage (from the work directory): python3 code/e2run/data_exact.py > data/e2run/data_exact.log"""
import sys, json, hashlib; sys.path.insert(0, 'code/lib'); import dataio
from fractions import Fraction as Fr

T = 'data/l1fin/table_K80.npz'
OUT = 'data/e2run/data_exact.json'
raw = open(T, 'rb').read(); SHA = hashlib.sha256(raw).hexdigest()
d = dataio.load(T); C = d['claims']; L = d['leaves']; X0 = d['x0']
A0 = Fr('0.6266007736100923862551236322077038'); A0lo, A0hi = A0 - Fr(1, 10 ** 33), A0 + Fr(1, 10 ** 33)   # a* (refaudit-01: error < 8.5e-34)
B_ = Fr('0.160197160517235491630022977709941'); Bhi = B_ + Fr(1, 10 ** 32)                                  # b* (error < 1.6e-33)
F = lambda v: Fr(float(v))

# ---- per-box bounds from the certified functionals ----
def low0(dd, l):
    return max(F(C[c][l]) for c in C if c[0] == 'mu' and c[3] == 1. and c[1] == 0 and c[2] <= dd + 1e-12 and l in C[c])
def up0(dd, l):
    return min(-F(C[c][l]) for c in C if c[0] == 'mu' and c[3] == -1. and c[1] == 0 and c[2] >= dd - 1e-12 and l in C[c])
def upw(u, v, l):
    z = [-F(C[c][l]) for c in C if c[0] == 'mu' and c[3] == -1. and c[1] <= u + 1e-12 and c[2] >= v - 1e-12 and l in C[c]]
    return min(z) if z else None
def upsb(t, l): return min(-F(C[c][l]) for c in C if c[0] == 'sb' and c[3] == -1. and c[2] == 1 and c[1] <= t + 1e-12 and l in C[c])
def m2(dd, l):
    x0 = X0[l]; z = [-F(C[c][l]) for c in C if c[0] == 'p2' and c[5] == -1. and c[1] == 0 and c[2] >= dd - 1e-12 and l in C[c] and abs(c[4] / 2 - x0) < 1e-15]; return min(z)
def m1(dd, l): return min(-F(C[c][l]) for c in C if c[0] == 'p2' and c[3] == 0. and c[4] == -1. and c[5] == 0. and c[2] >= dd - 1e-12)
def steps(x, D, s, l):
    for c in C:
        if c[0] == 'steps' and c[2] == s and c[1][0][1] == x and c[1][1][1] == D: return -F(c[1][1][2]), F(C[c][l])
    return None
def mu0x_up(x, l): return min(c * up0(D, l) - v for D in (.04, .16) for c, v in [steps(x, D, -1., l)])
def mu_between(x1, x2, l):
    best = None
    for D in (.04, .16):
        c2, v2 = steps(x2, D, -1., l); c1, v1 = steps(x1, D, 1., l)
        k = c2 - c1; val = (k * up0(D, l) if k >= 0 else k * low0(D, l)) - v2 - v1; best = val if best is None else min(best, val)
    w = upw(.05, x2, l)
    return min(best, w) if w is not None else best
GRID = (.005, .01, .015, .02, .025, .03, .035, .04, .045, .05)
def tail(s, l):
    a = low0(.05, l); ug = max(u for u in GRID if u <= s + 1e-12); t1 = upw(ug, .16, l) / a
    t2 = 1 - low0(ug, l) / up0(.05, l)
    x0 = Fr(X0[l]); t3 = m2(.05, l) / a / (Fr(s) - x0) ** 2 if Fr(s) > x0 else Fr(1)
    return t1, t2, t3
# ---- per-box rows (exact) ----

rows = {}
for l in L:
    r = {}; a = low0(.05, l); A = up0(.05, l); r['a1lo'] = a; r['a1hi'] = A
    r['V'] = m2(.05, l) / a; r['mom1'] = m1(.05, l); r['mean'] = m1(.05, l) / a
    for s in (.015, .02, .025, .03, .035, .04): r['tail %g' % s] = min(tail(s, l))
    for v in (.16, .18, .2): r['mu[.05,%g]' % v] = upw(.05, v, l)
    for u in (.06, .08, .1, .12, .14): r['mu[%g,.16]' % u] = upw(u, .16, l)
    for t in (.16, .2, .4): r['sb[%g,1]' % t] = upsb(t, l)
    s1 = Fr(18, 100) - Bhi; s2 = Fr(2, 10) - Bhi
    P1 = min(tail(.015, l)[:2] + (m2(.05, l) / a / (s1 - Fr(X0[l])) ** 2,)); P2 = min(tail(.035, l)[:2] + (m2(.05, l) / a / (s2 - Fr(X0[l])) ** 2,))
    X1 = mu_between(.18, .2, l); X2 = mu_between(.2, .22, l)
    r['gamma'] = upw(.05, .18, l) + P1 * X1 + P2 * X2
    r['a1+gamma'] = mu0x_up(.18, l) + P1 * X1 + P2 * X2
    r['e0'] = r['sb[0.16,1]'] / 2 / a; r['e2'] = r['sb[0.2,1]'] / 2 / a
    x0 = Fr(X0[l]); P03 = min(tail(.03, l)[:2] + (m2(.05, l) / a / (Fr(3, 100) - x0) ** 2,)); r['G((0,.02)) mass'] = upw(.05, .16, l) * P03
    r['Chebyshev factor'] = upw(.05, .16, l) / (Fr(3, 100) - r['mean']) ** 2
    rows[l] = r
nm = lambda l: l.split('/')[-1][:-4]
res = dict(table=T, sha256=SHA, boxes=[nm(l) for l in L], a0_used=str(A0), a0_error='1e-33', b_used=str(B_), quantities={})
for key in rows[L[0]]:
    f = min if key == 'a1lo' else max
    lb = f(L, key=lambda l: rows[l][key]); q = rows[lb][key]
    res['quantities'][key] = dict(kind='min over boxes' if f is min else 'max over boxes', box=nm(lb), exact='%d/%d' % (q.numerator, q.denominator), float=float(q))
    print('%-18s %s %-7s = %.16e' % (key, 'min' if f is min else 'max', nm(lb), float(q)))
# alpha = a1 - a0 range from the data (a0 enclosed by +-1e-33), alpha' upper end from the data (the budget box uses 81/128 instead)
alo = min(rows[l]['a1lo'] for l in L) - A0hi; ahi = max(rows[l]['a1hi'] for l in L) - A0lo; aphi = max(rows[l]['a1+gamma'] for l in L) - A0lo
for k, q in (('alpha_lo (a1min - a0hi)', alo), ('alpha_hi (a1max - a0lo)', ahi), ("alpha'_hi data (max(a1+gamma) - a0lo)", aphi)):
    res['quantities'][k] = dict(kind='derived', exact='%d/%d' % (q.numerator, q.denominator), float=float(q)); print('%-40s = %.16e' % (k, float(q)))
json.dump(res, open(OUT, 'w'), indent=1)
print('written', OUT)
