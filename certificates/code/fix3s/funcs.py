# Erdos Problem 170, certificate package.  Piece fix3s: Section 9 and Appendix H; verify.py group(s): gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3s/funcs.py -- the V = 0 parts of n(x) and C(t) as exact piecewise polynomials, their ranges on the grid cells, and every
scalar constant of the perturbation bounds.  Conventions:
  * all balls stored EXACTLY (svbase.ser) in data/fix3s/funcs.json;
  * the last gap cell is [.16, b~ + EBQ] and the first excess cell is [b~ - EBQ, .1605]: together with |b* - b~| <= 1.462e-33 < EBQ this covers
    x in (b~, b*) and t in [b*, b~) whichever side of b~ the exact b* lies (note section 3.3); the PW functions are polynomial there;
  * a few extra constants used by transfer.py and by Jcost (max p and min Y near b on slightly enlarged windows).
n0(x) = A(x) + alpha' B(x) + alpha'^2 C(x) + J1_0(x)   (x in (0,b)),
   A = Fh(0) - Fh - w(b) H,   B = -osc(W*p) + osc Psi6h - w(b) P + Y(b) H,   C = osc Psi6p + Y(b) P,
   Fh = corr(W,h) (= W*(h dt)), W*p = corr(W,p), Psi6h = corr(Y,h), Psi6p = corr(Y,p), H(x) = int_b^{b+x} h, P(x) = int_b^{b+x} p.
C0(t) = 1 - Fh(t) - alpha' zeta(t) + alpha'^2 SpY(t)   (t in [b,1]),  zeta = W*p - S_h^T Y,  SpY = S_p^T Y."""
import sys, time, json
sys.path.insert(0, 'code/fix3s')
from svbase import *
from coup import gap_grid, exc_grid

def antider(F):
    """PW antiderivative G of F with G(F.P[0]) = 0 (continuous)"""
    out = []; acc = arb(0)
    for q, r in zip(F.f, F.r):
        I = q.integral() * arb(r); out.append(I - I(arb(-1)) + acc); acc = acc + I(arb(1)) - I(arb(-1))
    return PW(F.P, out)

def cellrange(F, a, b):
    """enclosure of F([a,b]) (a<b exact rationals) by the centred form on each overlapping piece; F = 0 outside its support"""
    R = None
    for i, q in enumerate(F.f):
        u, v = F.P[i], F.P[i + 1]
        if v <= a or u >= b: continue
        zu = arb((max(u, a) - F.c[i]) / F.r[i]); zv = arb((min(v, b) - F.c[i]) / F.r[i])
        e = enclose(q, zu, zv); R = e if R is None else R.union(e)
    if R is None or a < F.P[0] or b > F.P[-1]: R = arb(0) if R is None else R.union(arb(0))
    return R

def ksum(F, lo, hi, tol=None):
    """(sum |jumps|, sum |kinks|, list of the big ones) of F at its partition points in [lo,hi]"""
    L = jumps_kinks(F, lo, hi); sj = arb(0); sk = arb(0); big = []
    for x, j, k in L:
        sj += abs(j); sk += abs(k)
        if float(abs(j)) > 1e-12 or float(abs(k)) > 1e-12: big.append((float(arb(x)), float(j.mid()), float(k.mid())))
    return U(sj), U(sk), big

def sup1(F, lo=None, hi=None): return sup_abs(F.der(), lo, hi)

def build(S, verbose=True):
    t0 = time.time(); b = S.b; one = Q(1); res = {}; hum = {}; pr = (lambda *z: print(*z, flush=True)) if verbose else (lambda *z: None)
    def put(k, v): res[k] = ser(v); hum[k] = json_arb(v)
    lo, hi = Q(-17, 100), Q(112, 100)
    Fh = corr(S.We, S.h, lo, hi); Wp = corr(S.We, S.p, lo, hi)
    P6h = corr(S.Ye, S.h, lo, Q(28, 100)); P6p = corr(S.Ye, S.p, lo, Q(28, 100))
    P5h = corr(S.h, S.We, lo, Q(17, 100)); P5p = corr(S.p, S.We, lo, Q(17, 100))
    Hh = antider(S.h); Hp = antider(S.p); H = shift(Hh, -b); P = shift(Hp, -b)          # H(x) = int_b^{b+x} h on x in [0, 1-b]
    pr('corr done %.1f s' % (time.time() - t0))
    # checks: Fh = 1 - a0 W on [b,1] (renewal identity) at a few points; Fh(0) = 1 - (1-F(0)) = 1
    for x in (Q(1, 2), Q(9, 10)):
        put('check Fh+a0W-1 at %s' % float(arb(x)), Fh.at(x) + S.a * S.W.at(x) - 1)
    put('Fh(0)', Fh.at(Q(0)))
    X0, Xb, Xb2 = Q(0), b, b + EBQ                                                      # the gap PWs are built on [0, b~ + EBQ]
    G = clip(merge(Fh.P, Wp.P, P6h.P, P6p.P, H.P, P.P, [Xb]), X0, Xb2)
    Afun = add(add(const(Fh.at(X0), X0, Xb2), Fh, -1, G), H, -S.wb, G)            # osc(1-Fh) - w(b) H = Fh(0) - Fh(x) - w(b) H(x)
    Bfun = add(add(add(add(Wp.scale(-1), P6h, 1, G), P, -S.wb, G), H, S.Yb, G), const(Wp.at(X0) - P6h.at(X0), X0, Xb2), 1, G)
    Cfun = add(add(P6p, P, S.Yb, G), const(-P6p.at(X0), X0, Xb2), 1, G)
    for nm, F in (('A', Afun), ('B', Bfun), ('C', Cfun)):
        put(nm + '(0)', F.at(X0)); put(nm + '(b-)', F.at(Xb, -1))
    gg = gap_grid(S); gcell = list(zip(gg[:-1], gg[1:])); gcell[-1] = (gcell[-1][0], Xb2)       # last cell [.16, b~ + EBQ]
    cells = {}
    for nm, F in (('A', Afun), ('B', Bfun), ('C', Cfun)):
        cells[nm] = [ser(cellrange(F, u, v)) for u, v in gcell]
    pr('gap cells done %.1f s' % (time.time() - t0))
    # ---- excess
    lo2, hi2 = b - Q(12, 100), Q(112, 100)
    STY = add(corr(S.Ye.reflect(), S.h, lo2, hi2), corr(S.Ye, S.h, lo2, hi2), 1)
    zeta = add(restrict_to(Wp, lo2, hi2), STY, -1)
    SpY = add(corr(S.Ye.reflect(), S.p, lo2, hi2), corr(S.Ye, S.p, lo2, hi2), 1)
    put('zeta(b) (beta0 = -zeta(b) = 3.85625689)', zeta.at(b)); put('check zeta - (a0 Y - W) at .5', zeta.at(Q(1, 2)) - (S.a * S.Ye.at(Q(1, 2)) - S.W.at(Q(1, 2))))
    tg = exc_grid(S); tcell = list(zip(tg[:-1], tg[1:])); tcell[0] = (b - EBQ, tcell[0][1])           # first cell [b~ - EBQ, .1605]
    for nm, F in (('Ca', add(const(arb(1), lo2, hi2), restrict_to(Fh, lo2, hi2), -1)), ('Cb', zeta.scale(-1)), ('Cc', SpY)):
        cells[nm] = [ser(cellrange(F, u, v)) for u, v in tcell]
    put('C0(b) at alpha=0', 1 - Fh.at(b))
    pr('exc cells done %.1f s' % (time.time() - t0))
    # ---- perturbation constants (section 3.2 of smallv-01); ranges: x+S in [-.11, b+.11], T in [-.16,.16], t+S in [b-.11, 1.11]
    m11, bp11, bp16 = Q(-11, 100), b + Q(11, 100), b + Q(16, 100)
    def pk(nm, F, a, c):
        sj, sk, big = ksum(F, a, c); put(nm + ' S2', sup2(F, a, c)); put(nm + ' sumJ', sj); put(nm + ' sumK', sk); res[nm + ' big'] = big; hum[nm + ' big'] = big
    pk('Fh[-.11,b+.11]', Fh, m11, bp11); pk('Wp[-.11,b+.11]', Wp, m11, bp11)
    pk('P6h[-.16,b+.11]', P6h, Q(-16, 100), bp11); pk('P6p[-.16,b+.11]', P6p, Q(-16, 100), bp11)
    pk('P5h[-.16,.16]', P5h, Q(-16, 100), Q(16, 100)); pk('P5p[-.16,.16]', P5p, Q(-16, 100), Q(16, 100))
    pk('Fh[b-.11,1.11]', Fh, b - Q(11, 100), Q(111, 100)); pk('zeta[b-.11,1.11]', zeta, b - Q(11, 100), Q(111, 100)); pk('SpY[b-.11,1.11]', SpY, b - Q(11, 100), Q(111, 100))
    # h^ pieces near b (Jb, S13, G15) and near 1 (J1)
    hp, pp, wp_, Yp = S.h.der(), S.p.der(), S.W.der(), S.Ye.der()
    put('sup|h\'| [b,b+.27]', sup_abs(hp, b, b + Q(27, 100))); put('sup|p\'| [b,b+.27]', sup_abs(pp, b, b + Q(27, 100)))
    sj, sk, big = ksum(S.h, b, b + Q(27, 100)); put('h sumJ (b,b+.27]', sj); res['h big [b,b+.27]'] = big
    sj, sk, big = ksum(S.p, b, b + Q(27, 100)); put('p sumJ [b,b+.27]', sj); res['p big [b,b+.27]'] = big
    _, g = rngPW(S.p, b, bp16, tol=1e-12); put('min p [b,b+.16]', g[0]); put('max p [b,b+.16]', g[1])
    _, g = rngPW(S.p, b, b + Q(17, 100), tol=1e-12); put('max p [b,b+.17]', g[1]); put('min p [b,b+.17]', g[0])                    # enlarged window (contains [b*, b*+.16])
    _, g = rngPW(S.p, tol=1e-12); put('max p [b,1]', g[1]); put('min p [b,1]', g[0])
    _, g = rngPW(S.Ye, b, bp11, tol=1e-12); put('max Y [b,b+.11]', g[1]); put('min Y [b,b+.11]', g[0])
    _, g = rngPW(S.Ye, b, b + Q(12, 100), tol=1e-12); put('max Y [b,b+.12]', g[1]); put('min Y [b,b+.12]', g[0])   # enlarged window
    _, g = rngPW(wp_, b, bp11, tol=1e-12); put('min w\' [b,b+.11]', g[0]); put('max w\' [b,b+.11]', g[1])
    _, g = rngPW(wp_, b, b + Q(12, 100), tol=1e-12); put('min w\' [b,b+.12]', g[0]); put('max w\' [b,b+.12]', g[1])
    _, g = rngPW(wp_, b, bp16, tol=1e-12); put('max w\' [b,b+.16]', g[1])
    _, g = rngPW(wp_, b, b + Q(17, 100), tol=1e-12); put('max w\' [b,b+.17]', g[1])
    put('sup|Y\'| [b,b+.16]', sup_abs(Yp, b, bp16)); put('sup|Y\'| [b,b+.17]', sup_abs(Yp, b, b + Q(17, 100)))
    _, g = rngPW(hp, b, bp16, tol=1e-12); put('max h\' [b,b+.16]', g[1])
    _, g = rngPW(hp, b, b + Q(17, 100), tol=1e-12); put('max h\' [b,b+.17]', g[1])
    put('w(b)', S.wb); put('Y(b+)', S.Yb); put('p(b+)', S.pb); put("h'(b+)", S.hpb)
    r73 = Q(72, 100)
    _, g = rngPW(S.h, r73, one, tol=1e-12); put('min h [.72,1]', g[0]); put('max h [.72,1]', g[1])
    put('sup|p| [.72,1]', sup_abs(S.p, r73, one)); put('sup|h\'| [.72,1]', sup_abs(hp, r73, one)); put('sup|p\'| [.72,1]', sup_abs(pp, r73, one))
    # coupling perturbation: jumps / kinks / second derivatives on the ranges used (smallv-01 3.4)
    for nm, F, a, c in (('Wc', S.Wc, m11, Q(111, 100)), ('Yc', S.Yc, m11, Q(111, 100)), ('hc', S.hc, b - Q(11, 100), Q(127, 100)), ('pc', S.pc, b - Q(11, 100), Q(127, 100)),
                        ('We', S.We, Q(-95, 100), Q(95, 100)), ('Yev', S.Yev, Q(-95, 100), Q(95, 100)), ('h', S.h, b, one), ('p', S.p, b, one),
                        ('W[b-.16,1.16]', S.We, b - Q(16, 100), Q(116, 100)), ('Y[b-.16,1.16]', S.Yev, b - Q(16, 100), Q(116, 100))):
        pk('cp ' + nm, F, a, c)
    # Lipschitz data
    put('sup|W\'| [b,1.11]', sup_abs(wp_, b, Q(111, 100))); put('sup|Y\'| [b,1.2]', sup_abs(Yp)); put('sup|h\'| [b,1]', sup_abs(hp)); put('sup|p\'| [b,1]', sup_abs(pp))
    put('sup W [b,1.11]', sup_abs(S.W, b, Q(111, 100))); put('sup|Y| [b,1.2]', sup_abs(S.Ye)); put('sup h [b,1]', sup_abs(S.h))
    put('sup W [b,1.32]', sup_abs(S.W)); put('sup|W\'| [b,1.32]', sup_abs(wp_))
    _, g = rngPW(S.W, b, Q(111, 100), tol=1e-12); put('min W [b,1.11]', g[0])
    _, g = rngPW(S.Ye, Q(1), Q(6, 5), tol=1e-12); put('min Y [1,1.2]', g[0])
    # running maxima for the excess costs: max W on [b, X], max h on [b, min(X,1)], max |Y| on [b, X] for X = right end of each t-cell + .11
    rm = {'W': [], 'h': [], 'Y': []}
    for u, v in tcell:
        X = v + Q(11, 100)
        rm['W'].append(ser(U(cellrange(S.W, b, min(X, S.W.P[-1])).abs_upper())))
        rm['h'].append(ser(U(cellrange(S.h, b, min(X, one)).abs_upper())))
        rm['Y'].append(ser(U(cellrange(S.Ye, b, min(X, Q(6, 5))).abs_upper())))
    res['runmax'] = rm; res['cells'] = cells
    res['gap_cells_lr'] = ['%s/%s' % (u.p, u.q) for u, v in gcell] + ['%s/%s' % (gcell[-1][1].p, gcell[-1][1].q)]
    res['exc_cells_lr'] = ['%s/%s' % (u.p, u.q) for u, v in tcell] + ['%s/%s' % (tcell[-1][1].p, tcell[-1][1].q)]
    pr('constants done %.1f s' % (time.time() - t0))
    return res, hum

if __name__ == '__main__':
    S = Base(); res, hum = build(S)
    json.dump(res, open(OUT + 'funcs.json', 'w'), indent=0)
    for k, v in hum.items():
        print('  %-40s %s' % (k, v))
