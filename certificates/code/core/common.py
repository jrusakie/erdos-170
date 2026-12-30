# Erdos Problem 170, certificate package.  Piece core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core/common.py -- shared objects of the core certificate (note [core-01]).

Everything rigorous is arb ball arithmetic (python-flint) on EXACT piecewise polynomials (refaudit's PW class), built from
  * refaudit's certified approximants h~, w~, p~ and W~ on [1,5] (loaded through ref2's Ref(), read only),
  * ref2's certified approximant Y~ of the response function (ref2's ybuild(), read only),
and transferred to the exact functions with the transfer constants of refaudit-01 / ref2-01 (sup norms exact - approximant, off strips
of width <= 4 Eb around the break points; strip convention of ref2-01 section 1.2).

Derived functions (all exact PW objects for the approximants; '~' omitted in the names):
  We   = even W on [-1.3,1.3] (0 on (-b,b))          phie = h o h (even, [-1,1])          Fh = W*h (= corr(We,h)) on [0,1.3]
  Ye   = Y on [b,1.2]                                 zF   = W*p - S_h^T Y on (0,1.2] (= zeta^)
  X    = h + a p on [b,1] (0 elsewhere)               Shp  = S_h p = corr(h,p)+corr(p,h) on [0,1]
  pope = p o p (even, [-(1-b),1-b])                   SpY  = S_p^T Y = corr(Y^-,p)+corr(Y,p) on [0,1.3]
  sig  = phi - 1 on (0,b)
Only files of code/core and data/core are written."""
import sys, json, time, math
ROOT = '.'
for _p in (ROOT + '/code/ref2',):
    if _p not in sys.path: sys.path.insert(0, _p)
from ycert import *          # ref2: Ref, ybuild, int_exp, l1_upper, sup_abs; base/refaudit: PW, corr, add, mul, inner, even, clip, merge, rngPW, enclose, cheb_l1, supnorm, restrict_to, concat, U, L, up, arb, arb_poly, fmpq, ctx
OUT = ROOT + '/data/core/'
TABLE = json.load(open(ROOT + '/data/refaudit/table.json'))['table']
STRIP = arb('1e-26')

def tab(k):
    """certified refaudit table value as a ball containing [lo,hi]"""
    return arb(TABLE[k]['lo']).union(arb(TABLE[k]['hi']))

def Q(s):
    """exact rational from a decimal string"""
    neg = s.startswith('-'); s = s.lstrip('-'); i, _, f = s.partition('.'); q = fmpq(int(i + f), 10 ** len(f)); return -q if neg else q

def hull(*xs):
    out = arb(xs[0])
    for x in xs[1:]: out = out.union(arb(x))
    return out

def widen(x, e):
    return arb(x) + arb(0, 1) * arb(e)

def lo_hi(x): return float(L(x)), float(U(x))

def s(x, k=10): return arb(x).str(k)

# ---------------------------------------------------------------------------------------------------- ranges
def pw_range(F, lo=None, hi=None, tol=1e-14):
    """rigorous (min, max) enclosures of the PW polynomial F on [lo,hi] (closed cells, every piece polynomial on its closed cell)"""
    _, g = rngPW(F, lo, hi, tol=tol); return g

def d2(F): return F.der().der()

def jumps(F, lo=None, hi=None, thr=1e-12):
    """list of (x, jump) of the PW F at its internal breaks in (lo,hi) with |jump| > thr (approximant; for information/sanity)"""
    out = []
    for i in range(1, len(F.f)):
        x = F.P[i]
        if (lo is not None and x <= lo) or (hi is not None and x >= hi): continue
        j = F.f[i](arb(-1)) - F.f[i - 1](arb(1))
        if float(abs(j).mid()) > thr: out.append((x, j))
    return out

# ---------------------------------------------------------------------------------------------------- exponential integrals
def taylor_exp(cr, K=40):
    """polynomial T(z) = sum_{k<=K} (cr z)^k/k! and the bound |e^{cr z}-T(z)| <= rem on |z|<=1"""
    T = arb_poly([0]); term = arb(1)
    for k in range(K + 1): T += arb_poly([0] * k + [term]); term = term * cr / (k + 1)
    rem = abs(cr) ** (K + 1) / arb.fac_ui(K + 1) * abs(cr).exp()
    return T, rem

def cum_int_exp(F, c, pts, x0, K=40):
    """rigorous enclosures of I(x) = int_{pts[0]}^{x} F(y) exp(c (y - x0)) dy at every x of the sorted exact list pts (F a PW polynomial,
    0 outside its support; pts[0] may lie outside).  Returns the list of cumulative values (balls)."""
    c = arb(c); x0 = arb(x0)
    cuts = sorted(set(list(pts) + [q for q in F.P if pts[0] < q < pts[-1]]))
    cache = {}
    def seg(u, v):
        m = (u + v) / 2; i = F.piece(m) if F.P[0] <= m <= F.P[-1] else None
        if i is None: return arb(0)
        if i not in cache:
            r_ = arb(F.r[i]); T, rem = taylor_exp(c * r_, K); q = F.f[i]; G = (q * T).integral(); sq = cheb_l1(q)
            cache[i] = (G, rem * sq, r_ * (c * (arb(F.c[i]) - x0)).exp())
        G, er, fac = cache[i]
        zu = arb((u - F.c[i]) / F.r[i]); zv = arb((v - F.c[i]) / F.r[i])
        return (G(zv) - G(zu) + arb(0, 1) * U(er * (zv - zu))) * fac
    acc = arb(0); vals = {cuts[0]: arb(0)}
    for u, v in zip(cuts[:-1], cuts[1:]):
        acc = acc + seg(u, v); vals[v] = acc
    return [vals[x] for x in pts]

# ---------------------------------------------------------------------------------------------------- the objects
class Core:
    def __init__(s, verbose=True):
        t0 = time.time(); ctx.prec = 500
        s.pr = (lambda *z: print(*z, flush=True)) if verbose else (lambda *z: None)
        r = Ref(verbose=False); B = ybuild(r); s.r, s.B = r, B
        a, b, one = r.a, r.bq, r.one; s.a, s.b, s.one = a, b, one; s.ab = arb(b); z0 = fmpq(0)
        s.h, s.w, s.p = r.h, r.w, r.p
        s.Y, s.Ye = B['Y'], B['Ye']
        Wfull = r.Wfull; cut = min(q for q in Wfull.P if q >= fmpq(13, 10)); s.Wc = restrict_to(Wfull, b, cut); s.We = even(s.Wc)
        phi = corr(s.h, s.h, z0, one); s.phi = phi; s.phie = PW(phi.reflect().P[:-1] + phi.P, phi.reflect().f + phi.f)
        sig = restrict_to(phi, z0, b); s.sig = PW(sig.P, [g - 1 for g in sig.f])
        s.X = add(s.h, s.p.scale(a), 1)                                                   # h + a p on [b,1]
        s.Shp = add(corr(s.h, s.p, z0, one), corr(s.p, s.h, z0, one), 1)                  # S_h p on [0,1]
        pop = corr(s.p, s.p, z0, one - b); s.pope = PW(pop.reflect().P[:-1] + pop.P, pop.reflect().f + pop.f)
        X2 = fmpq(6, 5)
        WpF = corr(s.We, s.p, z0, X2); Sh = add(corr(s.Ye.reflect(), s.h, z0, X2), corr(s.Ye, s.h, z0, X2), 1)
        s.zF = add(WpF, Sh, -1, clip(merge(WpF.P, Sh.P), z0, X2))                         # zeta^ on (0,1.2]   (= ref2's zeta~F)
        s.tbuild = time.time() - t0
        s.pr('core objects built (%.1fs): pieces h %d, We %d, phie %d, Ye %d, zF %d, Shp %d, pope %d' % (s.tbuild, len(s.h.f), len(s.We.f), len(s.phie.f), len(s.Ye.f), len(s.zF.f), len(s.Shp.f), len(s.pope.f)))
        s.constants()

    def constants(s):
        """certified scalar constants (balls containing the exact values)"""
        r, B, a, b = s.r, s.B, s.a, s.b; S = STRIP
        C = {}
        C['a0'] = widen(a, r.Ea); C['b'] = widen(s.ab, r.Eb)
        C['wb'] = tab('w(b+)'); C['beta'] = tab("beta=a h'(b+)"); C['hpb'] = tab("h'(b+)"); C['pb'] = tab('p(b+)')
        C['wbbeta2'] = tab('w(b)beta/2'); C['Vt'] = tab('V=<w,p+p*p>')
        C['omF_pos_lo'] = tab('best c: 1-F>=c x^2'); C['omF_pos_hi'] = tab('best C: 1-F<=C x^2')
        C['omF_neg_lo'] = tab('(1-F)/x^2 at -b+'); C['omF_neg_hi'] = tab('(1-F)/x^2 at 0-')
        C['Xb'] = C['a0'] * C['pb']
        C['Yb'] = widen(s.Y.at(b), B['EY'] + 50 * r.Eb)
        zb = add(s.Ye.scale(a), restrict_to(s.Wc, b, fmpq(6, 5)), -1).at(b)               # a~Y~(b) - w~(b)
        Ez0 = U((a + r.Ea) * B['EYa'] + r.Ea * B['Ym'] + B['EWm'] + 100 * r.Eb)          # ref2 note 2.4
        C['beta0'] = -widen(zb, Ez0 + 50 * r.Eb)
        s.C = C
        return C
