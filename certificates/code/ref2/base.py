# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/base.py -- common objects for the O4 certificates of main-05 (tag ref2).

Everything rigorous is done in arb ball arithmetic (python-flint) on EXACT piecewise polynomials (refaudit's PW class, core.py):
  * the certified approximants h~, w~, p~ of refaudit (data/refaudit/approx.json, loaded by code/refaudit/data.py),
  * W~ on [1,5]: refaudit's renewal extension, rebuilt with exactly the call used by refaudit/table.py (extend(D,5,16,24) at 500 bits),
    so that refaudit's certified transfer bounds EW,EW1,EW2 apply to it (checked: same residual),
  * the transfer constants exact-minus-approximant of refaudit-01 section 3 (data/refaudit/table.json, key 'transfer'),
  * two constants that refaudit does not list and that are derived here (PROVED in [ref2-01], section 1): Ep=sup|p*-p~|, Ep1=sup|p*'-p~'|.
Nothing of code/main is imported.  Files of other pieces are only read."""
import sys, json, time, bisect
RA = 'code/refaudit'
if RA not in sys.path: sys.path.insert(0, RA)
from data import *                      # flint (arb, arb_poly, fmpq, ctx), PW, corr, add, mul, inner, supnorm, rngPW, enclose, even, clip, merge ...
from core import Corners
import certify as _cert
from wext import extend, residual as _wres
OUT = 'data/ref2/'
TAB = 'data/refaudit/table.json'
def U(x): return arb(x).upper()                 # exact upper end of a ball
def L(x): return arb(x).lower()
def up(x): return arb(x).abs_upper()
def s(x, k=12): return arb(x).str(k)
def ball(m, r): return arb(m) + arb(0, 1) * arb(r)   # m +- r  (r >= 0)

def sub_pw(F, k):                               # F - k (k constant), same partition
    return PW(F.P, [q - k for q in F.f])

def restrict_to(F, lo, hi):
    """F restricted to [lo,hi] (lo,hi exact rationals inside the support), the cut points are added (exact re-expansion)."""
    P = sorted(set([lo, hi] + [q for q in F.P if lo < q < hi]))
    return F.restrict(P)

def concat(F, G):
    """F on [F.P0,F.P-1] followed by G on [G.P0,...], requires F.P[-1]==G.P[0]"""
    assert F.P[-1] == G.P[0]
    return PW(F.P + G.P[1:], F.f + G.f)

def at(F, x, side=1):
    """value of the PW F at an arb point x that lies strictly inside one cell (or exact rational: F.at)"""
    if isinstance(x, fmpq): return F.at(x, side)
    xf = float(x.mid()); i = min(max(bisect.bisect_right(F.F, xf) - 1, 0), len(F.f) - 1)
    return F.f[i]((x - arb(F.c[i])) / arb(F.r[i]))

def tv_pw(F, lo=None, hi=None, tol=1e-15):
    """upper bound for the total variation of F on [lo,hi] INCLUDING the jumps between consecutive pieces:  sum over pieces of int|F'| (from the
    exact zeros of F' found by refinement -> evaluated as sum |F(z_{k+1})-F(z_k)| over monotone sub-intervals) + sum |jumps|.  Returns (lower,upper) enclosure."""
    tot = arb(0); jumps = arb(0)
    idx = [i for i in range(len(F.f)) if (lo is None or F.P[i + 1] > lo) and (hi is None or F.P[i] < hi)]
    prev = None
    for i in idx:
        q = F.f[i]; u = arb(-1) if lo is None or F.P[i] >= lo else arb((lo - F.c[i]) / F.r[i]); v = arb(1) if hi is None or F.P[i + 1] <= hi else arb((hi - F.c[i]) / F.r[i])
        tot += var_poly(q, u, v, tol)
        if prev is not None and F.P[i] == F.P[prev + 1]: jumps += abs(q(arb(-1)) - F.f[prev](arb(1)))
        prev = i
    return tot, jumps

def var_poly(q, u, v, tol=1e-15):
    """enclosure of the total variation of the polynomial q on [u,v]: bisection until q' has constant sign on each part"""
    dq = q.derivative(); st = [(u, v, 0)]; tot = arb(0)
    while st:
        a, b, d = st.pop(); e = enclose(dq, a, b)
        if bool(e >= 0) or bool(e <= 0) or d > 60:
            if d > 60: tot += arb(0, 1) * (up(e) * (b - a)).upper() + abs(q(b) - q(a))   # tiny remainder interval: crude
            else: tot += abs(q(b) - q(a))
            continue
        m = ((a + b) / 2).mid(); st.append((a, m, d + 1)); st.append((m, b, d + 1))
    return tot

class Ref:
    """the approximants and the transfer constants"""
    def __init__(s, verbose=True):
        t0 = time.time(); ctx.prec = 500
        D = load(); s.D = D; s.aq, s.bq = D.aq, D.b; s.a = D.a; s.b = arb(D.b); s.one = fmpq(1)
        s.h, s.w, s.p = D.h, D.w, D.p
        s.R = _cert.certify(D, 1e-6, verbose=False)                         # refaudit's certificate (window 1e-6): K, K', errors of a*,b*,h*,w*
        W5, Rw, SW = extend(D, 5, 16, 24, verbose=False); rw, eW = _wres(D, W5, Rw, verbose=False)
        s.W5, s.Wfull, s.eW = W5, Rw, eW                                     # W~ on [1,5] ; W~ on [b,5] (w~ followed by the extension)
        T = json.load(open(TAB)); tr = {k: arb(v) for k, v in T['transfer'].items()}; s.tr = tr
        assert abs(float(eW) - 5.43e-36) < .01e-36 * 5, 'W~ is not the approximant certified by refaudit'
        # transfer constants (sup norms of exact - approximant, refaudit-01 section 3 / table.json)
        s.Ea, s.Eb, s.Eh, s.Ew = tr['Aerr'], tr['Berr'], tr['Herr'], tr['Werr']
        s.Eh1, s.Eh2, s.Ew1, s.Ew2 = tr['E1h'], tr['E2h'], tr['E1w'], tr['E2w']
        s.EW, s.EW1, s.EW2 = tr['EW'], tr['EW1'], tr['EW2']                  # on [1,5]
        s.Ephi1, s.Ephi2, s.EF, s.EF1, s.EF2 = tr['E1phi'], tr['E2phi'], tr['EF'], tr['EF1'], tr['EF2']
        s.K, s.Kt = s.R['K'], s.R['Kt']                                      # |A^-1|, |A^-T| on L^inf(b,1), uniformly in the window
        s.build_p_transfer()
        if verbose: print('Ref loaded: K=%s K\'=%s  Ep=%.2e Ep1=%.2e  time %.1f' % (s.K.str(6), s.Kt.str(6), float(s.Ep), float(s.Ep1), time.time() - t0), flush=True)
    def build_p_transfer(s):
        """Ep >= sup_{[b*,1]}|p*-p~e| (p~e = p~ continued to the left of b~ by p~(b~));  Ep1 >= |p*'-p~'| on [b*,1] off the two strips of width
        <= 2Eb around b and 1-b (where p' jumps).  Proofs: [ref2-01] section 1.3 (the formulas below are written there term by term)."""
        D = s.D; a, b, h, p, one = s.a, s.bq, s.h, s.p, s.one
        r4 = add(add(corr(h, p, b, one), corr(p, h, b, one), 1), add(p.scale(a), h, 1), 1)    # a~p~+S_{h~}p~+h~ on [b~,1] (exact PW)
        assert r4.P[0] == b and r4.P[-1] == one
        e4 = supnorm(r4); e4p = supnorm(r4.der())
        _, g = rngPW(p, tol=1e-12); Pm = U(g[1].max(-g[0])); P1 = U(inner(p, p).sqrt() * (1 - arb(b)).sqrt())     # |p~|_inf, |p~|_1 (Cauchy-Schwarz)
        _, g = rngPW(p.der(), tol=1e-9); Pd = U(g[1].max(-g[0]))
        Hm = U(1 / a + s.Eh); Lh = U(2 * s.R['L']); TVh = s.R['TVh']; jh = s.R['jh']; eps2 = s.R['eps'][1]
        am = a - s.Ea
        # (i)  sup|A*(p*-p~e)| <= e4 + Eh(1+2P1) + Ea Pm + Eb(3 Hm Pm + 2 Lh (P1+Eb Pm) + Lh) ;  |A*^{-1}| <= K
        s.Ep = U(s.K * (e4 + s.Eh * (1 + 2 * P1) + s.Ea * Pm + s.Eb * (3 * Hm * Pm + 2 * Lh * (P1 + s.Eb * Pm) + Lh)))
        # (ii) a p' = -h' + int h'(x)p(x+t)dx - int p(x)h'(x+t)dx + p(1-t)/a   for the exact functions; for the approximants the same identity holds
        #      up to r4' and to the tiny jumps of h~ (sum <= jh+eps2):  difference of the two identities, term by term
        s.Ep1 = U((e4p + s.Eh1 * (1 + 2 * (P1 + s.Ep)) + 2 * TVh * s.Ep + s.Ep / am + Pm * s.Ea / am ** 2 + 2 * (jh + eps2) * Pm + 4 * Lh * Pm * s.Eb + s.Ea * Pd) / am)
        s.Pm, s.P1, s.Pd, s.Hm, s.e4, s.e4p = Pm, P1, Pd, Hm, e4, e4p

if __name__ == '__main__':
    r = Ref()
    print({k: '%.2e' % float(v) for k, v in dict(Ea=r.Ea, Eb=r.Eb, Eh=r.Eh, Eh1=r.Eh1, Eh2=r.Eh2, Ew=r.Ew, Ew1=r.Ew1, Ew2=r.Ew2, EW=r.EW, EW1=r.EW1, EW2=r.EW2, Ep=r.Ep, Ep1=r.Ep1, e4=r.e4, e4p=r.e4p).items()})
    print('pieces of W~ on [1,5]:', len(r.W5.f), ' residual', float(r.eW))
