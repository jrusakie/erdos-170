# Erdos Problem 170, certificate package.  Piece fix3s: Section 9 and Appendix H; verify.py group(s): gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3s/svbase.py -- common objects for the small-variance certificate (note [fix3s-01]).
  * outputs go to data/fix3s/;
  * the joint data bound is the exact rational A1G = 6328125/10^7 (vcert-01);
  * balls are serialised EXACTLY (midpoint and radius as mantissa/exponent integers: ser/des);
  * EBQ = 2e-33 (exact rational) >= |b* - b~| = 1.462e-33 (refaudit), used to extend the cells that touch b (note section 3.3);
  * the per-quantity transfer bounds are computed in transfer.py.
Everything rigorous is arb ball arithmetic (python-flint) on EXACT piecewise polynomials (refaudit's PW class).  The reference functions are
refaudit's certified approximants h~, w~, p~, W~ (via ref2/base.Ref, read-only import) and ref2's certified Y~ (ref2/ycert.ybuild, read-only import)."""
import sys, time, json
sys.path.insert(0, 'code/ref2')
from ycert import *                      # Ref, ybuild, int_exp, l1_upper, sup_abs, restrict_to, concat, PW, corr, add, mul, inner, rngPW, ...
from flint import arf
OUT = 'data/fix3s/'
Q = fmpq
def A(x): return arb(x)
def ex(s): return arb(s)                 # decimal strings -> arb (exact enough: arb parses to the working precision)
def ratq(s):                            # exact rational from a decimal string
    neg = s.startswith('-'); s = s.lstrip('-'); i, _, f = s.partition('.'); q = fmpq(int(i + (f or '0')), 10 ** len(f or '0')); return -q if neg else q

# ---------------- data of round2-spec sections 1-3 (exact rationals where they are bounds), with the vcert-01 correction of A1G
LAM = 4; L0 = Q(11, 200); TH = Q(19, 20); KAP = Q(13, 10); CUT = Q(1, 20); DMAX = Q(11, 200)
A1LO, A1HI = ratq('.621922'), ratq('.630288'); GMAX = ratq('.004416'); A1G = Q(6328125, 10 ** 7)
E0, E2 = Q(59053, 10 ** 8), Q(24125, 10 ** 8)       # |e| <= e0, e([.2,1]) <= e2
RG, M1G, M2G = Q(1, 100), Q(1, 2), Q(1, 5)            # gap share
RE, M1E, M2E = Q(894, 10 ** 5), Q(3, 10), Q(1, 20)    # excess share
P2 = Q(116, 10)                                       # (F2) p2 <= 11.6
VS = TH * (Q(11, 200) / 358) ** 2                     # V_s = theta (.055/358)^2
EBQ = Q(2, 10 ** 33)                                  # >= |b* - b~| (refaudit: Berr = 1.462e-33)
MSTAR = ex('1.561017821103299203438135867850355403582') + arb(0, 1) * ex('1e-38')   # m* (refaudit ref.json, 40 digits)

class Base:
    def __init__(s, prec=192, verbose=True):
        t0 = time.time()
        r = Ref(verbose=False); B = ybuild(r); s.r = r; s.B = B
        ctx.prec = prec
        s.a = r.a; s.b = r.bq; b = s.b; s.ab = arb(b); one = Q(1)
        s.h, s.w, s.p = r.h, r.w, r.p
        s.Wfull = r.Wfull; s.Ye = B['Ye']
        cut = min(q for q in s.Wfull.P if q >= Q(13, 10)); s.cut = cut
        s.W = restrict_to(s.Wfull, b, cut)                 # W on [b, 1.32]
        s.We = even(s.W)                                    # even, 0 on (-b,b)
        s.wb = s.w.at(b); s.Yb = s.Ye.at(b); s.pb = s.p.at(b); s.hpb = s.h.der().at(b)
        s.Wc = PW(s.W.P, [q - s.wb for q in s.W.f])        # W - w(b) on [b,1.32], 0 below b
        s.Yc = PW(s.Ye.P, [q - s.Yb for q in s.Ye.f])      # Y - Y(b+) on [b,1.2], 0 below b
        s.Yev = even(s.Ye)                                  # Y(|u|): Y is one-sided (0 below b), so Y(u) + Y(-u) = Yev(u)
        X = Q(13, 10)
        s.hc = concat(s.h, PW([one, X], [arb_poly([1 / s.a])]))
        s.pc = concat(s.p, PW([one, X], [arb_poly([-1 / s.a ** 2])]))
        s.hr, s.pr = s.h.reflect(), s.p.reflect()
        s.IL, s.IH = b - DMAX, one + DMAX                  # I_.055 = [b~-.055, 1.055]  (the exact interval is handled in transfer.py)
        s.lam = arb(LAM); s.l0 = arb(L0)
        # phi1, phi2 data (approximant versions; the exact-vs-approximant distance of phi1, phi2 is bounded in transfer.py)
        s.f1 = (restrict_to(s.W, b, one).der(), s.h.der())                       # (outer, inner) parts on [b,1]
        Lo = restrict_to(add(s.Wc, shift(s.Wc, b), -1), b, one)
        Li = restrict_to(add(shift(s.hc, -b), s.h, -1), b, one)
        s.Lb = (Lo, Li)
        s.N1sq = s.ip(s.f1, s.f1, b, one); s.N1 = s.N1sq.sqrt()
        s.Lbf1 = s.ip(s.Lb, s.f1, b, one); s.Lbphi1 = s.Lbf1 / s.N1
        s.LbLb = s.ip(s.Lb, s.Lb, b, one); s.N2 = (s.LbLb - s.Lbphi1 ** 2).sqrt()
        if verbose: print('Base loaded (%.1f s): N1 = %s, <L_b,phi1> = %s, N2 = %s' % (time.time() - t0, s.N1.str(13), s.Lbphi1.str(13), s.N2.str(13)), flush=True)
    def ip(s, F, G, lo, hi):
        """<F,G> on [lo,hi] for F = O_F Lam~^{-1/2} + I_F Lam~^{1/2}, G likewise (O, I exact PW), Lam~(s) = l0 exp(lam (s - b~)):
           (1/l0) int O_F O_G e^{-lam(s-b~)} + int (O_F I_G + I_F O_G) + l0 int I_F I_G e^{lam(s-b~)}"""
        OF, IF = F; OG, IG = G; t = arb(0)
        if OF is not None and OG is not None: t += int_exp(mul(OF, OG), lo, hi, -LAM, s.ab, K=30) / s.l0
        if OF is not None and IG is not None: t += int_exp(mul(OF, IG), lo, hi, 0, s.ab, K=0)
        if IF is not None and OG is not None: t += int_exp(mul(IF, OG), lo, hi, 0, s.ab, K=0)
        if IF is not None and IG is not None: t += int_exp(mul(IF, IG), lo, hi, LAM, s.ab, K=30) * s.l0
        return t
    def Lam(s, x): return s.l0 * (s.lam * (arb(x) - s.ab)).exp()

def shift(F, x):
    """the PW function s -> F(s - x) (x exact rational): same pieces, partition moved by x"""
    return PW([q + x for q in F.P], F.f)

def jumps_kinks(F, lo=None, hi=None):
    """list of (point, jump of F, jump of F') at the interior partition points and at the two ends of the support
       (F = 0 outside its support), restricted to [lo,hi]"""
    d = F.der(); out = []
    for i, x in enumerate(F.P):
        if (lo is not None and x < lo) or (hi is not None and x > hi): continue
        fl_ = F.f[i - 1](arb(1)) if i > 0 else arb(0); fr = F.f[i](arb(-1)) if i < len(F.f) else arb(0)
        dl_ = d.f[i - 1](arb(1)) if i > 0 else arb(0); dr = d.f[i](arb(-1)) if i < len(F.f) else arb(0)
        out.append((x, fr - fl_, dr - dl_))
    return out

def sup2(F, lo=None, hi=None):
    """upper bound of sup |F''| over the pieces (one-sided values at breaks included), on [lo,hi]"""
    return sup_abs(F.der().der(), lo, hi)

def json_arb(x, k=17): return arb(x).str(k, radius=True)      # human-readable (inflated) form, for logs only

def ser(x):
    """exact serialisation of an arb ball: [mid mantissa, mid exponent, rad mantissa, rad exponent] as decimal strings"""
    x = arb(x); mm, me = x.mid().man_exp(); rm, re = x.rad().man_exp()
    return ['%d' % mm, '%d' % me, '%d' % rm, '%d' % re]

def des(v):
    """inverse of ser (midpoint exact; radius rounded up by arb's mag type, so the ball can only grow); accepts arb strings too"""
    if isinstance(v, str): return arb(v)
    mm, me, rm, re = (int(z) for z in v)
    return arb(arf((mm, me)), arf((rm, re)))
