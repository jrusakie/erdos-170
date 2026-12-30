# Erdos Problem 170, certificate package.  Piece filtA: Section 6 and Appendix E; verify.py group(s): kernels-legendre.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""filtA/exact.py -- exact rational (python-flint fmpq_poly) construction of the filter polynomials, and an exact positivity test.

Conventions (main-05 section 5, code/main/filt9.py class F9): x in [-1,1] is the filter variable in units of delta,
M(x) = sum_j m_j P_{2j}(x), int_{-1}^1 M = 2 m_0 = 1.  u in [0,2] is the lag in units of delta, L := 1 - u/2.

  K(u)      = int_{-L}^{L} M(u/2-s) M(u/2+s) ds                (= delta * physical K(delta u))
  Ks[j](u)  = int_{-L}^{L} s^{2j} M(u/2-s) M(u/2+s) ds
  K_beta(u) = sum_j beta^{2j}/(2j)! Ks[j](u)                    (beta = lambda*delta; = delta * physical K_lam)
  R[n](u)   = int_{u-1}^{1} x^n M(x) M(u-x) dx = sum_{k even} C(n,k) (u/2)^{n-k} Ks[k/2](u)
  e^{beta u/2} K_beta(u) = int_{u-1}^1 e^{beta x} M(x) M(u-x) dx = sum_n beta^n/n! R[n](u)   (exact identity)
  B(u)      = int_{u-1}^{1} M(x)^2 dx  >= int |M(x) M(u-x)| dx   (Cauchy-Schwarz)

All objects are exact polynomials in u with rational coefficients (the float64 coefficients of the data files are exact dyadic rationals).
"""
import numpy as np
from math import comb, factorial
from flint import fmpq, fmpq_poly, fmpz_poly, fmpz

def fq(x):
    n, d = float(x).as_integer_ratio(); return fmpq(n, d)

def load_m(fn):
    m = np.load(fn); mq = [fq(v) for v in m]
    if mq[0] != fmpq(1, 2):
        s = 2 * mq[0]; mq = [v / s for v in mq]          # exact renormalisation int M = 1
    return mq

def M_poly(mq):
    M = fmpq_poly([0])
    for j, v in enumerate(mq):
        if v != 0: M += v * fmpq_poly.legendre_p(2 * j)
    return M

def scale_arg(p, a):
    """p(a*u) for rational a"""
    cs = p.coeffs(); return fmpq_poly([c * a**i for i, c in enumerate(cs)])

class Shape:
    def __init__(s, mq, J=7, nmax=13, verbose=False):
        s.mq = mq; s.M = M_poly(mq); s.d = s.M.degree()
        d = s.d; u = fmpq_poly([0, 1]); s.Lp = fmpq_poly([1, fmpq(-1, 2)])
        # alpha_k(u) = M^(k)(u/2)/k!
        al = []; D = s.M
        for k in range(d + 1):
            al.append(scale_arg(D, fmpq(1, 2)) / factorial(k)); D = D.derivative()
        s.al = al
        # c_{2n}(u) = sum_{k=0}^{2n} (-1)^k al_k al_{2n-k}
        c2 = []
        for n in range(d + 1):
            acc = fmpq_poly([0])
            for k in range(max(0, 2 * n - d), n):
                t = al[k] * al[2 * n - k]
                acc += 2 * t if k % 2 == 0 else -2 * t
            t = al[n] * al[n]; acc += t if n % 2 == 0 else -t
            c2.append(acc)
        s.c2 = c2
        # powers of L
        Lpow = [fmpq_poly([1])]
        for i in range(2 * d + 2 * J + 2): Lpow.append(Lpow[-1] * s.Lp)
        s.Ks = []
        for j in range(J + 1):
            acc = fmpq_poly([0])
            for n in range(d + 1):
                e = 2 * n + 2 * j + 1; acc += c2[n] * Lpow[e] * fmpq(2, e)
            s.Ks.append(acc)
        s.K = s.Ks[0]
        G2 = (s.M * s.M).integral(); s.B = fmpq_poly([G2(fmpq(1))]) - G2(fmpq_poly([-1, 1]))
        s.R = []
        uh = fmpq_poly([0, fmpq(1, 2)]); uhp = [fmpq_poly([1])]
        for i in range(nmax + 1): uhp.append(uhp[-1] * uh)
        for n in range(nmax + 1):
            acc = fmpq_poly([0])
            for k in range(0, n + 1, 2):
                if k // 2 > J: raise ValueError('J too small for nmax')
                acc += comb(n, k) * uhp[n - k] * s.Ks[k // 2]
            s.R.append(acc)
        s.J, s.nmax = J, nmax

def to_fmpz(p):
    """primitive integer polynomial with the same sign as p (positive multiple)"""
    den = p.denom(); num = p.numer()          # p = num/den, den>0
    return num

def bern_signs(q, a, b):
    """Descartes/Bernstein test of q on [a,b] (exact). returns (min sign, all positive?)"""
    D = q.degree()
    qa = q(fmpq_poly([a, b - a]))           # q(a+(b-a)t), t in [0,1]
    cs = qa.coeffs(); cs = cs + [fmpq(0)] * (D + 1 - len(cs))
    r = fmpq_poly(cs[::-1])(fmpq_poly([1, 1]))   # (1+s)^D qa(1/(1+s)) : coefficient signs = Bernstein coefficient signs
    rc = r.coeffs()
    return all(c > 0 for c in rc) and len(rc) == D + 1

def positive_on(q, a, b, depth=0, maxdepth=40, stats=None):
    """certify q>0 on [a,b] by Bernstein subdivision (exact rationals). returns True or raises"""
    if stats is not None: stats['nodes'] = stats.get('nodes', 0) + 1
    if q(a) <= 0: raise ArithmeticError('q(%s)<=0' % a)
    if bern_signs(q, a, b): return True
    if depth >= maxdepth: raise ArithmeticError('max depth at [%s,%s]' % (a, b))
    m = (a + b) / 2
    return positive_on(q, a, m, depth + 1, maxdepth, stats) and positive_on(q, m, b, depth + 1, maxdepth, stats)

def div_end(p):
    """p(u) = (2-u) q(u) exactly; returns q (raises if p(2) != 0)"""
    if p(fmpq(2)) != 0: raise ArithmeticError('p(2) != 0')
    q, r = divmod(p, fmpq_poly([2, -1]))
    assert r == 0
    return q

def certify_pos_02(p, stats=None, split=None):
    """certify p>0 on [0,2) for a polynomial with p(2)=0 (via q=p/(2-u) > 0 on [0,2]); split: initial subdivision points"""
    q = div_end(p)
    pts = [fmpq(0)] + (split or []) + [fmpq(2)]
    for a, b in zip(pts[:-1], pts[1:]): positive_on(q, a, b, stats=stats)
    return q

def beta_bernstein(S, ba, bb):
    """Bernstein (in tau, beta=ba+tau(bb-ba)) coefficient polynomials g_l(u), l=0..nmax, of sum_{n<=nmax} beta^n/n! R[n](u),
    and the rational eps with |e^{beta u/2}K_beta - sum_{n<=nmax}| <= eps*B(u) for beta in [ba,bb] (0<=ba<bb<=0.69)."""
    Q = S.nmax; Dl = bb - ba
    P = []
    for q in range(Q + 1):
        acc = fmpq_poly([0])
        for n in range(q, Q + 1): acc += S.R[n] * (fmpq(comb(n, q)) * ba**(n - q) * Dl**q / factorial(n))
        P.append(acc)
    g = []
    for l in range(Q + 1):
        acc = fmpq_poly([0])
        for q in range(l + 1): acc += P[q] * fmpq(comb(l, q), comb(Q, q))
        g.append(acc)
    eps = 2 * bb**(Q + 1) / factorial(Q + 1)          # sum_{n>Q} bb^n/n! <= bb^{Q+1} e^{bb}/(Q+1)!, e^{bb}<=2
    return g, eps

def certify_F1(S, betas, kappa=fmpq(13, 10), log=print):
    """(F1) for all beta in [betas[0],betas[-1]] (subintervals given by the list betas, rationals):
       K>0, K_beta>0 and e^{beta u/2}K_beta < kappa K on [0,2).  returns total node count"""
    st = {}; certify_pos_02(S.K, stats=st); nodes = st['nodes']; log('  K>0 on [0,2): nodes %d' % st['nodes'])
    for ba, bb in zip(betas[:-1], betas[1:]):
        g, eps = beta_bernstein(S, ba, bb); n1 = n2 = 0
        for gl in g:
            st = {}; certify_pos_02(gl - eps * S.B, stats=st); n1 += st['nodes']
            st = {}; certify_pos_02(kappa * S.K - gl - eps * S.B, stats=st); n2 += st['nodes']
        nodes += n1 + n2; log('  beta in [%s, %s] (%.5f,%.5f): K_beta>0 nodes %d, ratio<kappa nodes %d, eps %.1e' % (ba, bb, float(ba), float(bb), n1, n2, float(eps)))
    return nodes
