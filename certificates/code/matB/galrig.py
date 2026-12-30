# Erdos Problem 170, certificate package.  Piece matB: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matB/galrig.py -- COMPUTER-CHECKED (arb ball arithmetic, 300 bits): the Galerkin blocks of every kernel term of (C) in the space S of
discontinuous piecewise polynomials of degree <= 1 on the uniform mesh  x_k = b~ + k t,  t = (1-b~)/N,  k = -k1..N+k2  (I' = [x_{-k1}, x_{N+k2}] contains I).

Basis on cell p (centre c_p): l_i(x-c_p), l_i(s) = sqrt((2i+1)/t) P_i(2s/t).  For a kernel  e^{ka x} g(x -+ y) e^{kb y}  the (p,q) block is
    e^{ka c_p + kb c_q} * E_ij(shift),  shift = c_p - c_q (Toeplitz, '-') or c_p + c_q (Hankel, '+'),
    E_ij(shift) = int int g(shift + s -+ s') w_i(s) w'_j(s') ds ds' = t * int_{-1}^{1} g(shift + t rho) Psi_ij(rho) drho,
    w_i = e^{ka s} l_i(s), w'_j = e^{kb s} l_j(s),  Psi_ij = (exact) correlation of the local shapes: a polynomial in rho on [-1,0] and on [0,1]
    (the exponentials are replaced by Taylor polynomials of degree NE-1; the truncation is added to the radius).
g is either a piecewise polynomial with exact rational breaks (then g(shift + t rho) is an exact polynomial on each side of a break, and the
integral is EXACT up to ball rounding), or an exponential / sinc combination (Taylor polynomial + Lagrange remainder in the radius).
Output: data/matB/gal_N{N}_all.npz with midpoints and radii (float64, radii rounded up) of every E array (phi vectors: galphi.py)."""
import sys, json, time, math
import numpy as np
sys.path.insert(0, 'code/refaudit')
from data import *                                  # load, PW, even, arb, arb_poly, fmpq, ctx, frac, up, hi, lo
from flint import arb_series, fmpz
sys.path.insert(0, 'code/matB')
from yrig import load_Y
OUT = 'data/matB/'
ctx.prec = 300; ctx.cap = 120                       # cap: arb_series operations (sin, division) truncate at ctx.cap terms
NE = 10                                              # Taylor degree+1 of the exponentials on a cell
LAM = 4; L0 = fmpq(55, 1000); THETA = fmpq(95, 100); V0 = fmpq(163, 10 ** 7)
MSTAR = arb('1.561017821103299203438135867850355403581919') + arb(0, arb('1e-40'))    # m* (refaudit-01: error < 3.2e-43)

def fl_mid(x): return float(arb(x).mid())
def fl_rad(x): return float(arb(x).rad()) * (1 + 1e-12) + 1e-300

# ------------------------------------------------------------------ local shapes and Psi
def legP(i):
    P = [arb_poly([1]), arb_poly([0, 1])]
    for n in range(1, i): P.append((arb_poly([0, 2 * n + 1]) * P[n] - P[n - 1] * n) * arb(fmpq(1, n + 1)))
    return P[i]
def exp_trunc(c):                                    # sum_{n<NE} (c x)^n/n!  as arb_poly in x
    return arb_poly([arb(c) ** n / math.factorial(n) for n in range(NE)])
def compose_lin(q, a0, a1):                          # q(a0 + a1 x)
    return q(arb_poly([a0, a1]))
def Psi_hat(i, j, ka, kb, kind, t):
    """(Pm, Pp): Psi_ij(rho) on [-1,0] and [0,1] (dimensionless), and the truncation bound eps (|Psi - Psi_trunc| <= eps)."""
    if kind == '-': A = (ka + kb) * arb(t) / 2; C = -kb * arb(t)
    else:           A = (ka - kb) * arb(t) / 2; C = kb * arb(t)
    al = legP(i) * exp_trunc(A)                                          # alpha(sigma)
    Pj = legP(j); sg = 1 if kind == '-' else -1                          # P_j(sg*sigma + c*rho), c = -2 sg
    # beta_e(rho): coefficient of sigma^e in P_j(sg*sigma - 2 sg rho)
    cj = Pj.coeffs(); deg = len(cj) - 1; beta = [arb_poly([0]) for _ in range(deg + 1)]
    for c_, coef in enumerate(cj):
        for e in range(c_ + 1):                                          # (sg s - 2 sg r)^c_ = sum_e C(c_,e) (sg s)^e (-2 sg r)^(c_-e)
            beta[e] += arb_poly([0] * (c_ - e) + [coef * math.comb(c_, e) * (sg ** e) * ((-2 * sg) ** (c_ - e))])
    ac = al.coeffs(); gam = {}
    for e1, a_ in enumerate(ac):
        for e, bp in enumerate(beta): gam[e1 + e] = gam.get(e1 + e, arb_poly([0])) + bp * a_
    pref = arb(2 * i + 1).sqrt() * arb(2 * j + 1).sqrt() / 2; EC = exp_trunc(C)
    out = []
    for half in (-1, 1):
        if half < 0: lo_, hi_ = arb_poly([-1]), arb_poly([1, 2])         # rho in [-1,0]: sigma in [-1, 2rho+1]
        else:        lo_, hi_ = arb_poly([-1, 2]), arb_poly([1])         # rho in [0,1] : sigma in [2rho-1, 1]
        S = arb_poly([0]); hp, lp = hi_, lo_
        for E_ in range(max(gam) + 1):
            if E_ in gam: S += gam[E_] * (hp - lp) * arb(fmpq(1, E_ + 1))
            hp, lp = hp * hi_, lp * lo_
        out.append(S * EC * pref)
    a_, c_ = abs(float(arb(A).mid())) + 1e-30, abs(float(arb(C).mid())) + 1e-30
    dA = a_ ** NE / math.factorial(NE) * math.exp(a_); dC = c_ ** NE / math.factorial(NE) * math.exp(c_)
    eps = 3.1 * (dA + dC + dA * dC) * 1.01
    return out[0], out[1], eps

# ------------------------------------------------------------------ 1-D functions
class PWfun:
    """piecewise polynomial (core.PW) used as g; exact"""
    def __init__(s, F, name): s.F = F; s.name = name; s.P = F.P
    def pieces_for(s, sh, t):
        lo_, hi_ = sh - t, sh + t; br = [q for q in s.P if lo_ < q < hi_]
        assert len(br) <= 1, (s.name, float(sh), [float(q) for q in br])
        assert s.P[0] <= lo_ and hi_ <= s.P[-1], (s.name, float(lo_), float(hi_))
        if not br: k = s.F.piece(sh); return [(None, k)]
        q = br[0]; k = s.P.index(q); return [(q, k - 1), (q, k)]
    def taylor(s, k, sh, t):                         # exact polynomial G(rho) = g_k(sh + t rho), radius 0
        F = s.F; z0 = arb((sh - F.c[k]) / F.r[k]); z1 = arb(t / F.r[k]); return compose_lin(F.f[k], z0, z1), 0.

class ExpFun:
    """g(u) = A*sgn(u)^par * e^{-mu|u|} for |u| > b~, 0 for |u| < b~  (beta and beta')"""
    def __init__(s, Acoef, mu, par, bq, name, K=24): s.A, s.mu, s.par, s.bq, s.name, s.K = arb(Acoef), arb(mu), par, bq, name, K; s.P = [-bq, bq]
    def pieces_for(s, sh, t):
        lo_, hi_ = sh - t, sh + t; br = [q for q in s.P if lo_ < q < hi_]; assert len(br) <= 1
        side = lambda x: -1 if x < -s.bq else (0 if x < s.bq else 1)
        if not br: return [(None, side(sh))]
        q = br[0]; return [(q, side(q - t / 2)), (q, side(q + t / 2))]   # t/2 < distance between breaks
    def taylor(s, k, sh, t):
        if k == 0: return arb_poly([0]), 0.
        sg = 1 if k > 0 else -1; c = s.A * (sg ** s.par)                 # g = c * e^{-mu*sg*u} on this side
        e0 = (-s.mu * sg * arb(sh)).exp(); ser = arb_poly([(-s.mu * sg * arb(t)) ** n / math.factorial(n) for n in range(s.K)])
        # Lagrange remainder of the expansion at rho = 0 (the intermediate point may lie anywhere in [sh-t, sh+t], also beyond the break):
        # |g^{(K)}| <= |c| mu^K e^{-mu*sg*u} <= |c| mu^K e^{-mu*(|sh|-t)}   (sg*u >= |sh|-t on the interval; sg = sign of the side, sg*sh = |sh| there)
        near = abs(float(arb(sh).mid())) - float(t) * 1.0000001
        M = float(abs(c).upper()) * float(arb(s.mu).upper()) ** s.K * math.exp(-float(arb(s.mu).lower()) * near)
        return ser * (e0 * c), M * float(t) ** s.K / math.factorial(s.K)

class SincFun:
    """g(u) = sgn * sum_l c_l S^{(der)}(u + d_l), S(u) = sin(Om u)/u (entire; S(u) = int_0^Om cos(xi u) dxi, so |S^{(n)}| <= Om^{n+1}/(n+1))"""
    def __init__(s, coefs, shifts, Om, sgn_der, der, name, K=26):
        s.c = [arb(x) for x in coefs]; s.d = [arb(x) for x in shifts]; s.Om = arb(Om); s.der = der; s.sgn = sgn_der; s.name = name; s.K = K; s.P = []
    def pieces_for(s, sh, t): return [(None, 0)]
    def term(s, u0, t):
        """(poly in rho, err): |S^{(der)}(u0 + t rho) - poly(rho)| <= err for rho in [-1,1]"""
        Om = s.Om; tt = arb(t); der = s.der; Omf = float(Om.upper()); tf = float(t)
        if abs(float(arb(u0).mid())) > 3 * tf:
            n = s.K + der                                                # Taylor polynomial (exact coefficients) of S(u0+t rho) to n terms
            ser = arb_series([Om * u0, Om * tt], prec=n).sin() / arb_series([u0, tt], prec=n); G = arb_poly(ser.coeffs())
            for _ in range(der): G = G.derivative() * (arb(1) / tt)      # -> Taylor polynomial of S^{(der)} to K terms
            err = Omf ** (s.K + der + 1) / (s.K + der + 1) * tf ** s.K / math.factorial(s.K)
            return arb_poly(G.coeffs()[:s.K]), err * 1.01
        # |u0| <= 3t, |u| <= 4t: S = Om sum_j (-1)^j (Om u)^{2j}/(2j+1)!  truncated at j < J; the derivatives of the tail are bounded below
        J = 40; v = arb_poly([Om * u0, Om * tt]); v2 = v * v; acc = arb_poly([0]); pw = arb_poly([1])
        for j_ in range(J): acc += pw * (arb(-1) ** j_ / math.factorial(2 * j_ + 1)); pw = pw * v2
        G = acc * Om
        for _ in range(der): G = G.derivative() * (arb(1) / tt)
        X = 4 * Omf * tf; assert X * X <= (2 * J - der + 1) * (2 * J - der + 2) / 2     # tail terms decrease by a factor <= 1/2
        err = Omf ** (der + 1) * 2 * X ** (2 * J - der) / math.factorial(2 * J - der)
        return G, err * 1.01
    def taylor(s, k, sh, t):
        G = arb_poly([0]); rad = 0.
        for c, dd in zip(s.c, s.d):
            q, e = s.term(arb(sh) + dd, t); G += q * c; rad += float(abs(c).upper()) * e
        return G * s.sgn, rad

# ------------------------------------------------------------------ the 1-D integrals
def E_shift(g, sh, t, Psi):
    """2x2 list of arb: E_ij = t * int g(sh + t rho) Psi_ij(rho) drho"""
    Pm, Pp, eps = Psi
    parts = g.pieces_for(sh, t); out = [[arb(0)] * 2 for _ in range(2)]
    if parts[0][0] is None: segs = [(arb(-1), arb(0), parts[0][1], -1), (arb(0), arb(1), parts[0][1], 1)]
    else:
        rq = (parts[0][0] - sh) / t; r_ = arb(rq); kL, kR = parts[0][1], parts[1][1]; segs = []
        cuts = sorted({fmpq(-1), fmpq(0), fmpq(1), rq})
        for u, v in zip(cuts[:-1], cuts[1:]):
            mid = (u + v) / 2; segs.append((arb(u), arb(v), kL if mid < rq else kR, -1 if mid < 0 else 1))
    Gs = {}; rad = 0.; gsup = 0.
    for (_, _, k, _) in segs:
        if k not in Gs:
            G, rr = g.taylor(k, sh, t); Gs[k] = G; rad = max(rad, rr)
            gsup = max(gsup, float(abs(G(arb(0, 1))).upper()) + rr)
    for i in range(2):
        for j in range(2):
            acc = arb(0)
            for (u, v, k, hf) in segs:
                Q = (Gs[k] * (Pm[i][j] if hf < 0 else Pp[i][j])).integral(); acc += Q(v) - Q(u)
            out[i][j] = acc * arb(t) + arb(0, 1) * arb(float(t) * (2 * 3.1 * rad + 2 * gsup * eps[i][j]) * 1.01)
    return out

def Psi_all(ka, kb, kind, t):
    Pm = [[None] * 2 for _ in range(2)]; Pp = [[None] * 2 for _ in range(2)]; ep = [[0.] * 2 for _ in range(2)]
    for i in range(2):
        for j in range(2): Pm[i][j], Pp[i][j], ep[i][j] = Psi_hat(i, j, ka, kb, kind, t)
    return Pm, Pp, ep

def run_toeplitz(g, shifts, t, Psi, tag):
    mid = np.zeros((len(shifts), 2, 2)); rad = np.zeros((len(shifts), 2, 2)); t0 = time.time()
    for n_, sh in enumerate(shifts):
        E = E_shift(g, sh, t, Psi)
        for i in range(2):
            for j in range(2): mid[n_, i, j] = fl_mid(E[i][j]); rad[n_, i, j] = fl_rad(E[i][j])
    print('  %-4s %5d shifts  max|E| %.3e  max rad %.2e  (%.1f s)' % (tag, len(shifts), np.abs(mid).max(), rad.max(), time.time() - t0), flush=True)
    return mid, rad

if __name__ == '__main__':
    N = int(sys.argv[1]); what = sys.argv[2] if len(sys.argv) > 2 else 'all'
    t0 = time.time(); D = load(); a, bq, h, w, p, one = D.a, D.b, D.h, D.w, D.p, D.one
    Y = load_Y(D); t = (1 - bq) / N
    k1 = int(math.ceil(float(fmpq(55, 1000) / t) - 1e-12));  assert k1 * t >= fmpq(55, 1000) and (k1 - 1) * t < fmpq(55, 1000)
    k2 = k1; L = bq - k1 * t; R = 1 + k2 * t; nc = N + k1 + k2
    print('N %d t %.8f k1 %d nc %d I\'=[%.6f, %.6f]' % (N, float(t), k1, nc, float(L), float(R)), flush=True)
    lam = arb(LAM); m = MSTAR; s0 = arb(V0).sqrt(); Om = (arb(THETA) / arb(V0)).sqrt(); ke = arb(THETA).sqrt().cos() ** 2; ca = arb(1) / 2 - ke
    pi = arb.pi()
    # functions
    W = even(w); one_pw = PW([fmpq(-1), fmpq(1)], [arb_poly([1])])
    from data import add as pwadd
    vPW = pwadd(one_pw, W, -m)                                    # v = 1 - m W  on [-1,1]
    YePW = even(Y)
    dvPW = W.der().scale(-m)                                      # v'
    V1PW = pwadd(dvPW, vPW, -lam / 2)                             # v' - (lam/2) v
    Y1PW = pwadd(YePW.der(), YePW, -lam / 2)                      # Y_e' - (lam/2) Y_e
    hz = PW(h.P + [fmpq(22, 10)], h.f + [arb_poly([0])]); pz = PW(p.P + [fmpq(22, 10)], p.f + [arb_poly([0])])
    h1z = PW(hz.P, [q.derivative() * arb(1 / r_) for q, r_ in zip(hz.f, hz.r)]); p1z = PW(pz.P, [q.derivative() * arb(1 / r_) for q, r_ in zip(pz.f, pz.r)])
    gv, gY, gV1, gY1 = PWfun(vPW, 'v'), PWfun(YePW, 'Ye'), PWfun(V1PW, 'V1'), PWfun(Y1PW, 'Y1')
    gh, gp, gh1, gp1 = PWfun(hz, 'h'), PWfun(pz, 'p'), PWfun(h1z, 'h1'), PWfun(p1z, 'p1')
    gB = ExpFun(arb(1) / 2, lam / 2, 0, bq, 'beta'); gB1 = ExpFun(-lam / 4, lam / 2, 1, bq, 'beta1')
    gK = SincFun([ca / pi, arb(1) / (4 * pi), arb(1) / (4 * pi)], [0, 2 * s0, -2 * s0], Om, 1, 0, 'ks')
    c2s = [(ca * ca + arb(1) / 8) / pi, ca / (2 * pi), ca / (2 * pi), arb(1) / (16 * pi), arb(1) / (16 * pi)]
    gK3 = SincFun(c2s, [0, 2 * s0, -2 * s0, 4 * s0, -4 * s0], Om, -1, 2, 'k3')
    toep_pos = [k * t for k in range(nc)]; toep_all = [k * t for k in range(-(nc - 1), nc)]; hank = [2 * L + (j + 1) * t for j in range(2 * nc - 1)]
    PsiVm = Psi_all(-2, -2, '-', t); Psi00 = Psi_all(0, 0, '-', t); PsiH = Psi_all(2, -2, '+', t)
    res = {}
    jobs = dict(V=(gv, toep_pos, PsiVm), Y=(gY, toep_pos, PsiVm), B=(gB, toep_pos, Psi00), K=(gK, toep_pos, Psi00), K3=(gK3, toep_pos, Psi00),
                V1=(gV1, toep_all, PsiVm), Y1=(gY1, toep_all, PsiVm), B1=(gB1, toep_pos, Psi00),
                Hh=(gh, hank, PsiH), Hp=(gp, hank, PsiH), Hh1=(gh1, hank, PsiH), Hp1=(gp1, hank, PsiH))
    sel = list(jobs) if what == 'all' else what.split(',')
    for nm in sel:
        g, sh, Ps = jobs[nm]; mid, rad = run_toeplitz(g, sh, t, Ps, nm); res[nm + '_mid'] = mid; res[nm + '_rad'] = rad
    np.savez(OUT + 'gal_N%d_%s.npz' % (N, what.replace(',', '_')), **res)
    print('done %.1f s' % (time.time() - t0))
