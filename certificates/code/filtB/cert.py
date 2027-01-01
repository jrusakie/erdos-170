# Erdos Problem 170, certificate package.  Piece filtB: Section 6 and Appendix E; verify.py group(s): kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""cert.py — COMPUTER-CHECKED certificate of (F1) (and rigorous price / moments) for ONE fixed filtB shape.
Shape (units 1/Omega):  A1 = M1inf(x)(1-x^2/c1^2)^3_+ ,  c1 = c/2 ;  A2 = Fej(x)(1-x^2/c^2)^2_+ ;  M_i = A_i/Z_i, Z_i = int A_i ;
  K = (1-eta) M1*M1 + eta M2*M2 ;  Kt_lam(u) = int K-type products with weight e^{lam x}  (Kt_lam(|u|) = e^{lam|u|/2} K_lam(u), main-05 sec. 4).
The shape is used for lam in [lam_lo, lam_hi] (lam = 4 sqrt(V/theta) in these units).  Checked, for all real u:
  (C1) K(u) >= 0 ;  (C2) Kt_lam(|u|) >= 0 ;  (C3) Kt_lam(|u|) <= 1.3 K(u)      for every lam in [lam_lo, lam_hi].
Method (see [filtB-01], section 4):
  * node values of A_i at the exact Gauss-Legendre nodes (ng per cell [kh,(k+1)h]) in arb ball arithmetic (python-flint, 128 bits);
  * K(u_j), Kt(u_j) on u_j = j h by the exact node identity  sum_k sum_m (h/2) w_m A(x_km) A(u_j - x_km)  (u_j - x_km is again a node),
    evaluated in float64 by direct summation (increasing index order, no FFT) with the a-priori bound gamma_n * sum|terms| + input radii;
  * Gauss error per cell <= Cq * max_{disc radius 1}|integrand|,  Cq = h^(2n+1)(n!)^4/((2n+1)((2n)!)^2), via explicit envelopes E_k;
  * between grid points: f >= min(f_j,f_j+1) - h^2/8 sup|f''|, sup|f''| from Cauchy bounds |A'|<=E_k (envelope convolution);
  * lam-range: Kt_lam = K(1+lam u/2) + R_lam, R_lam = int P (e^{lam x}-1-lam x); R2 increasing in lam (M2>=0); |R1_lam - R1_hi| <= Delta1;
  * u >= c: K1 = Kt1 = 0 and M2 >= 0 give (C1)-(C3) analytically (Kt2/K2 <= e^{lam c} <= e^{.22}).
usage: cert.py c eta lam_lo lam_hi [h]      (prints a one-line verdict + margins; writes data/filtB/cert_c<c>.json)"""
import sys, json, time, math
import numpy as np
from fractions import Fraction as Fr
from flint import arb, ctx
sys.path.append('code/refaudit')
import reductions as rb
ctx.prec = 128
U = 2.0**-53
# ---------------- exact data of M1inf ----------------
QA = ['1', '3', '3.12', '2.44', '16.598', '-31.837', '27.276', '19.53']
def polymul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
FQ = polymul(polymul(polymul([Fr(1), Fr(-1)], [Fr(1), Fr(-1)]), [Fr(1), Fr(-1)]), [Fr(s) for s in QA])   # f(s) = (1-s)^3 q(s)
def pder(p): return [i * p[i] for i in range(1, len(p))]
def pval(p, s): return sum(c * s**i for i, c in enumerate(p))
DER = [FQ]
while len(DER[-1]) > 1: DER.append(pder(DER[-1]))
F0 = [pval(d, Fr(0)) for d in DER]; F1 = [pval(d, Fr(1)) for d in DER]          # f^(k)(0), f^(k)(1), k = 0..10
assert F1[0] == F1[1] == F1[2] == 0 and F0[1] == 0
MU = [sum(FQ[i] / (i + 2 * j + 1) for i in range(len(FQ))) for j in range(40)]  # int_0^1 f(s) s^(2j) ds
PI = arb.pi()
def A(fr): return arb(fr.numerator) / arb(fr.denominator)
MUa = [A(m) for m in MU]; F0a = [A(v) for v in F0]; F1a = [A(v) for v in F1]
# (-i)^(n): n mod 4 -> (re, im)
MI = {0: (1, 0), 1: (0, -1), 2: (-1, 0), 3: (0, 1)}
def M1inf_arb(x):
    """x: arb (real).  M1inf(x) = (1/pi) int_0^1 f(s) cos(s x) ds"""
    xm = abs(float(x.mid()))
    if xm < 2.5:
        x2 = x * x; t = arb(1); s = arb(0)
        for j in range(30):
            s += t * MUa[j]
            t = -t * x2 / ((2 * j + 1) * (2 * j + 2))
        s += arb(0, 1e-40)                     # truncation: |x|^60/60! * max|mu| < 1e-40 for |x| < 2.6
        return s / PI
    ix = 1 / x; p = ix; reT = arb(0); imT = arb(0); reS = arb(0)
    for k in range(len(F0)):            # term (-1)^k f^(k) (-i)^(k+1) / x^(k+1)
        sg = -1 if k % 2 else 1; re, im = MI[(k + 1) % 4]
        if F1[k] != 0:
            if re: reT += sg * re * F1a[k] * p
            if im: imT += sg * im * F1a[k] * p
        if F0[k] != 0 and re: reS += sg * re * F0a[k] * p
        p = p * ix
    return (x.cos() * reT - x.sin() * imT - reS) / PI
def Fej_arb(x):
    s = (x / 2).sin(); return 2 * s * s / (PI * x * x)
# ------------- float envelopes (upper bounds) -------------
def _absint_f():
    """upper bound of int_0^1 |f| by interval subdivision (arb)"""
    n = 2000; tot = arb(0)
    for i in range(n):
        b = arb(Fr(2 * i + 1, 2 * n).numerator) / (2 * n) + arb(0, 0.5 / n)   # ball = [i/n, (i+1)/n]
        v = arb(0)
        for cf in reversed(FQ): v = v * b + A(cf)
        tot += abs(v).upper() / n if hasattr(abs(v), 'upper') else abs(v) / n
    return float(tot.upper()) if hasattr(tot, 'upper') else float(tot.mid()) + float(tot.rad())
M1ABS = None
def m1bound():
    global M1ABS
    if M1ABS is None:
        # rigorous: |f| <= enclosure on each subinterval
        n = 4000; tot = 0.0
        for i in range(n):
            b = arb((2 * i + 1)) / (2 * n) + arb(0, 0.5 / n)
            v = arb(0)
            for cf in reversed(FQ): v = v * b + A(cf)
            tot += (abs(float(v.mid())) + float(v.rad())) / n
        M1ABS = tot * (1 + 1e-12) / math.pi
    return M1ABS
AF1 = [abs(float(v)) for v in F1]; AF0 = [abs(float(v)) for v in F0]
GQ = [Fr(0)] + FQ                                   # g(s) = s f(s):  M1inf'(x) = -(1/pi) int_0^1 g(s) sin(s x) ds
GD = [GQ]
while len(GD[-1]) > 1: GD.append(pder(GD[-1]))
AG1 = [abs(float(pval(d, Fr(1)))) for d in GD]; AG0 = [abs(float(pval(d, Fr(0)))) for d in GD]
assert AG1[0] == AG1[1] == AG1[2] == 0
def m1dbound():
    n = 4000; tot = 0.0
    for i in range(n):
        b = arb((2 * i + 1)) / (2 * n) + arb(0, 0.5 / n); v = arb(0)
        for cf in reversed(GQ): v = v * b + A(cf)
        tot += (abs(float(v.mid())) + float(v.rad())) / n
    return tot * (1 + 1e-12) / math.pi
M1D = m1dbound()
def renv_M1(R):
    """real axis: sup_{|x|>=R} |M1inf(x)|  and  sup |M1inf'(x)|"""
    R = np.asarray(R, float); Rs = np.maximum(R, 1e-300)
    with np.errstate(divide='ignore', over='ignore'):
        e = (sum(AF1[k] / rb.power(Rs, k + 1) for k in range(3, len(AF1))) + sum(AF0[k] / rb.power(Rs, k + 1) for k in range(3, len(AF0), 2))) / math.pi
        d = (sum(AG1[k] / rb.power(Rs, k + 1) for k in range(3, len(AG1))) + sum(AG0[k] / rb.power(Rs, k + 1) for k in range(0, len(AG0), 2))) / math.pi
        e = np.where(R > 1.0, e, np.inf); d = np.where(R > 1.0, d, np.inf)
    return np.minimum(m1bound(), e) * (1 + 1e-12), np.minimum(M1D, d) * (1 + 1e-12)
def renv_Fej(R):
    R = np.asarray(R, float); Rs = np.maximum(R, 1e-300)
    with np.errstate(divide='ignore'):
        e = np.where(R > 0.5, 2 / (math.pi * Rs**2), np.inf); d = np.where(R > 0.5, 1 / (math.pi * Rs**2) + 4 / (math.pi * rb.power(Rs, 3)), np.inf)
    return np.minimum(1 / (2 * math.pi), e) * (1 + 1e-12), np.minimum(1 / (6 * math.pi), d) * (1 + 1e-12)
def env_M1(R, Y):
    """sup |M1inf(z)| over |z| >= R, |Im z| <= Y  (vectorised in R)"""
    R = np.asarray(R, float); m1 = m1bound() * rb.nearest('cosh',Y)
    with np.errstate(divide='ignore', over='ignore'):
        Rs = np.maximum(R, 1e-300)
        e1 = sum(AF1[k] / rb.power(Rs, k + 1) for k in range(3, len(AF1))) * rb.nearest('exp',Y) / math.pi
        e0 = sum(AF0[k] / rb.power(Rs, k + 1) for k in range(3, len(AF0), 2)) / math.pi
        ibp = np.where(R > 1.0, e1 + e0, np.inf)
    return np.minimum(m1, ibp) * (1 + 1e-12)
def env_Fej(R, Y):
    R = np.asarray(R, float)
    with np.errstate(divide='ignore'):
        b = np.where(R > 0.5, (1 + rb.nearest('cosh',Y)) / (math.pi * np.maximum(R, 1e-300)**2), np.inf)
    return np.minimum(rb.nearest('cosh',Y) / (2 * math.pi), b) * (1 + 1e-12)
def env_win(xa, xb, cw, q, r):
    """sup |1 - z^2/cw^2|^q over Re z in [xa,xb], |Im z| <= r"""
    xa = np.asarray(xa, float); xb = np.asarray(xb, float)
    mx = np.maximum(np.abs(xa), np.abs(xb)); mn = np.where((xa <= 0) & (xb >= 0), 0., np.minimum(np.abs(xa), np.abs(xb)))
    re = np.maximum(np.abs(cw * cw - mx * mx), np.abs(cw * cw - mn * mn))
    return rb.power((re + r * r + 2 * mx * r) / (cw * cw), q) * (1 + 1e-12)
# ---------------- Gauss nodes ----------------
def gauss(ng):
    g = [None] * ng; w = [None] * ng
    for k in range(ng // 2):
        x, wt = arb.legendre_p_root(ng, k, weight=True)
        g[k] = x; w[k] = wt; g[ng - 1 - k] = -x; w[ng - 1 - k] = wt
    return g, w
class Comp:
    def __init__(s, kind, cw, q, h, ng=8, r=1.0):
        import bl
        s.kind, s.cw, s.q, s.h, s.ng, s.r = kind, cw, q, h, ng, r
        s.N = int(round(cw / h)); assert abs(s.N * h - cw) < 1e-12
        B = bl.get(kind); s.B = B
        g, w = gauss(ng); s.ga, s.wa = g, w
        s.wf = np.array([float(v.mid()) for v in w]); s.gf = np.array([float(v.mid()) for v in g])
        N = s.N; assert h in (0.25, 0.125, 0.5, 0.0625, 1.0); ha = arb(h)
        cwa = arb(cw)
        # window polynomial P(t) = (1-t^2)^q in t = x/cw and its t-derivatives (exact)
        Pt = [Fr(1)]
        for _ in range(q): Pt = polymul(Pt, [Fr(1), Fr(0), Fr(-1)])
        PD = [Pt]
        for _ in range(4): PD.append(pder(PD[-1]) if len(PD[-1]) > 1 else [Fr(0)])
        Pb = [float(sum(abs(cf) for cf in d)) for d in PD]          # sup_{|t|<=1} |P_t^(j)| <= sum |coeff|
        def Pder(j, x):                                              # d^j/dx^j P(x/cw), arb
            t = x / cwa; v = arb(0)
            for cf in reversed(PD[j]): v = v * t + A(cf)
            return v / cwa**j
        val = np.zeros((N, ng)); rad = np.zeros((N, ng)); Zs = arb(0)
        Er = np.zeros(N); Dr = np.zeros(N)
        s.xa = [[None] * ng for _ in range(N)]
        binom = math.comb
        for k in range(N):                         # k >= 0; mirror for k < 0
            for m in range(ng):
                x = ha * k + ha * (1 + g[m]) / 2
                v = B.der(0, x) * Pder(0, x)
                s.xa[k][m] = x
                val[k, m] = float(v.mid()); rad[k, m] = float(v.rad()) * (1 + 1e-15) + abs(val[k, m]) * U + 1e-320
                Zs += v * (ha / 2) * w[m]
            # cell bounds by Taylor at the midpoint (third-order remainder with envelopes)
            xm = ha * k + ha / 2; Rmin = k * h
            Md = [B.der(n, xm) for n in range(4)]; Pdv = [Pder(j, xm) for j in range(4)]
            Ad = [sum((binom(n, i) * Md[i] * Pdv[n - i] for i in range(n + 1)), arb(0)) for n in range(4)]
            aup = [abs(float(a.mid())) + float(a.rad()) for a in Ad]
            Msup = [float(B.renv(n, Rmin)) for n in range(5)]
            # local sup over the cell of |d^j/dx^j P(x/cw)|, P = (1-t)^q (1+t)^q, by Leibniz on the factors in ball arithmetic
            tb = (ha * k + ha / 2) / cwa + arb(0, h / (2 * cw)); om, op = 1 - tb, 1 + tb
            Psup = []
            for j in range(5):
                v = arb(0)
                for i in range(j + 1):
                    if i > q or j - i > q: continue
                    di = (-1)**i * math.factorial(q) // math.factorial(q - i); dj = math.factorial(q) // math.factorial(q - (j - i))
                    v += binom(j, i) * di * dj * om**(q - i) * op**(q - (j - i))
                Psup.append((abs(float(v.mid())) + float(v.rad())) / rb.power(cw, j) * (1 + 1e-12))
            Asup3 = sum(binom(3, i) * Msup[i] * Psup[3 - i] for i in range(4))
            Asup4 = sum(binom(4, i) * Msup[i] * Psup[4 - i] for i in range(5))
            hb = h / 2
            Er[k] = (aup[0] + hb * aup[1] + hb**2 / 2 * aup[2] + hb**3 / 6 * Asup3) * (1 + 1e-12)
            Dr[k] = (aup[1] + hb * aup[2] + hb**2 / 2 * aup[3] + hb**3 / 6 * Asup4) * (1 + 1e-12)
        s.Zsum_half = Zs
        # full arrays: index i = k + N, k = -N..N-1 ; A[-k-1, ng-1-m] = A[k, m]
        s.val = np.vstack([val[::-1, ::-1], val]); s.rad = np.vstack([rad[::-1, ::-1], rad])
        s.Er = np.concatenate([Er[::-1], Er]); s.Dr = np.concatenate([Dr[::-1], Dr])
        kk = np.arange(-N, N)
        s.xf = kk[:, None] * h + h * (1 + s.gf[None, :]) / 2
        # complex envelopes over r-neighbourhoods of cells (only for the Gauss error, Cq ~ 1e-20)
        xa_ = kk * h - r; xb_ = (kk + 1) * h + r
        Rmin = np.where((xa_ <= 0) & (xb_ >= 0), 0., np.minimum(np.abs(xa_), np.abs(xb_)))
        envf = env_M1(Rmin, r) if kind == 1 else env_Fej(Rmin, r)
        s.E = envf * env_win(xa_, xb_, cw, q, r)
        s.xmax = np.maximum(np.abs(kk * h), np.abs((kk + 1) * h))
        n = ng
        s.Cq = h**(2 * n + 1) * math.factorial(n)**4 / ((2 * n + 1) * math.factorial(2 * n)**2 * r**(2 * n)) * (1 + 1e-12)
        s.Z = 2 * Zs + arb(0, s.Cq * float(rb.total(s.E)))
    def moment(s, p):
        """int x^p A (p even) as arb: Gauss sum on k >= 0 doubled + quadrature error"""
        tot = arb(0); ha = arb(s.h)
        for k in range(s.N):
            for m in range(s.ng):
                x = s.xa[k][m]
                tot += x**p * (arb(s.val[s.N + k, m]) + arb(0, s.rad[s.N + k, m])) * (ha / 2) * s.wa[m]
        err = s.Cq * float(rb.total(s.E * rb.power(s.xmax + s.r, p)))
        return 2 * tot + arb(0, err)
def conv_full(a, b): return rb.convolve(a, b)
def comp_arrays(C, lam_hi, Jmax, need_kt=True):
    """raw (un-normalised) values on u_j = j h, j = 0..Jmax:  K (and Kt(lam_hi)) with error bounds; envelope bounds valid on [u_j, u_j+1]:
    S >= sup|K''|, Sp >= sup|K'|, St >= sup|Kt''|, D2 >= sup int |A(u-x)||A(x)| x^2 dx"""
    N, ng, h = C.N, C.ng, C.h
    def coeff(a, b): return rb.convolve(a, b, 2*N - 1, Jmax + 1)
    K = np.zeros(Jmax + 1); Kt = np.zeros(Jmax + 1); AB = np.zeros(Jmax + 1)
    ex = rb.exp(lam_hi * C.xf)
    for m in range(ng):
        mp = ng - 1 - m; wm = (h / 2) * C.wf[m]
        a = C.val[:, m]; b = C.val[:, mp]
        K += wm * coeff(a, b)
        if need_kt: Kt += wm * coeff(a * ex[:, m], b)
        AB += wm * coeff(np.abs(a), np.abs(b))
    # input radii: rad <= U|val| + tau, hence sum (h/2) w (rad_a|b| + |a|rad_b + rad_a rad_b) <= (2U+U^2) AB + tau (2 L1 + 1)
    tau = max(float(np.max(C.rad - U * np.abs(C.val))), 0.0)
    L1 = float(rb.total((h / 2) * C.wf[None, :] * np.abs(C.val)))
    RB = (2 * U + U * U) * AB + tau * (2 * L1 + 1.0) * 1.000001
    nterm = 2 * N * ng + 4 * ng + 10
    gam = nterm * U / (1 - nterm * U)
    eL = rb.nearest('exp',lam_hi * (C.cw + C.r)); eLc = rb.nearest('exp',lam_hi * C.cw)
    E = C.E; QE = C.Cq * coeff(E, E)
    Er, Dr = C.Er, C.Dr
    Emx = np.maximum(Er, np.concatenate([Er[1:], [0.]])); Dmx = np.maximum(Dr, np.concatenate([Dr[1:], [0.]]))
    S = h * coeff(Dr, Dmx) * (1 + 1e-9)
    out = dict(K=K, errK=(gam * AB + RB) * (1 + 1e-9) + QE, S=S)
    if need_kt:
        Spp = h * coeff(Er, Dmx)
        out.update(Kt=Kt, errKt=(gam * AB * eL + RB * eL + AB * eL * 8 * U) * (1 + 1e-9) + QE * eL,
                   St=(S + lam_hi * Spp) * eLc * (1 + 1e-9), D2=h * coeff(Er * C.xmax**2, Emx) * (1 + 1e-9))
    return out
def verify_exp(C, lam_hi):
    """rigorous: binary64 exp(lam x) at the float nodes vs exp(lam x_exact) (arb) on all nodes; returns the worst relative deviation"""
    ex = rb.exp(lam_hi * C.xf); worst = 0.0; la = arb(lam_hi)
    for k in range(C.N):
        for m in range(C.ng):
            i = C.N + k; x = C.xa[k][m]
            for sgn, (ii, mm) in ((1, (i, m)), (-1, (2 * C.N - 1 - i, C.ng - 1 - m))):
                e = (la * x * sgn).exp(); d = abs(arb(ex[ii, mm]) - e) / e
                assert d < 6*U
                worst = max(worst, rb.upper(d))
    return worst
def certify(c, eta, lam_lo, lam_hi, h1=0.125, h2=None, ng=8, verbose=True):
    """(C1)-(C3) on [0,c] (u >= c is analytic).  Component 2 (M2 >= 0) enters through a rigorous LOWER bound of K2 only, and through
    Kt2_lam(u) <= gamma(u) K2(u), gamma(u) = e^{lam u/2} cosh(lam (c - u/2))  (PROVED: M2 >= 0, supp M2 in [-c,c])."""
    t0 = time.time(); c1 = c / 2; h2 = h2 or h1; rr = int(round(h2 / h1)); assert abs(rr * h1 - h2) < 1e-12
    C1 = Comp(1, c1, 3, h1, ng); C2 = Comp(2, c, 2, h2, ng)
    t1 = time.time()
    w1 = verify_exp(C1, lam_hi); assert w1 < 6 * U, w1
    J1 = int(round(c / h1)); J2 = int(round(c / h2))
    R1 = comp_arrays(C1, lam_hi, J1); R2 = comp_arrays(C2, 0.0, J2, need_kt=False)
    t2 = time.time()
    Z1, Z2 = C1.Z, C2.Z
    s1a = 1 / (Z1 * Z1); s2a = 1 / (Z2 * Z2)
    s1 = float(s1a.mid()); s2 = float(s2a.mid()); rs1 = float(s1a.rad()) / s1 + 4 * U; rs2 = float(s2a.rad()) / s2 + 4 * U
    u = np.arange(J1 + 1) * h1; ua, ub = u[:-1], u[1:]
    K1 = R1['K'] * s1; Kt1 = R1['Kt'] * s1
    e1 = R1['errK'] * s1 + np.abs(K1) * rs1 + np.abs(K1) * 8 * U
    et = R1['errKt'] * s1 + np.abs(Kt1) * rs1 + np.abs(Kt1) * 8 * U
    S1 = R1['S'] * s1 * (1 + rs1); St1 = R1['St'] * s1 * (1 + rs1); D2 = R1['D2'] * s1 * (1 + rs1)
    hh1 = h1 * h1 / 8
    lo = lambda Q: np.minimum(Q[:-1], Q[1:])
    F1lo = lo(K1 - e1) - hh1 * S1[:-1]
    F2lo = lo(Kt1 - et) - hh1 * St1[:-1]
    F3 = 1.3 * K1 - Kt1; F3lo = lo(F3 - 1.3 * e1 - et - np.abs(F3) * 8 * U) - hh1 * (1.3 * S1[:-1] + St1[:-1])
    absK1 = np.maximum(np.abs(K1[:-1]) + e1[:-1], np.abs(K1[1:]) + e1[1:]) + hh1 * S1[:-1]
    Delta1 = ((lam_hi**2 - lam_lo**2) / 2) * rb.nearest('exp',lam_hi * c1) * D2[:-1] * (1 + 1e-9)
    dl = (lam_hi - lam_lo) * ub / 2
    # K2 lower bound on fine cells from the coarse grid
    K2 = R2['K'] * s2; e2 = R2['errK'] * s2 + np.abs(K2) * (rs2 + 8 * U); S2 = R2['S'] * s2 * (1 + rs2)
    K2l = K2 - e2; J = np.minimum((ua / h2 + 1e-9).astype(int), J2 - 1); u2 = np.arange(J2 + 1) * h2
    def L2(x, J): t = (x - u2[J]) / h2; return K2l[J] * (1 - t) + K2l[J + 1] * t
    K2lo = np.minimum(L2(ua, J), L2(ub, J)) - (h2 * h2 / 8) * S2[J]
    gam = rb.exp(lam_hi * ub / 2) * rb.cosh(lam_hi * (c - ub / 2)) * (1 + 1e-12)
    m1 = (1 - eta) * F1lo + eta * K2lo
    m2 = (1 - eta) * (F2lo - Delta1 - absK1 * dl) + eta * K2lo
    m3 = (1 - eta) * (F3lo - Delta1 - absK1 * dl) + eta * (1.3 - gam) * K2lo
    floor = eta * K2lo
    ok = bool((m1 > 0).all() and (m2 > 0).all() and (m3 > 0).all() and (K2lo > 0).all())
    def worst(mm):
        i = int(np.argmin(mm / np.maximum(floor, 1e-300))); return float(mm[i] / max(floor[i], 1e-300)), float(ua[i])
    ok = ok and rb.check_mixture(m1, m2, m3, K2lo, F1lo, F2lo, F3lo, Delta1, absK1, dl, gam, eta)
    # eta actually needed by the bounds (smallest eta' making m1,m2,m3 >= 0 cell by cell)
    def need(A_, B_):   # (1-e) A + e B >= 0  <=> e >= -A/(B-A) when A<0
        Am = np.minimum(A_, 0); return float(np.max(np.where(Am < 0, -Am / np.maximum(B_ - A_, 1e-300), 0)))
    en = max(need(F1lo, K2lo), need(F2lo - Delta1 - absK1 * dl, K2lo), need(F3lo - Delta1 - absK1 * dl, (1.3 - gam) * K2lo))
    mu2_1 = C1.moment(2) / Z1; mu2_2 = C2.moment(2) / Z2; mu4_1 = C1.moment(4) / Z1; mu4_2 = C2.moment(4) / Z2
    ea = rb.envelope_weight(c, eta)
    assert abs(ea-arb(eta)) < arb('1e-14')*arb(eta)
    p2 = (1 - ea) * 2 * mu2_1 + ea * 2 * mu2_2
    m4 = (1 - ea) * (2 * mu4_1 + 6 * mu2_1**2) + ea * (2 * mu4_2 + 6 * mu2_2**2)
    up_ = rb.upper
    res = dict(c=c, eta=eta, lam_lo=lam_lo, lam_hi=lam_hi, h1=h1, h2=h2, ng=ng, ok=ok, eta_needed_by_bounds=en,
               worst_C1=worst(m1), worst_C2=worst(m2), worst_C3=worst(m3),
               p21=rb.centred(2 * mu2_1), p22=rb.centred(2 * mu2_2),
               mu2=[up_(mu2_1), up_(mu2_2)], mu4=[up_(mu4_1), up_(mu4_2)],
               p2_upper=up_(p2), m4_upper=up_(m4), Z1=float(Z1.mid()), Z2=float(Z2.mid()),
               t_nodes=t1 - t0, t_conv=t2 - t1, t_total=time.time() - t0)
    if verbose:
        print('c %g eta %.3e lam [%.4e,%.4e] h %g/%g : %s | eta needed by bounds %.2e (x%.2f) | worst margin/floor C1 %.3f@%.1f C2 %.3f@%.1f C3 %.3f@%.1f | p2 <= %.5f int u^4K <= %.4g | %.1fs'%(
            c, eta, lam_lo, lam_hi, h1, h2, 'PASS' if ok else 'FAIL', en, eta / max(en, 1e-300), *res['worst_C1'], *res['worst_C2'], *res['worst_C3'], res['p2_upper'], res['m4_upper'], res['t_total']), flush=True)
    return res
if __name__ == '__main__':
    c, eta, lo, hi = map(float, sys.argv[1:5]); h1 = float(sys.argv[5]) if len(sys.argv) > 5 else 0.125
    h2 = float(sys.argv[6]) if len(sys.argv) > 6 else h1
    r = certify(c, eta, lo, hi, h1, h2)
    json.dump(r, open('data/filtB/cert_c%g.json' % c, 'w'), indent=1)
