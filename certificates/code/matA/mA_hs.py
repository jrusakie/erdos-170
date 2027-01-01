# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_hs.py -- COMPUTER-CHECKED (arb 1D enclosures + float64 interval arithmetic widened outward):
 (i)  H(a1,al) >= ||d_x c||_{HS(I'xI')}, d_x c = piecewise x-derivative of the integral kernel c of Q_C (v, Hankel, B, Y parts; NOT K_floor, NOT the rank two):
        d_x c = A0(s) E(r) + S(s) h(r) + Cc(s) h'(r) + al [A1(s) E(r) + S(s) p(r) + Cc(s) p'(r)] + B2(s)/a1 ,  s=x-y, r=x+y,
        A0 = (v' - (lam/2) v)/(2 m l0), A1 = (sgn(s) Y'(|s|) - (lam/2) Y(|s|))/(2 l0), E = e^{-lam(r/2-b)}, S = (lam/2) sinh(lam s/2), Cc = cosh(lam s/2),
        B2 = -(lam/8) sgn(s) e^{-lam|s|/2} 1_{|s|>=b}
      HS^2 <= sum over a grid of MxM squares of area * (sup of |d_x c| on the square)^2, sup from interval enclosures (squares straddling a jump line
      get the union of both one-sided values).
 (ii) the jumps of c across its lines of discontinuity: |x-y|=b (v, Y, B together) and x+y=1 (Hankel), sup over the lines inside I'xI'.
usage: mA_hs.py N M   (writes data/matA/hs_N.json)"""
import sys, math, json, time
sys.path.insert(0, 'code/matA')
import numpy as np
from mA_arb import *
from core import enclose
U = 2.0**-53
def dn(x): return np.nextafter(float(x), -np.inf)
def upf(x): return np.nextafter(float(x), np.inf)

def enc_pw(F, lo, hi, outside=0):
    """(lower, upper) floats with F([lo,hi]) inside; F a PW (0 outside its support unless outside given)"""
    L, H = math.inf, -math.inf
    if lo < F.P[0] or hi > F.P[-1]: L, H = min(L, outside), max(H, outside)
    a_, b_ = max(lo, F.P[0]), min(hi, F.P[-1])
    if a_ < b_:
        pts = [a_] + [q for q in F.P if a_ < q < b_] + [b_]
        for x1, x2 in zip(pts[:-1], pts[1:]):
            i = F.piece((x1 + x2) / 2); e = enclose(F.f[i], arb((x1 - F.c[i]) / F.r[i]), arb((x2 - F.c[i]) / F.r[i]))
            L = min(L, dn(e.lower())); H = max(H, upf(e.upper()))
    return L, H

def run(N, M, corners):
    R = Ref(); G = Grid(R, N); b = R.b; m = R.m; lam = LAM; l0 = arb(L0); P = R.P
    E0, En = G.E[0], G.E[-1]; Lq = En - E0; hh = Lq / M
    c2ml0 = 1 / (2 * m * l0); half = arb(lam) / 2
    # A0+ (s>=0) and A0- (=A0(-s), s>=0) on [0,1]; A1+, A1-
    zero = arb_poly([0]); cst = arb_poly([-half * c2ml0])
    A0p = PW([fmpq(0)] + P, [cst] + [(-qd * m - half * (arb_poly([1]) - q * m)) * c2ml0 for q, qd in zip(R.w.f, R.wp.f)])
    A0m = PW([fmpq(0)] + P, [cst] + [(qd * m - half * (arb_poly([1]) - q * m)) * c2ml0 for q, qd in zip(R.w.f, R.wp.f)])
    Yd = R.Y.der(); c2l0 = 1 / (2 * l0)
    A1p = PW([fmpq(0)] + P, [zero] + [(qd - q * half) * c2l0 for q, qd in zip(R.Y.f, Yd.f)])
    A1m = PW([fmpq(0)] + P, [zero] + [(-qd - q * half) * c2l0 for q, qd in zip(R.Y.f, Yd.f)])
    def enc_s(F_p, F_m, s1, s2):       # function of s given by F_p on s>=0, F_m(-s) on s<0
        L, H = math.inf, -math.inf
        if s2 > 0:
            l, h_ = enc_pw(F_p, max(s1, fmpq(0)), s2); L, H = min(L, l), max(H, h_)
        if s1 < 0:
            l, h_ = enc_pw(F_m, max(-s2, fmpq(0)), -s1); L, H = min(L, l), max(H, h_)
        return L, H
    T0 = time.time(); K = 2 * M - 1
    sA0 = np.zeros((K, 2)); sA1 = np.zeros((K, 2)); sS = np.zeros((K, 2)); sC = np.zeros((K, 2)); sB = np.zeros((K, 2))
    for kk in range(K):
        k = kk - (M - 1); s1, s2 = (k - 1) * hh, (k + 1) * hh
        sA0[kk] = enc_s(A0p, A0m, s1, s2); sA1[kk] = enc_s(A1p, A1m, s1, s2)
        a1_, a2_ = arb(s1), arb(s2)
        sS[kk] = (dn((half * (half * a1_).sinh()).lower()), upf((half * (half * a2_).sinh()).upper()))
        c1_, c2_ = (half * a1_).cosh(), (half * a2_).cosh(); cmin = arb(1) if (s1 < 0 < s2) else c1_.min(c2_)
        sC[kk] = (dn(cmin.lower()), upf(c1_.max(c2_).upper()))
        # B2 = -(lam/8) sgn(s) e^{-lam|s|/2} 1_{|s|>=b}: monotone pieces; enclose by evaluating at the relevant points
        vals = [0.] if (s1 < b and s2 > -b) else []
        for z in [s1, s2] + [x for x in (b, -b) if s1 <= x <= s2]:
            if abs(z) >= b or z in (b, -b):
                az = abs(z); v_ = -(arb(lam) / 8) * (-half * arb(az)).exp() * (1 if z > 0 else -1)
                vals += [float(v_.lower()), float(v_.upper())]
        sB[kk] = (dn(min(vals)), upf(max(vals)))
    print('  s-enclosures %.1fs' % (time.time() - T0), flush=True)
    rE = np.zeros((K, 2)); rh = np.zeros((K, 2)); rhp = np.zeros((K, 2)); rp = np.zeros((K, 2)); rpp = np.zeros((K, 2))
    for ll in range(K):
        r1, r2 = 2 * E0 + ll * hh, 2 * E0 + (ll + 2) * hh
        e1 = (-arb(lam) * (arb(r1) / 2 - arb(b))).exp(); e2 = (-arb(lam) * (arb(r2) / 2 - arb(b))).exp()
        rE[ll] = (dn(e2.lower()), upf(e1.upper()))
        rh[ll] = enc_pw(R.h, r1, r2); rhp[ll] = enc_pw(R.hp, r1, r2); rp[ll] = enc_pw(R.p, r1, r2); rpp[ll] = enc_pw(R.D.p.der(), r1, r2)
    print('  r-enclosures %.1fs' % (time.time() - T0), flush=True)
    i, j = np.indices((M, M)); kidx = i - j + (M - 1); lidx = i + j
    def mul(x, y):
        p = np.stack([x[..., 0] * y[..., 0], x[..., 0] * y[..., 1], x[..., 1] * y[..., 0], x[..., 1] * y[..., 1]])
        lo, hi = p.min(0), p.max(0); w = 4 * U * np.maximum(np.abs(lo), np.abs(hi)) + 1e-300; return np.stack([lo - w, hi + w], -1)
    def add(x, y):
        lo, hi = x[..., 0] + y[..., 0], x[..., 1] + y[..., 1]; w = 2 * U * np.maximum(np.abs(lo), np.abs(hi)) + 1e-300; return np.stack([lo - w, hi + w], -1)
    def scal(c, x):
        lo, hi = (c * x[..., 0], c * x[..., 1]) if c >= 0 else (c * x[..., 1], c * x[..., 0]); w = 2 * U * np.maximum(np.abs(lo), np.abs(hi)) + 4 * U * abs(c) * np.maximum(np.abs(x[..., 0]), np.abs(x[..., 1])); return np.stack([lo - w, hi + w], -1)
    base = add(add(mul(sA0[kidx], rE[lidx]), mul(sS[kidx], rh[lidx])), mul(sC[kidx], rhp[lidx]))
    lin = add(add(mul(sA1[kidx], rE[lidx]), mul(sS[kidx], rp[lidx])), mul(sC[kidx], rpp[lidx]))
    hhf = upf(arb(hh).upper()); out = {}
    for (a1, al) in corners:
        a1q, alq = Q(a1), Q(al)
        tot = add(add(base, scal(float(alq), lin)), scal(float(1 / a1q), sB[kidx]))
        Um = np.maximum(np.abs(tot[..., 0]), np.abs(tot[..., 1]))
        hs2 = float(np.sum(Um**2)) * hhf**2 * (1 + 4 * M * M * U) * (1 + 1e-12)
        # numerical (midpoint) value for comparison
        mid = (tot[..., 0] + tot[..., 1]) / 2; hsn = math.sqrt(float(np.sum(mid**2))) * float(hh)
        out['%s,%s' % (a1, al)] = dict(HS_upper=math.sqrt(hs2) * (1 + 1e-12), HS_mid=hsn)
        print('  corner a1=%s al=%s: ||d_x c||_HS <= %.5f  (midpoint value %.5f)' % (a1, al, math.sqrt(hs2), hsn), flush=True)
    return out, G, R

def jumps(G, R, corners):
    """sup over the lines of the jump of c: |x-y|=b (v,Y,B) and x+y=1 (Hankel); plus a bound for all tiny jumps of the approximants"""
    b, lam, l0 = R.b, LAM, arb(L0); E0, En = G.E[0], G.E[-1]
    Yb = R.Y.at(b); wb = R.wb; out = {}
    Emax = (-arb(lam) * (arb(2 * E0 + b) / 2 - b)).exp(); Emin = (-arb(lam) * (arb(2 * En - b) / 2 - b)).exp()
    eb = (-arb(lam) * arb(b) / 2).exp()
    for (a1, al) in corners:
        a1q, alq = arb(Q(a1)), arb(Q(al))
        J = lambda E: -(wb - alq * Yb) / (2 * l0) * E + eb / (4 * a1q)       # jump crossing |s|=b outward: v: -w(b)/(2l0) E ; Y: al Y(b+)/(2l0) E ; B: e^{-lam b/2}/(4a1)
        Jl = float(up(J(Emax)).max(up(J(Emin))))
        g1 = 1 / R.a - alq / R.a**2; JH = float(up(g1 * (arb(lam) * arb(1 - 2 * E0) / 2).cosh()))
        # tiny jumps: Y~ at its 12 internal breaks (|jump| <= 2e-14, see Y.json) on 2 lines each, weight |al|/(2l0) Emax; w~,h~,p~ jumps (<1e-32)
        tiny = 2 * 12 * 2e-14 * float(abs(Q(al))) / (2 * .055) * float(up(Emax)) + 1e-25
        out['%s,%s' % (a1, al)] = dict(Jl=Jl, JH=JH, Jsum=2 * Jl + JH + tiny)
    return out

def Bstuff(G, R):
    """for res: HS of d_x of the B kernel (1/2)e^{-lam|s|/2}1_{|s|>=b} on I'xI' (closed form) and its jump"""
    b, lam = R.b, arb(LAM); L = arb(G.E[-1] - G.E[0])
    # HS^2 = (lam/4)^2 * 2 int_b^L (L-s) e^{-lam s} ds
    def F(s): return -(L - s) * (-lam * s).exp() / lam + (-lam * s).exp() / lam**2     # antiderivative of (L-s)e^{-lam s}
    hs2 = (lam / 4)**2 * 2 * (F(L) - F(arb(b)))
    return dict(HS=float(up(hs2.sqrt())), jump=float(up((-lam * arb(b) / 2).exp() / 2)))

if __name__ == '__main__':
    N, M = int(sys.argv[1]), int(sys.argv[2])
    corners = [('0.6219', '-0.0048'), ('0.6219', '0.0071'), ('0.6303', '-0.0048'), ('0.6303', '0.0071')]
    out, G, R = run(N, M, corners); J = jumps(G, R, corners); B = Bstuff(G, R)
    for k in out: out[k].update(J[k]); print('  %s: J_l %.5f J_H %.5f Jsum %.5f' % (k, J[k]['Jl'], J[k]['JH'], J[k]['Jsum']))
    print('  B kernel: HS of d_x B <= %.5f, jump %.5f' % (B['HS'], B['jump']))
    json.dump(dict(N=N, M=M, corners=out, B=B), open(OUT + 'hs_%d.json' % N, 'w'), indent=1)
