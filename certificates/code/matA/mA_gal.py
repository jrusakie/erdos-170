# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_gal.py -- COMPUTER-CHECKED (arb): the 1D data that determine every Galerkin entry of the kernel of (C) on the aligned grid.
   tau_v[k]  = sig_lam[ v/(2 m l0) ](k t)          v = 1 - m W~ (W~=0 on [0,b~), w~ on [b~,1])        k=0..n-1
   tau_Y[k]  = sig_lam[ Y~(|.|)/(2 l0) ](k t)                                                     k=0..n-1
   tau_B[k]  = sig_0 [ (1/2) e^{-lam|.|/2} 1_{|.|>=b} ](k t)                                     k=0..n-1
   tau_K[k]  = (1/t) sig_0[ K_s ](k t)   (closed form, sine integral)                             k=0..n-1
   eta_h[k], eta_p[k] = sig_lam[ h~ ](S_k), sig_lam[ p~ ](S_k),  S_k = 2 c_0 + k t                k=0..2n-2
   Ex[p] = exp(-lam (c_p - b)/2),  ch[k] = cosh(lam k t/2)
Galerkin entries (orthonormal cell basis):  V_pq = Ex_p Ex_q tau_v[|p-q|]/t,  Y_pq = Ex_p Ex_q tau_Y[|p-q|]/t,  B_pq = tau_B[|p-q|]/t,
   Ks_pq = tau_K[|p-q|],  H_pq = ch[|p-q|] eta_h[p+q]/t,  P_pq = ch[|p-q|] eta_p[p+q]/t.
usage: mA_gal.py N      -> data/matA/gal_N.json  (mid and radius of every number)"""
import sys, time, json, math
sys.path.insert(0, 'code/matA')
from mA_arb import *

def tau_toeplitz(F, G, lam, supf, extra_exp=None):
    """sig_lam[F](k t), k=0..n-1, F even (given on [0,1]); cells [jt,(j+1)t]"""
    t, n = G.t, G.n; mu = []
    for j in range(n):
        x0 = j * t
        ex = expoly(extra_exp, x0, d=t) if extra_exp is not None else None
        mu.append(moments(F, x0, t, TAY, ex))
    out = [arb(2) * sig_from_moments([arb(0)] * (TAY + 1), mu[0], t, lam, supf)]          # k=0: two right halves (F even)
    for k in range(1, n): out.append(sig_from_moments(mu[k - 1], mu[k], t, lam, supf))
    return out

def eta_hankel(F, G, lam, supf):
    t, n = G.t, G.n; mu = []
    for j in range(2 * n):
        x0 = 2 * G.c0 + (j - 1) * t; mu.append(moments(F, x0, t, TAY))
    return [sig_from_moments(mu[k], mu[k + 1], t, lam, supf) for k in range(2 * n - 1)]

def Ks_closed(G, R):
    """tau_K[k] = (1/t)[KK2((k+1)t) - 2 KK2(kt) + KK2((k-1)t)], KK2'' = K_s (band part of K_floor) ; also returns ke, Om, s0"""
    s0 = arb(V0).sqrt(); Om = (arb(THETA) / arb(V0)).sqrt(); ke = arb(THETA).sqrt().cos()**2; pi = arb.pi()
    def P2(z):                                   # z Si(Om z) + cos(Om z)/Om   (second primitive of sin(Om z)/z, up to affine terms)
        return z * (Om * z).si() + (Om * z).cos() / Om
    def KK2(z):
        z = arb(z); return ((arb(1) / 2 - ke) * P2(z) + (P2(z + 2 * s0) + P2(z - 2 * s0)) / 4) / pi
    t = G.t; vals = [KK2(k * t) for k in range(-1, G.n + 1)]
    return [(vals[k + 2] - 2 * vals[k + 1] + vals[k]) / arb(t) for k in range(G.n)], ke, Om, s0

def pack(L): return [[float(x.mid()), float(x.rad())] for x in L]

if __name__ == '__main__':
    N = int(sys.argv[1]); t0 = time.time()
    R = Ref(); G = Grid(R, N); t, n = G.t, G.n; lam = LAM; b = R.b
    print('N %d: t=%.6e n=%d J=%d Jt-.055=%.3e I\'=[%.6f,%.6f]' % (N, float(t), n, G.J, float(G.J * t - DL), float(G.E[0]), float(G.E[-1])), flush=True)
    m = R.m
    # v/(2 m l0) on [0,1]
    cv = 1 / (2 * m * arb(L0))
    Fv = PW([fmpq(0)] + R.P, [arb_poly([cv])] + [(arb_poly([1]) - q * m) * cv for q in R.w.f])
    tau_v = tau_toeplitz(Fv, G, lam, supf=5.83 * 1.06); print(' tau_v %.1fs' % (time.time() - t0), flush=True)
    FY = PW([fmpq(0)] + R.P, [arb_poly([0])] + [q * (1 / (2 * arb(L0))) for q in R.Y.f])
    tau_Y = tau_toeplitz(FY, G, lam, supf=6. / .11); print(' tau_Y %.1fs' % (time.time() - t0), flush=True)
    FB = PW([b, R.one], [arb_poly([arb(1) / 2])])
    tau_B = tau_toeplitz(FB, G, 0, supf=1., extra_exp=-lam / 2); print(' tau_B %.1fs' % (time.time() - t0), flush=True)
    eta_h = eta_hankel(R.h, G, lam, supf=1.6); print(' eta_h %.1fs' % (time.time() - t0), flush=True)
    eta_p = eta_hankel(R.p, G, lam, supf=5.3); print(' eta_p %.1fs' % (time.time() - t0), flush=True)
    tau_K, ke, Om, s0 = Ks_closed(G, R); print(' tau_K %.1fs' % (time.time() - t0), flush=True)
    Ex = [(-arb(lam) * arb(G.E[p] + t / 2 - b) / 2).exp() for p in range(n)]
    ch = [(arb(lam) * arb(k * t) / 2).cosh() for k in range(n)]
    out = dict(N=N, t=[int(t.p), int(t.q)], J=G.J, n=n, E0=float(G.E[0]), En=float(G.E[-1]), ke=[float(ke.mid()), float(ke.rad())],
               tau_v=pack(tau_v), tau_Y=pack(tau_Y), tau_B=pack(tau_B), tau_K=pack(tau_K), eta_h=pack(eta_h), eta_p=pack(eta_p), Ex=pack(Ex), ch=pack(ch),
               maxrad=max(float(x.rad()) for L in (tau_v, tau_Y, tau_B, tau_K, eta_h, eta_p, Ex, ch) for x in L))
    json.dump(out, open(OUT + 'gal_%d.json' % N, 'w'))
    print('done %.1fs, max radius %.2e' % (time.time() - t0, out['maxrad']), flush=True)
