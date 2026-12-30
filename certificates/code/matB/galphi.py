# Erdos Problem 170, certificate package.  Piece matB: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matB/galphi.py -- COMPUTER-CHECKED (arb, 300 bits): the coefficients of P phi1, P phi2 in the orthonormal basis of S (mesh of galrig.py),
the norms N1 = |f1|, cross = <L_b, phi1>, N2 = |L_b - cross phi1|, and rigorous upper bounds of |phi_k - P phi_k|^2 = 1 - |a_k|^2.

    f1(x)  = (W_c'(x) + Lam(x) h'(x)) / sqrt(Lam(x))  = e^{-lam(x-b)/2} w'(x)/sqrt(l0) + sqrt(l0) e^{lam(x-b)/2} h'(x)        on [b,1]
    L_b(r) = -(W_c(r-b) - W_c(r))/sqrt(Lam(r)) + sqrt(Lam(r)) (h_c(r+b) - h_c(r))                                               on [b,1]
    W_c(z) = w(z) - w(b) (z >= b), 0 (z < b);  h_c = h on [b,1], 1/a on (1, 1+b];  phi1 = f1/N1,  phi2 = (L_b - cross phi1)/N2.
All functions are the approximants of approx.json (h~ = 1/a~ on [1-b,1], refaudit data.load); b = b~.  Every cell integral is split at the
(shifted) breaks, the polynomial parts are exact, e^{kappa s} is replaced by its Taylor polynomial of degree NE-1 with the remainder in the radius."""
import sys, json, math, time
import numpy as np
sys.path.insert(0, 'code/refaudit')
from data import *
from data import add as pwadd
OUT = 'data/matB/'
ctx.prec = 300
NE = 10; LAM = 4; L0 = fmpq(55, 1000)

def legP(i): return arb_poly([1]) if i == 0 else arb_poly([0, 1])
def shiftPW(F, s): return PW([q + s for q in F.P], F.f)                 # x -> F(x - s)

def cell_poly(terms, u, v, cp, t):
    """terms: list of (F, kappa, coef): f(x) = sum coef e^{kappa (x-b)} F(x).  On [u,v] (inside one piece of every F, inside the cell of
    centre cp) returns (Q, eps, sup): Q arb_poly in s = x - cp, |f - Q| <= eps, sup >= sup|Q| on [u-cp, v-cp]."""
    Q = arb_poly([0]); eps = 0.; m = (u + v) / 2
    for F, ka, coef in terms:
        k = F.piece(m)
        if k is None or not (F.P[k] <= u and v <= F.P[k + 1]): continue
        P_ = F.f[k](arb_poly([arb((cp - F.c[k]) / F.r[k]), arb(1 / F.r[k])]))
        E = arb_poly([arb(ka) ** n / math.factorial(n) for n in range(NE)]); pref = coef * (arb(ka) * arb(cp - bq)).exp()
        Q += P_ * E * pref
        a_ = abs(ka) * float(t) / 2; dE = a_ ** NE / math.factorial(NE) * math.exp(a_)
        Fs = float(abs(P_(arb(arb((u + v) / 2 - cp), arb((v - u) / 2) * 1.0000001))).upper())        # >= sup|F| on [u,v]
        eps += float(abs(pref).upper()) * Fs * dE * 1.01
    sup = float(abs(Q(arb(arb((u + v) / 2 - cp), arb((v - u) / 2) * 1.0000001))).upper())
    return Q, eps, sup

if __name__ == '__main__':
    N = int(sys.argv[1]); t0 = time.time(); D = load(); a, bq, h, w = D.a, D.b, D.h, D.w
    t = (1 - bq) / N; k1 = int(math.ceil(float(fmpq(55, 1000) / t) - 1e-12)); L = bq - k1 * t; nc = N + 2 * k1
    lam = arb(LAM); sl0 = arb(L0).sqrt()
    wb = w.at(bq); W1 = PW(w.P, [q - wb for q in w.f])                          # W_c on [b,1]
    W2 = shiftPW(W1, bq)                                                         # W_c(r-b) on [2b, 1+b]
    PA = sorted(set(W1.P) | {q for q in W2.P if q < 1}); A = pwadd(W1, W2, -1, PA)          # W_c(r) - W_c(r-b) on [b,1]
    H = PW(h.P + [1 + bq], h.f + [arb_poly([1 / a])]); Hs = shiftPW(H, -bq)      # h_c(r+b) on [0,1]
    PB = sorted(set(h.P) | {q for q in Hs.P if bq < q < 1}); Bf = pwadd(Hs, h, -1, PB)     # h_c(r+b) - h(r) on [b,1]
    f1t = [(w.der(), -LAM / 2, 1 / sl0), (h.der(), LAM / 2, sl0)]
    Lbt = [(A, -LAM / 2, 1 / sl0), (Bf, LAM / 2, sl0)]
    brk = sorted(set(w.P) | set(h.P) | set(A.P) | set(Bf.P))
    c1 = [[arb(0), arb(0)] for _ in range(nc)]; cL = [[arb(0), arb(0)] for _ in range(nc)]
    n11 = arb(0); nLL = arb(0); n1L = arb(0); e11 = e1L = eLL = 0.
    for p in range(k1, k1 + N):
        xl = L + p * t; xr = xl + t; cp = xl + t / 2
        cuts = sorted({xl, xr} | {q for q in brk if xl < q < xr})
        for u, v in zip(cuts[:-1], cuts[1:]):
            Q1, ep1, s1 = cell_poly(f1t, u, v, cp, t); QL, epL, sL = cell_poly(Lbt, u, v, cp, t)
            U, V_ = arb(u - cp), arb(v - cp); ln = float(v - u)
            for i in range(2):
                li = legP(i)(arb_poly([0, 2 / arb(t)])) * (arb(2 * i + 1) / arb(t)).sqrt(); lsup = math.sqrt((2 * i + 1) / float(t)) * 1.000001
                I1 = (Q1 * li).integral(); IL = (QL * li).integral()
                c1[p][i] += I1(V_) - I1(U) + arb(0, 1) * arb(ep1 * lsup * ln * 1.01)
                cL[p][i] += IL(V_) - IL(U) + arb(0, 1) * arb(epL * lsup * ln * 1.01)
            for (X, Y_, ex, ey, sx, sy, nm) in ((Q1, Q1, ep1, ep1, s1, s1, '11'), (Q1, QL, ep1, epL, s1, sL, '1L'), (QL, QL, epL, epL, sL, sL, 'LL')):
                I = (X * Y_).integral(); val = I(V_) - I(U) + arb(0, 1) * arb(ln * (ex * sy + ey * sx + ex * ey) * 1.01)
                if nm == '11': n11 += val
                elif nm == '1L': n1L += val
                else: nLL += val
    N1 = n11.sqrt(); cross = n1L / N1; N2 = (nLL - cross ** 2).sqrt()
    a1 = [[c1[p][i] / N1 for i in range(2)] for p in range(nc)]
    a2 = [[(cL[p][i] - cross * a1[p][i]) / N2 for i in range(2)] for p in range(nc)]
    s11 = sum((x * x for r in a1 for x in r), arb(0)); s22 = sum((x * x for r in a2 for x in r), arb(0)); s12 = sum((x * y for r, q in zip(a1, a2) for x, y in zip(r, q)), arb(0))
    perp1 = 1 - s11; perp2 = 1 - s22
    print('N %d: N1 = %s  cross = %s  N2 = %s  |L_b| = %s' % (N, N1.str(12), cross.str(12), N2.str(12), nLL.sqrt().str(12)))
    print('  |phi1 - P phi1|^2 = 1-|a1|^2 = %s ;  |phi2 - P phi2|^2 = %s ; <a1,a2> = %s   (%.1f s)' % (perp1.str(6), perp2.str(6), s12.str(6), time.time() - t0))
    am = lambda X: np.array([[float(x.mid()) for x in r] for r in X]).ravel(); ar = lambda X: np.array([[float(x.rad()) * 1.000001 + 1e-300 for x in r] for r in X]).ravel()
    np.savez(OUT + 'phi_N%d.npz' % N, a1_mid=am(a1), a1_rad=ar(a1), a2_mid=am(a2), a2_rad=ar(a2))
    json.dump(dict(N=N, N1=[float(N1.lower()), float(N1.upper())], cross=[float(cross.lower()), float(cross.upper())], N2=[float(N2.lower()), float(N2.upper())],
                   perp1_upper=float(perp1.upper()), perp2_upper=float(perp2.upper()), perp1_lower=float(perp1.lower()), perp2_lower=float(perp2.lower()),
                   a12=[float(s12.lower()), float(s12.upper())]), open(OUT + 'phi_N%d.json' % N, 'w'), indent=1)
