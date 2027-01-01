"""matA/mA_Ks.py -- the coupling of the band part K_s of K_floor between the cell space S and its complement, in exact matrix form:
    |Q K_s u|^2 = <u, (Gram - Ks Ks) u>  for u in S,   Gram_ij = int_{I'} (K_s e_i)(K_s e_j) dx,   Ks = P K_s P (Galerkin matrix)
K_s e_i(x) = (KK(x-E_i) - KK(x-E_{i+1}))/sqrt t,  KK(z) = int_0^z K_s = (1/pi)[(1/2-ke) Si(Om z) + (Si(Om(z+2s0)) + Si(Om(z-2s0)))/4].
Gram by q-point Gauss-Legendre on every cell of I' (values in arb at the exact Gauss nodes, rounded to double, product in double with the a-priori
bound gamma_k |Phi|^T W |Phi|);  quadrature error by the Bernstein-ellipse bound (Trefethen, ATAP Thm 19.3, (n+1)-point Gauss: (64/15) M rho^{-2n}/(rho^2-1)), i.e. for q points
|I-I_q| <= (64/15) M rho^{2-2q}/(rho^2-1) on [-1,1], with |K_s(w)| <= cosh(Om |Im w|) K_s(0).   Returns (G - Ks Ks) as a double matrix and a bound of the operator norm of its error."""
import sys
sys.path.insert(0, 'code/refaudit')
import matrix_binary as mb
import sys, math, json, time
sys.path.insert(0, 'code/matA')
import numpy as np
from mA_arb import *
from mA_mm import mm
U = 2.0 ** (-53)

def gram_minus_Ks2(N, Ksmat, Ks_err, q=10, rho=4.0, verbose=True):
    R = Ref()
    G = Grid(R, N)
    t, n = (G.t, G.n)
    s0 = arb(V0).sqrt()
    Om = (arb(THETA) / arb(V0)).sqrt()
    ke = mb.square(arb(THETA).sqrt().cos())
    pi = arb.pi()

    def KK(z):
        return ((arb(1) / 2 - ke) * (Om * z).si() + ((Om * (z + 2 * s0)).si() + (Om * (z - 2 * s0)).si()) / 4) / pi
    nodes = [arb.legendre_p_root(q, k, weight=True) for k in range(q)]
    g = [(1 + x) / 2 for x, w in nodes]
    wq = [w / 2 for x, w in nodes]
    ta = arb(t)
    st = ta.sqrt()
    T0 = time.time()
    Dm = np.zeros((2 * n - 1, q))
    Dr = 0.0
    for r in range(q):
        vals = [KK((arb(mm) + g[r]) * ta) for mm in range(-n, n)]
        for k in range(2 * n - 1):
            d = (vals[k + 1] - vals[k]) / st
            Dm[k, r] = float(d.mid())
            Dr = max(Dr, float(d.rad()) + U * abs(Dm[k, r]))
    W = np.array([float((w * ta).mid()) for w in wq])
    Wr = max((float((w * ta).rad()) + U * abs(x) for w, x in zip(wq, W)))
    if verbose:
        print('  KK values: %.1fs, max |D| %.3f, max error of D %.2e' % (time.time() - T0, np.abs(Dm).max(), Dr), flush=True)
    c, i = np.indices((n, n))
    idx = c - i + (n - 1)
    Gm = np.zeros((n, n))
    Ga = np.zeros((n, n))
    colsum = np.zeros(n)
    for r in range(q):
        Phi = Dm[idx, r]
        Gm += W[r] * mm(Phi.T, Phi)
        A_ = np.abs(Phi)
        Ga += W[r] * mm(A_.T, A_)
        colsum += W[r] * mb.total(A_, 0)
    k = n * q + 2
    gam = k * U / (1 - k * U)
    Eg = gam * Ga + Dr * (colsum[:, None] + colsum[None, :]) + mb.square(Dr) * float(mb.total(W)) * n + Wr / max(W.min(), 1e-300) * Ga
    Ks0 = float(up(((arb(1) / 2 - ke) * Om + (2 * s0 * Om).sin() / (4 * s0)) / pi))
    Im = float(t) / 2 * (rho - 1 / rho) / 2
    M = float(t) * mb.square(Ks0) * mb.square(mb.cosh(float(Om.mid()) * Im * 1.0001))
    Eq_entry = n * (float(t) / 2) * (64 / 15) * M * rho ** (2 - 2 * q) / (mb.square(rho) - 1) * (1 + 1e-12)
    K2 = mm(Ksmat, Ksmat)
    gn = (n + 1) * U / (1 - (n + 1) * U)
    Ka = np.abs(Ksmat)
    EK2 = gn * mm(Ka, Ka) + mm(Ks_err, Ka) + mm(Ka, Ks_err) + mm(Ks_err, Ks_err)
    X = Gm - K2
    X = (X + X.T) / 2
    Etot = Eg + EK2 + Eq_entry + 2 * U * np.abs(X)
    Enorm = float(np.max(mb.total(Etot, 1)))
    if verbose:
        print('  Gram: %.1fs ; |G-Ks^2|_max %.3e ; error bound (op norm) %.2e (quadrature part %.1e per entry, K_s(0)=%.3f)' % (time.time() - T0, np.abs(X).max(), Enorm, Eq_entry, Ks0), flush=True)
    return (X, Enorm)
if __name__ == '__main__':
    import mA_load
    N = int(sys.argv[1])
    L = mA_load.load(N)
    Ks, Ke = L['Ks']
    X, E = gram_minus_Ks2(N, Ks, Ke)
    ev = mb.edges(X)
    print('N %d: eig(G - Ks^2) in [%.3e, %.3e], error %.2e' % (N, ev[0], ev[-1], E))
