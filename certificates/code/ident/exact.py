# Erdos Problem 170, certificate package.  Piece ident: Section 5 and Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ident/exact.py -- the identity of main-05 section 3 in EXACT RATIONAL arithmetic (python-flint fmpq), discrete analogue, stress reference.
   python3 code/ident/exact.py [n] [seeds]
Same group formulas as disc.py (they are called, with HALF, ONE and pair switched to exact objects).  Reference data are ARBITRARY rationals:
h on [b,1], W even (0 on (-b,b)), p, Lambda, signed even M, beta0, e = an arbitrary part of h2 on [b,1]; "Lebesgue" is the even measure
ell := a0 h + h o h on [b,1] (d on |t|<b, 0 beyond 1), so (R2) holds by definition; Y solves a0 Y + S_h^T Y = W + W*p EXACTLY on [b,1]
(rational linear solve) and by recursion on (1, 1+2delta+c) (grid points up to 1+2delta+c-d), and is arbitrary beyond.  Then F = 1 on [b,inf), sum p = -1 and the
p-equation are all false, and the claim of ident-01 is that LHS - (sum of the 17 groups) = 0 EXACTLY (and (3.1)-(3.3) exactly)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import flint
from flint import fmpq, fmpq_mat
import disc as Dd

Dd.HALF, Dd.ONE = fmpq(1, 2), fmpq(1)
Q = fmpq


class EGrid(Dd.Grid):
    def __init__(s, n, X=2):
        Dd.Grid.__init__(s, n, X); s.d = Q(1, n)
    def z(s):
        return np.array([Q(0)] * s.L, dtype=object)


def rnd(r, lo, hi, den=12):
    return Q(r.randint(lo * den, hi * den), den)


def run(n, seed, perturb=None):
    r = random.Random(seed)
    ib = round(.16 * n); nc = max(2, round(.05 * n)); ndel = max(1, (ib - nc) // 2)
    assert nc + 2 * ndel <= ib
    g = EGrid(n); d = g.d; N = g.N; kidx = g.k
    a0 = Q(3, 5) + rnd(r, 0, 1, 20) / 10
    hv = [Q(1, 2) + rnd(r, 0, 2) for _ in range(ib, n + 1)]
    hm = g.z()
    for i, t in enumerate(range(ib, n + 1)): hm[g.at(t)] = hv[i] * d
    pv = [rnd(r, -3, 3) for _ in range(ib, n + 1)]; pm = g.z()
    for i, t in enumerate(range(ib, n + 1)): pm[g.at(t)] = pv[i] * d
    Wk = [Q(0)] * ib + [rnd(r, -1, 2) for _ in range(ib, N + 1)]
    Wv = np.array([Wk[abs(int(t))] for t in kidx], dtype=object)
    mus = hm.copy(); mus[N] += a0
    phim = Dd.corr(hm, hm)
    ellm = g.z()
    for t in range(-n, n + 1): ellm[g.at(t)] = d
    for t in list(range(ib, n + 1)) + list(range(-n, -ib + 1)): ellm[g.at(t)] = (a0 * (hm + Dd.rev(hm)) + phim)[g.at(t)]
    sigam = g.z()
    for t in range(-ib + 1, ib): sigam[g.at(t)] = phim[g.at(t)] - ellm[g.at(t)]
    m = a0 + hm.sum()
    Wp = Dd.conv(pm, Wv)
    # Y on [ib,n]: (a0 + d H) Y = W + W*p, H[x,t] = h_{x-t} + h_{x+t}   (exact rational solve)
    P = n - ib + 1; hval = {t: hv[t - ib] for t in range(ib, n + 1)}; hg = lambda t: hval.get(t, Q(0))
    A = fmpq_mat(P, P); rhs = fmpq_mat(P, 1)
    for i, x in enumerate(range(ib, n + 1)):
        rhs[i, 0] = Wv[g.at(x)] + Wp[g.at(x)]
        for j, t in enumerate(range(ib, n + 1)):
            A[i, j] = (a0 if i == j else Q(0)) + d * (hg(x - t) + hg(x + t))
    sol = A.solve(rhs)
    kY = round(1.2 * n); k0 = n + 2 * ndel + nc - 1
    Yk = [Q(0)] * (kY + 1)
    for i, x in enumerate(range(ib, n + 1)): Yk[x] = sol[i, 0]
    for x in range(n + 1, k0 + 1):                     # recursion: h_{x+t} = 0, h_{x-t} needs t in [x-n, x-ib]
        s_ = sum((Yk[t] * hg(x - t) for t in range(max(x - n, ib), x - ib + 1)), Q(0))
        Yk[x] = (Wv[g.at(x)] + Wp[g.at(x)] - d * s_) / a0
    for x in range(k0 + 1, kY + 1): Yk[x] = rnd(r, -5, 5)          # arbitrary beyond 1 + 2 delta + c
    if perturb is not None: Yk[perturb] += Q(1, 1000)                # negative control: equation of Y broken at one point
    Yv = g.z()
    for x in range(kY + 1): Yv[g.at(x)] = Yk[x]
    F = Dd.conv(mus, Wv); Fh = Dd.conv(hm, Wv); SY = Dd.conv(hm, Yv + Dd.rev(Yv))
    zeta = np.array([(Wp[i] - SY[i]) if kidx[i] > 0 else Q(0) for i in range(g.L)], dtype=object)
    chib = np.array([Q(1) if t >= ib else Q(0) for t in kidx], dtype=object)
    R = dict(g=g, n=n, ib=ib, a0=a0, b=Q(ib, n), d=d, hm=hm, pm=pm, Wv=Wv, Yv=Yv, mus=mus, phim=phim, ellm=ellm, sigam=sigam, m=m, F=F, Fh=Fh,
             SY=SY, zeta=zeta, chib=chib, kY=kY, Wp=Wp)
    # facts that are FALSE here (reported)
    Fm1 = max(abs(F[g.at(t)] - 1) for t in range(ib, n + 1)); F0 = F[N]; sp = pm.sum()
    peq = max(abs((a0 * pm + Dd.corr(hm, pm) + Dd.corr(pm, hm) + hm)[g.at(t)]) for t in range(ib, n + 1)) / d
    Yeq = max(abs((a0 * Yv + SY - Wv - Wp)[g.at(t)]) for t in range(ib, k0 + 1))
    Yeq_out = max(abs((a0 * Yv + SY - Wv - Wp)[g.at(t)]) for t in range(k0 + 1, kY + 1))
    # mu1, decomposition
    a1 = a0 + rnd(r, -1, 1, 100) / 10
    cl = g.z()
    for t in range(nc): cl[g.at(t)] = rnd(r, 1, 3)
    cl = cl * (a1 / cl.sum()); eta = cl / a1
    tau = g.z()
    for t in range(nc, n + 1): tau[g.at(t)] = d * rnd(r, 0, 3)
    for _ in range(4): tau[g.at(r.randint(nc, n))] += rnd(r, 0, 1, 50) / 20
    mu1 = cl + tau; k = Dd.corr(eta, eta); h2 = Dd.corr(eta, tau); mu2 = h2.copy(); mu2[N] += a1; rho1 = Dd.corr(mu1, mu1)
    assert all(h2[i] == 0 for i in range(N + 1)) and all(h2[i] == 0 for i in range(g.at(n + 1), g.L))
    G = np.array([h2[i] if 1 <= kidx[i] < ib else Q(0) for i in range(g.L)], dtype=object)
    rest = np.array([h2[i] if ib <= kidx[i] <= n else Q(0) for i in range(g.L)], dtype=object)
    e = np.array([rest[i] * Q(r.randint(0, 4), 4) for i in range(g.L)], dtype=object)
    u = rest - e; D = u - hm; gam = G.sum(); al = a1 - a0; ap = al + gam; Dt = D - ap * pm; hh = hm + ap * pm; J = mu1.sum() - m
    half = [rnd(r, -1, 3) for _ in range(ndel + 1)]; half[0] += 2
    Mv = g.z()
    for t in range(-ndel, ndel + 1): Mv[g.at(t)] = half[abs(t)]
    Mv = Mv / (Mv.sum() * d)
    Lam = np.array([Q(1, 20) + rnd(r, 0, 1, 10) / 10 for _ in range(g.L)], dtype=object)
    Mm = Mv * d; Km = Dd.conv(Mm, Mm); fm = Dd.conv(Mm, Dt); gD = Dd.conv(Mv, Lam * fm)
    KW = Dd.conv(Km, Wv); KY = Dd.conv(Km, Yv); gf = gD + ap * KY; y = KW - gf - Dd.rev(gf); sig = rho1 - ellm
    S = dict(R); S.update(a1=a1, eta=eta, tau=tau, mu1=mu1, k=k, h2=h2, mu2=mu2, rho1=rho1, G=G, e=e, u=u, D=D, gam=gam, al=al, ap=ap, Dt=Dt,
                          hh=hh, J=J, comps=[(Q(1), Mv)], fs=[(Q(1), Mv, Mm, fm)], Km=Km, Kv=Km / d, KW=KW, KY=KY, gD=gD, gfun=gf, y=y, sig=sig,
                          Lam=Lam, beta0=rnd(r, -9, 9))
    L, rhs, T, sc = Dd.check(S); sub = Dd.subidentities(S)
    print('n=%d seed %d (b=%d/%d, c=%d/%d, delta=%d/%d): false facts: max|F-1| on [b,1]=%.3f, F(0)=%.3f, sum p=%.3f, |p eq|=%.2f, |Y eq| beyond 1+2delta+c=%.2f (inside: %s)'
          % (n, seed, ib, n, nc, n, ndel, n, float(Fm1), float(F0), float(sp), float(peq), float(Yeq_out), Yeq))
    print('    LHS = %.12f (exact rational with %d-digit denominator);  LHS - sum(17 groups) = %s ;  (3.1): %s  (3.2): %s  (3.3): %s  R - k*sigma: %s'
          % (float(L), len(str(L.q)), L - rhs, sub['(3.1) lhs - rhs'], sub['(3.2) max|rho2 - rhs| / max|rho2|'], sub['(3.3) E_total - (E_W + <g,R>)'], sub['R - k*sigma']))
    print('    groups:', {k_: '%.3e' % float(v) for k_, v in T.items()}, flush=True)
    return L - rhs


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    res = [run(n, s) for s in range(seeds)]
    print('ALL EXACTLY ZERO:', all(x == 0 for x in res))
    print('negative control (Y + 1/1000 at x = 1, inside [b, 1+2delta+c]):')
    z = run(n, 0, perturb=n); print('    -> LHS - RHS = %.3e (nonzero, as it must be)' % float(z))
