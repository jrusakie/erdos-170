"""ident/lemmaP.py -- tests of Lemma P (main-05 section 4), of the support claims, of the 'Consequence' paragraph of section 3
and of the exact excess coefficient, in the exact discrete analogue (code/ident/disc.py).   python3 code/ident/lemmaP.py [n]
Filters: (a) the nonnegative bump of run_ident.py; (b) shape A of main-05 (Legendre coefficients read from data/main/f9_t0.95_c13.27_e0.0024.npy, read only).
Discrete K_lam(u) := sum_j M_{u-j} M_j cosh(lam (j-u/2) d) d  (values); then  M*(Lam (M*D~))(t_i) = sum_k Lam((t_i+r_k)/2) K_lam(i-k) D~_k  EXACTLY."""
import sys
sys.path.insert(0, 'code/refaudit')
import extra_binary as fx
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'refaudit'))
import numpy as np
from scipy.special import eval_legendre
import disc_ordered as Dd
import facts as RF
LAM, L0 = (4.0, 0.055)
HERE = os.path.dirname(os.path.abspath(__file__))
DAT = os.path.normpath(os.path.join(HERE, '..', '..', 'data'))

def faithful(n, ib):
    x = np.arange(ib, n + 1) / n
    return Dd.faithful_reference(n, ib, RF.a, RF.h(x))

def bump(g, ndel):
    jj = np.arange(-ndel, ndel + 1) * g.d
    dl = ndel * g.d
    Mv = g.z()
    Mv[g.at(np.arange(-ndel, ndel + 1))] = np.maximum(0, 1 - fx.square(jj / dl)) * (1 + 0.3 * fx.f.cos(150 * jj))
    Mv /= fx.total(Mv) * g.d
    return Mv

def shapeA(g, ndel):
    m = np.load(os.path.join(DAT, 'main', 'f9_t0.95_c13.27_e0.0024.npy'))
    s = np.arange(-ndel, ndel + 1) / ndel
    Mv = g.z()
    Mv[g.at(np.arange(-ndel, ndel + 1))] = sum((mj * fx.legendre(2 * j, s) for j, mj in enumerate(m)))
    Mv /= fx.total(Mv) * g.d
    return Mv

def Klam(g, Mv, ndel, lam):
    d = g.d
    u = np.arange(-2 * ndel, 2 * ndel + 1)
    out = np.zeros(len(u))
    for q, uu in enumerate(u):
        j = np.arange(max(-ndel, uu - ndel), min(ndel, uu + ndel) + 1)
        out[q] = fx.total(Mv[g.at(uu - j)] * Mv[g.at(j)] * fx.cosh(lam * (j - uu / 2) * d)) * d
    return (u, out)

def lemma_P(R, Mv, ndel, nc, label, rng):
    g = R['g']
    d = g.d
    N = g.N
    n = R['n']
    ib = R['ib']
    a0 = R['a0']
    hm = R['hm']
    pm = R['pm']
    Lam = L0 * fx.f.exp(LAM * (g.x - R['b']))
    u, K0 = Klam(g, Mv, ndel, 0.0)
    _, Kl = Klam(g, Mv, ndel, LAM)
    Mm = Mv * d
    Kv = Dd.conv(Mm, Mm) / d
    print('--- %s: n=%d delta=%.4f | check K_0 = M*M: %.1e | min K = %.3e  min K_lam = %.3e' % (label, n, ndel * d, np.abs(K0 - Kv[g.at(u)]).max(), K0.min(), Kl.min()))
    pos = Kl > 0
    kap = np.max(fx.f.exp(LAM * np.abs(u[pos]) * d / 2) * Kl[pos] / K0[pos]) if (K0[pos] > 0).all() else np.inf
    ok = (Kl >= 0).all() and (K0 >= 0).all()
    print('    (F1) in the discrete analogue: K>=0 and K_lam>=0: %s ; kappa := max e^{lam|u|/2}K_lam/K = %.5f (main-05 uses kappa=1.3)' % (ok, kap))
    out = {}
    for a1 in (0.6219, 0.6303):
        for ap in (-0.0048, 0.0071):
            hh = hm + ap * pm
            hhv = hh / d
            cap = np.where((g.k >= ib) & (g.k <= n), np.maximum(1 / a1 - hhv, 0.0), 0.0)
            KY = Dd.conv(Kv * d, R['Yv'])
            bnd = Dd.conv(Kv * d, kap * Lam * cap + ap * R['Yv'])
            Phi = R['Wv'] - ap * R['Yv'] - kap * Lam * cap
            KW = Dd.conv(Kv * d, R['Wv'])
            worst_i = worst_ii = worst_y = 0.0
            suppmax = -1000000000.0
            suppmin = 1000000000.0
            for trial in range(6):
                sel = (g.k >= ib) & (g.k <= n)
                if trial == 0:
                    uu = np.full(g.L, 1 / a1)
                elif trial == 1:
                    uu = np.zeros(g.L)
                elif trial == 2:
                    uu = (rng.random(g.L) < 0.5) / a1
                else:
                    uu = rng.random(g.L) / a1
                Dt = np.where(sel, uu - hhv, 0.0) * d
                fm = Dd.conv(Mm, Dt)
                gD = Dd.conv(Mv, Lam * fm)
                idx = np.where(sel)[0]
                t = g.x
                gi = np.zeros(g.L)
                for q, uval in enumerate(u):
                    sh = np.roll(Dt, uval)
                    gi += fx.f.exp(LAM * (g.x - uval * d / 2 - R['b'])) * L0 * Kl[q] * sh
                worst_i = max(worst_i, np.abs(gi - gD).max() / np.abs(gD).max())
                gf = gD + ap * KY
                worst_ii = max(worst_ii, (gf - bnd).max())
                y = KW - gf - Dd.rev(gf)
                tpos = g.k >= 0
                worst_y = min(worst_y, (y - Dd.conv(Kv * d, Phi))[tpos].min())
                nz = np.where(np.abs(gf) > 1e-14 * np.abs(gf).max())[0]
                suppmin = min(suppmin, g.x[nz].min())
                suppmax = max(suppmax, g.x[nz].max())
            rP = (g.x >= R['b'] - 1e-12) & (g.x <= 1.2 + 1e-12)
            minPhi = Phi[rP].min()
            ry = np.abs(g.x) <= 1.2 - 2 * ndel * d + 1e-12
            miny = y[ry].min()
            eta = np.zeros(g.L)
            ii = rng.integers(0, nc, 6)
            np.add.at(eta, g.at(ii), rng.random(6) + 0.05)
            eta /= fx.total(eta)
            k = Dd.corr(eta, eta)
            ky = Dd.conv(k, y)
            minky = ky[np.abs(g.x) <= 1 + 1e-12].min()
            print("    a1=%.4f al'=%+.4f: (i) max rel.err %.1e | (ii) max(g - bound) = %+.2e | min_{t>=0}(y - K*Phi) = %+.2e | supp g within [%.4f, %.4f] (b-2delta=%.4f, 1.2+delta=%.4f, 1.2+2delta=%.4f)" % (a1, ap, worst_i, worst_ii, worst_y, suppmin, suppmax, R['b'] - 2 * ndel * d, 1.2 + ndel * d, 1.2 + 2 * ndel * d))
            print('        (P1) in the discrete reference: min Phi on [b,1.2] = %+.4f (at x=%.4f) [Phi=0 on [-2delta,b)] -> min y on |t|<=1.2-2delta = %+.2e, min k*y on [-1,1] = %+.2e' % (minPhi, g.x[rP][np.argmin(Phi[rP])], miny, minky))
            out[a1, ap] = (worst_i, worst_ii, worst_y, minPhi, miny, minky)
    return out

def consequence(R, nc, ndel, rng):
    """feasible discrete mu1 (rho1 >= Lebesgue on [-1,1]); canonical split u = min(h2, 1/a1); checks a1 e <= sigma on (0,1],
       J + J^2/2m = E_total + (1/2)<k*y,sigma> >= E_total + a1 <k*y,e>, and the exact excess coefficient."""
    g = R['g']
    d = g.d
    N = g.N
    n = R['n']
    ib = R['ib']
    a0 = R['a0']
    hm = R['hm']
    pm = R['pm']
    a1 = 0.628
    cl = g.z()
    cl[N] = 0.5
    ii = rng.integers(1, nc, 5)
    np.add.at(cl, g.at(ii), rng.random(5))
    cl[N + 1:N + nc] *= (a1 - 0.5) / fx.total(cl[N + 1:N + nc])
    eta = cl / a1
    for extra in (0.02, 0.05, 0.1, 0.2, 0.4, 0.8, 1.6):
        tau = g.z()
        sel = (g.k >= nc) & (g.k <= n)
        tau[sel] = 1.08 * hm[sel] + extra * d
        tau[g.at(n)] += 0.02
        ia = rng.integers(ib, n, 6)
        np.add.at(tau, g.at(ia), 0.004 * rng.random(6))
        mu1 = cl + tau
        rho1 = Dd.corr(mu1, mu1)
        sig = rho1 - R['ellm']
        if sig[np.abs(g.k) <= n].min() >= 0:
            break
    assert sig[np.abs(g.k) <= n].min() >= 0, 'no feasible test measure'
    h2 = Dd.corr(eta, tau)
    rest = np.where((g.k >= ib) & (g.k <= n), h2, 0.0)
    e = np.maximum(rest - d / a1, 0.0)
    Mv = bump(g, ndel)
    S = Dd.make_state(R, np.random.default_rng(0), nc, ndel, comps=[(1.0, Mv)])
    S = dict(S)
    k = Dd.corr(eta, eta)
    mu2 = h2.copy()
    mu2[N] += a1
    G = np.where((g.k >= 1) & (g.k < ib), h2, 0.0)
    u = rest - e
    D = u - hm
    gam = fx.total(G)
    al = a1 - a0
    ap = al + gam
    Dt = D - ap * pm
    hh = hm + ap * pm
    J = fx.total(mu1) - R['m']
    Lam = L0 * fx.f.exp(LAM * (g.x - R['b']))
    Mm = Mv * d
    Km = Dd.conv(Mm, Mm)
    fm = Dd.conv(Mm, Dt)
    gD = Dd.conv(Mv, Lam * fm)
    KW = Dd.conv(Km, R['Wv'])
    KY = Dd.conv(Km, R['Yv'])
    gf = gD + ap * KY
    y = KW - gf - Dd.rev(gf)
    S.update(a1=a1, eta=eta, tau=tau, mu1=mu1, k=k, h2=h2, mu2=mu2, rho1=rho1, G=G, e=e, u=u, D=D, gam=gam, al=al, ap=ap, Dt=Dt, hh=hh, J=J, comps=[(1.0, Mv)], fs=[(1.0, Mv, Mm, fm)], Km=Km, Kv=Km / d, KW=KW, KY=KY, gD=gD, gfun=gf, y=y, sig=sig, Lam=Lam)
    L, rhs, T, sc = Dd.check(S)
    ky = Dd.conv(k, y)
    inn = np.abs(g.k) <= n
    pos01 = (g.k >= 1) & (g.k <= n)
    lhs0 = J + J * J / (2 * R['m'])
    half = 0.5 * Dd.pair(ky, sig)
    extra_e = a1 * Dd.pair(ky, e)
    print("--- Consequence (feasible discrete mu1: min sigma on [-1,1] = %.2e, J = %.4f, gamma = %.4f, |e| = %.2e, al' = %+.4f)" % (sig[inn].min(), J, gam, fx.total(e), ap))
    print('    identity residual LHS-RHS = %+.1e ; min (sigma - a1 e) on (0,1] = %+.3e (>= 0 required) ; min k*y on [-1,1] = %+.4f' % (L - rhs, (sig - a1 * e)[pos01].min(), ky[inn].min()))
    print('    J+J^2/2m = %.8f = E_total %.8f + (1/2)<k*y,sigma> %.8f ;  E_total + a1<k*y,e> = %.8f <= J+J^2/2m : %s' % (lhs0, L, half, L + extra_e, L + extra_e <= lhs0 + 1e-15))
    dec = 0.5 * ky[N] * sig[N] + Dd.pair(np.where(pos01, ky, 0.0), sig - a1 * e)
    print('    decomposition check: (1/2)<k*y,sigma> - a1<k*y,e> - [(1/2)(k*y)(0)sigma(0) + <k*y,(sigma-a1e)|(0,1]>] = %.1e' % (half - extra_e - dec))
    K2W = Dd.conv(k, KW)
    one_m = 1 - R['F']
    um = hm + D
    C = Dd.conv(Km, one_m) + a0 * KW - ap * Dd.conv(pm, KW) - Dd.conv(G, KW) - Dd.conv(Dt, KW) + Dd.conv(um + G, gf) + Dd.corr(gf, um)
    quad = -0.5 * Dd.pair(Dd.conv(e, KW), e) + Dd.pair(gf, Dd.corr(e, e))
    print("    exact excess coefficient: e-group + a1<k*y,e> - (<C,e> + quad) = %.1e ; KW-coefficient a1 - al' + gamma - a0 = %.1e ; C(b) = %.4f, min C on [b,1] = %.4f" % (T['e'] + extra_e - (Dd.pair(C, e) + quad), a1 - ap + gam - a0, C[g.at(ib)], C[(g.k >= ib) & (g.k <= n)].min()))
if __name__ == '__main__':
    rng = np.random.default_rng(11)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    ib = int(round(0.16 * n))
    nc = int(round(0.05 * n))
    ndel = int(round(0.055 * n))
    R = faithful(n, ib)
    g = R['g']
    print('faithful discrete reference n=%d: a0=%.8f, |Y eq|=%.1e' % (n, R['a0'], R['res_Y']))
    lemma_P(R, bump(g, ndel), ndel, nc, 'bump filter (M>=0)', rng)
    lemma_P(R, shapeA(g, ndel), ndel, nc, 'shape A of main-05 (signed Legendre)', rng)
    consequence(R, nc, ndel, rng)
