# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/feasible.py -- instances where G, u, e, e0, e2 are NOT imposed but come from a feasible discrete mu1, through the canonical split
of main-06 section 2 / ident-01 7.1:

    mu1 = a1 eta + tau (eta: cluster law on {0..nc-1}, eta(0) >= 1/2; tau >= 0 on [c, 1]),   rho1 = mu1 o mu1,   sigma := rho1 - d 1_[-1,1]  (>= 0: feasibility),
    k = eta o eta,  h2 = eta o tau,  G = h2|(0,b),  u = min(h2/d, 1/a1) on [b,1] (values),  e = h2|[b,1] - u d  (>= 0),
    a1 e <= sigma on [b,1]  (checked exactly),  e0 := sigma([b,1])/a1 >= |e|,  e2 := sigma([2b-2dl,1])/a1 >= e([2b-2dl,1]).

Feasibility (sigma >= 0 at every lag) is checked exactly; candidates that fail are redrawn.  The other data (a0 via alpha', h, p, W, Y, M, Lam)
are drawn as in ineq.ineq_instance, so that every hypothesis of ineq.hypotheses holds.
"""
import random
from pf import PF, Q, Z, ONE, conv, corr, delta
from model import Inst, grid_params, rnd
from ineq import s0_for, geo_lr


def feasible_mu1(n, r):
    ib, nc, ndel = grid_params(n)
    d = Q(1, n)
    a1 = rnd(r, .6, .65)
    rest = [rnd(r, 0, .5) / (nc - 1) for _ in range(nc - 1)]
    eta = PF(0, [ONE - sum(rest, Z)] + rest)
    for _try in range(200):
        dens = []
        for x in range(nc, n + 1):
            if .3 * n <= x <= .7 * n and r.random() < .4:
                dens.append(rnd(r, 0, 1) / a1)                    # low density: h2 may drop below 1/a1 here (u < 1/a1)
            else:
                dens.append(rnd(r, 2, 3) / a1)
        tau = PF(nc, [v * d for v in dens])
        for _ in range(3):
            tau = tau + delta(r.randint(nc, n), rnd(r, 0, 1, 50) / 10)
        mu1 = eta * a1 + tau
        rho1 = corr(mu1, mu1)
        sigma = rho1 - PF(-n, [d] * (2 * n + 1))
        if all(sigma.at(t) >= 0 for t in range(-n, n + 1)):
            return a1, eta, tau, mu1, rho1, sigma
    raise RuntimeError('no feasible mu1')


def feasible_instance(n, seed, ncomp=1):
    r = random.Random(1000 + seed)
    ib, nc, ndel = grid_params(n)
    d = Q(1, n); s0 = s0_for(n)
    a1, eta, tau, mu1, rho1, sigma = feasible_mu1(n, r)
    k = corr(eta, eta)
    h2 = corr(eta, tau)
    lo, hi = h2.support()
    assert lo >= 1 and hi <= n
    G = h2.restrict(1, ib - 1)
    uv = PF(ib, [min(h2.at(t) / d, ONE / a1) for t in range(ib, n + 1)])
    e = PF(ib, [h2.at(t) - uv.at(t) * d for t in range(ib, n + 1)])
    gam = G.total()
    ap = rnd(r, -.02, .02)
    a0 = a1 + gam - ap                                            # alpha' = a1 + gamma - a0
    hv = PF(ib, [rnd(r, .2, 2) for _ in range(ib, n + 1)])
    pv = PF(ib, [rnd(r, -3, 3) for _ in range(ib, n + 1)])
    hhv = hv + pv * ap
    Dtv = uv - hhv.restrict(ib, n)
    wv = {}; w = rnd(r, .1, .5)
    for j in range(ib, 2 * n + 1):
        if j < ib + 2 * ndel + 1:
            if j > ib:
                w = w + rnd(r, 0, .3)
            wv[j] = w
        else:
            wv[j] = rnd(r, 0, 2)
    W = PF(-2 * n, [wv[abs(kk)] if abs(kk) >= ib else Z for kk in range(-2 * n, 2 * n + 1)]).trim()
    kY = round(1.2 * n)
    Y = PF(ib, [rnd(r, -6, 6) for _ in range(ib, kY + 1)])
    if W.at(ib) - ap * Y.at(ib) <= 0:
        Y = Y - PF(ib, [Y.at(ib)])
    comps = []
    etas = [rnd(r, .2, 1) for _ in range(ncomp)]; et = sum(etas, Z); etas = [x / et for x in etas]
    for i in range(ncomp):
        nd = max(1, ndel - i)
        for _try in range(500):
            half = [rnd(r, 0, 3) for _ in range(nd + 1)]; half[0] += 2
            Mv = PF(-nd, [half[abs(j)] for j in range(-nd, nd + 1)])
            Mv = Mv / (Mv.total() * d)
            Mm = Mv * d; K = conv(Mm, Mm)
            Kt = [sum((Mv.at(uu - j) * Mm.at(j) * s0 ** (2 * j) for j in range(-nd, nd + 1)), Z) for uu in range(-2 * nd, 2 * nd + 1)]
            if all(v >= 0 for v in K.c) and all(v >= 0 for v in Kt):
                break
        comps.append((etas[i], Mv))
    lr = geo_lr(ib, ib - ndel - 3, n + ndel + 3, s0)
    m = a0 + (hv * d).total()
    I = Inst(n, ib, nc, ndel, a0, a1, ap, G, e, Dtv, hv, pv, W, Y, comps, k, lr, m, s0=s0)
    e0 = sum((sigma.at(t) for t in range(ib, n + 1)), Z) / a1
    e2 = sum((sigma.at(t) for t in range(2 * ib - 2 * ndel, n + 1)), Z) / a1
    facts = dict(min_sigma=min(sigma.at(t) for t in range(-n, n + 1)),
                 a1e_le_sigma=all(a1 * e.at(t) <= sigma.at(t) for t in range(ib, n + 1)),
                 e_ge_0=all(v >= 0 for v in e.c), G_ge_0=all(v >= 0 for v in G.c),
                 u_lt_max=sum(1 for t in range(ib, n + 1) if uv.at(t) < ONE / a1), gamma=gam, abs_e=e.total(), e0=e0, e2=e2)
    return I, e0, e2, facts
