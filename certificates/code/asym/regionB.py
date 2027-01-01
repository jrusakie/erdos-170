# Erdos Problem 170, certificate package.  Piece asym: Section 6 and Appendix E; verify.py group(s): kernels-uniform, kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""regionB.py -- COMPUTER-CHECKED parts (V2), (V3), (V4) of the asymptotic (F1) proof ([asym-01], section 3.3-3.5).

u = t c, c >= c0, lam = .22/c, eta = 5 c^-1.5, X = 100, U_A = 400 (so y >= u - X >= 300 =: y0 in all far-field bounds).
Sufficient condition at (u, c) (section 2):  S := kappa1(t) main - .3 ERR - e^{.11 t} E1 + eta (1.3 - gamma(t)) K2lo >= 0,
  kappa1(t) = 1.3 - e^{.11 t},  gamma(t) = (e^{.22} + e^{.22 (t-1)})/2.
(V3) t in [U_A/c0, t_s]: near/far expansion; every term of c^4 S is monotone in c at fixed t -> checked at c = c0 on t-cells (arb balls).
(V2) corner u = U_A: the same bounds with W <= 1 (monotone in c at fixed u, floor dropped) at c = c0.
(V4) t in [t_s, 1]: only the far field (u - c/2 >= X); c^4.5 S monotone in c -> checked at c = c0 on t-cells.
usage: regionB.py c0 [t_s=0.6]          writes data/asym/regionB_c<c0>.json"""
import sys, json, math
import numpy as np
sys.path.insert(0, 'code/asym')
import core
from core import arb, up, lo, w_sup, w_lower
from regionA import z1_bounds
C = json.load(open('data/asym/consts.json'))
X = C['X']; UA = 400; Y0 = C['y0']; assert Y0 == UA - X
EX = arb(C['E_X']); mu = [arb(v) for v in C['mu_abs']]; tail = [arb(v) for v in C['tail_abs']]
al = [arb(v) for v in C['alpha']]; be = [arb(v) for v in C['beta']]; Alow = arb(C['Alow'])
PI = core.PI; E22 = arb('0.22').exp()
B3 = [1, 3, 3, 1]
def ball(a, b): return (arb(a) + arb(b)) / 2 + arb(0, (b - a) / 2 * (1 + 1e-14) + 1e-300)
def consts_c(c):
    c = arb(c)
    Z1lo, Z1hi, _ = z1_bounds(float(c.mid()), C)
    mu0lo = 1 - tail[0] - 12 * mu[2] / c**2
    nub = [tail[j] + 12 * mu[j + 2] / c**2 for j in range(3)]
    return dict(Z1lo=arb(Z1lo), Z1hi=arb(Z1hi), mu0lo=mu0lo, nub=nub)
def S_low(ta, tb, c0, corner=False):
    """lower bound of c^4 S over t in [ta,tb] at c = c0 (arb).  corner=True: W <= 1 version at u = U_A exactly."""
    c = arb(c0); K = consts_c(c0); t = ball(ta, tb); u = t * c
    if corner:
        t = arb(UA) / c; u = arb(UA)
        w0 = arb(1); w1 = arb(6) * arb(5).sqrt() ** -1 * arb('0.64'); w2 = arb(6)        # global sups of |w|, |w'|, |w''|
        Om = [arb(1), w1, w2, arb(48)]
        wlow = arb(w_lower(2 * UA / c0, 2 * UA / c0 + 1e-15)); wt = arb(1); w0t = arb(1); wuX = arb(1)
    else:
        w0 = arb(w_sup(0, 2 * ta, 2 * tb)); w1 = arb(w_sup(1, 2 * ta, 2 * tb)); w2 = arb(w_sup(2, 2 * ta, 2 * tb))
        Om = [arb(w_sup(j, 2 * ta - 2 * X / c0, 2 * tb + 2 * X / c0)) for j in range(4)]
        wlow = arb(w_lower(2 * ta, 2 * tb)); wt = arb(w_sup(0, ta, tb)); w0t = w0
        wuX = arb(w_sup(0, max(0.0, 2 * ta - 2 * X / c0), 2 * tb))                       # W(u - X) <= w(max(0, 2t - 2X/c0))
    tc = 2 / c
    # main term (lower bound)
    main = 2 / PI * K['mu0lo'] * Alow / u**4 * wlow / K['Z1hi']**2
    # derivative bounds of g_A, g_B at u
    GA2 = al[2] / u**6 * w0 + 2 * al[1] / u**5 * tc * w1 + al[0] / u**4 * tc**2 * w2
    GB0 = be[0] / u**4 * w0
    GB1 = be[1] / u**5 * w0 + be[0] / u**4 * tc * w1
    GB2 = be[2] / u**6 * w0 + 2 * be[1] / u**5 * tc * w1 + be[0] / u**4 * tc**2 * w2
    uX = u - X
    GamA = sum(B3[i] * al[i] / uX**(4 + i) * tc**(3 - i) * Om[3 - i] for i in range(4))
    GamB = sum(B3[i] * be[i] / uX**(4 + i) * tc**(3 - i) * Om[3 - i] for i in range(4))
    nub = K['nub']
    Lc = arb(X)                                                   # L = max(X, u - c/2); for t <= 1/2 + X/c0 it is X (upper bound of L^-3 is X^-3)
    if not corner and (ta - 0.5) * c0 > X: Lc = (ball(ta, tb) - arb('0.5')) * c
    PhiF = arb(32) / 3 * wt / (u**4 * Lc**3) + arb(2) / 3 * w0t / (u**4 * arb(X)**3)
    if corner: PhiF = arb(34) / 3 / (u**4 * arb(X)**3)
    ERR = (mu[2] / PI * GA2 + 2 / PI * (nub[0] * GB0 + nub[1] * GB1 + nub[2] / 2 * GB2) + mu[3] / (3 * PI) * (GamA + GamB) + EX**2 * PhiF) / K['Z1lo']**2
    # E1 = .5005044 lam^2 Hc / Z1^2   (.5005044 >= (cosh .11 - 1)/.11^2 = .50050437)
    Hc = 2 * mu[0] * (u / 2 + X)**2 * EX * wuX / uX**4 + EX**2 * (arb(8) / 3 * wt / (u**2 * Lc**3) + arb(2) / 3 * w0t / (u**2 * arb(X)**3))
    if corner: Hc = 2 * mu[0] * (u / 2 + X)**2 * EX / uX**4 + EX**2 * (arb(8) / 3 + arb(2) / 3) / (u**2 * arb(X)**3)
    lam2 = arb('0.0484') / c**2
    E1 = arb('0.5005044') * lam2 * Hc / K['Z1lo']**2
    a = arb('0.11') * t
    kap1 = arb('1.3') - a.exp()
    gam = (E22 + (arb('0.22') * (t - 1)).exp()) / 2
    eta = 5 / c**arb('1.5')
    KL1 = 2 * (1 - 1 / u) / (PI * u**2) - 4 / (PI * c**2)
    floor = eta * (arb('1.3') - gam) * KL1
    if corner: floor = arb(0)
    S = kap1 * main - arb('0.3') * ERR - a.exp() * E1 + floor
    parts = dict(main=kap1 * main, err=arb('0.3') * ERR, e1=a.exp() * E1, floor=floor)
    return S * c**4, {k: v * c**4 for k, v in parts.items()}
def S_high(ta, tb, c0):
    """lower bound of c^4.5 S over t in [ta,tb] at c = c0 (far field only: requires (ta - 1/2) c0 >= X)"""
    assert (ta - 0.5) * c0 >= X
    c = arb(c0); K = consts_c(c0); t = ball(ta, tb); u = t * c
    wt = arb(w_sup(0, ta, tb))
    gam = (E22 + (arb('0.22') * (t - 1)).exp()) / 2
    eta = 5 / c**arb('1.5')
    J = (arb(1) - arb(9) * t**2 / 16)                             # (1 - 9 t^2/16), positive for t <= 1
    KL2 = 16 * J**4 * (u / 4 - arb('4.5')) / (PI**2 * u**4)
    floor = eta * (arb('1.3') - gam) * KL2
    far = EX**2 * arb(32) / 3 * wt / (K['Z1lo']**2 * u**4 * ((t - arb('0.5')) * c)**3)
    E1 = arb('0.5005044') * arb('0.0484') / c**2 * (c * (1 - t) / 2)**2 * far
    a = arb('0.11') * t
    S = floor - arb('0.3') * far - a.exp() * E1
    return S * c**arb('4.5'), dict(floor=floor * c**arb('4.5'), far=arb('0.3') * far * c**arb('4.5'), e1=a.exp() * E1 * c**arb('4.5'))
def main(c0, ts=0.6):
    res = dict(c0=c0, X=X, U_A=UA, t_s=ts)
    Sc, pc = S_low(0, 0, c0, corner=True)
    res['V2_corner'] = dict(S_lower=lo(Sc), ok=lo(Sc) > 0, **{k: [lo(v), up(v)] for k, v in pc.items()})
    if c0 > 10000:                                                 # the same corner bound at c0 - 1: covers the rounding of the first t-cell (App. E)
        S1, p1 = S_low(0, 0, c0 - 1, corner=True); res['V2_corner_below'] = dict(c=c0 - 1, S_lower=lo(S1), ok=lo(S1) > 0, **{k: [lo(v), up(v)] for k, v in p1.items()})
    # V3 cells
    t0 = UA / c0
    edges = [t0]
    while edges[-1] < 0.1: edges.append(min(edges[-1] * 1.002, 0.1))
    while edges[-1] < ts - 1e-15: edges.append(min(edges[-1] + 0.0005, ts))
    worst = (math.inf, None); allok = True; minrel = math.inf; nfail = 0
    for a, b in zip(edges[:-1], edges[1:]):
        S, p = S_low(a, b, c0)
        s = lo(S)
        if s <= 0: allok = False; nfail += 1
        pos = up(p['main'] + p['floor']); rel = s / pos if pos > 0 else -math.inf
        if s < worst[0]: worst = (s, (a, b), {k: [lo(v), up(v)] for k, v in p.items()})
        if rel < minrel: minrel = rel; wrel = ((a, b), {k: [lo(v), up(v)] for k, v in p.items()})
    res['V3'] = dict(ok=allok, ncells=len(edges) - 1, nfail=nfail, min_S_scaled=worst[0], at=worst[1], parts_at_min=worst[2],
                     min_relative_margin=minrel, rel_at=wrel[0], parts_at_rel=wrel[1])
    # V4 cells
    e4 = list(np.arange(ts, 1.0, 0.0005)) + [1.0]
    allok4 = True; worst4 = (math.inf, None); minrel4 = math.inf
    for a, b in zip(e4[:-1], e4[1:]):
        S, p = S_high(float(a), float(b), c0); s = lo(S)
        if s <= 0: allok4 = False
        rel = s / up(p['floor'])
        if s < worst4[0]: worst4 = (s, (float(a), float(b)), {k: [lo(v), up(v)] for k, v in p.items()})
        if rel < minrel4: minrel4 = rel; wrel4 = ((float(a), float(b)), {k: [lo(v), up(v)] for k, v in p.items()})
    res['V4'] = dict(ok=allok4, ncells=len(e4) - 1, min_S_scaled=worst4[0], at=worst4[1], parts_at_min=worst4[2], min_relative_margin=minrel4, rel_at=wrel4[0], parts_at_rel=wrel4[1])
    res['ok'] = bool(res['V2_corner']['ok'] and res.get('V2_corner_below', dict(ok=True))['ok'] and allok and allok4)
    json.dump(res, open('data/asym/regionB_c%g.json' % c0, 'w'), indent=1)
    print(json.dumps(res, indent=1))
    return res
if __name__ == '__main__':
    c0 = float(sys.argv[1]); ts = float(sys.argv[2]) if len(sys.argv) > 2 else 0.6
    main(c0, ts)
