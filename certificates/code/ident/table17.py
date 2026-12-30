# Erdos Problem 170, certificate package.  Piece ident: Section 5 and Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ident/table17.py -- the 17 expressions of Table tab:identity, transcribed from the printed table, on lattice instances in exact rational arithmetic.
Usage:  python3 table17.py [path/to/05-identity.tex ...]      (standard library only; written separately from exact.py and disc.py, nothing is imported from them)
Lattice Z, unit d = 1/n.  A measure is a dict {k: mass}; a function is a Python callable on Z; a density with values v has masses v*d.
Each entry of the table is (TeX string as printed, value).  With file names as arguments the program also checks that every TeX string occurs in the files (white space,
alignment marks and line breaks removed).  Both sides of the identity are computed from mu and their difference, an exact rational number, is printed."""
import sys, re, random
from fractions import Fraction as Q
from functools import lru_cache

# ---------------------------------------------------------------- calculus
def fun(f): return lru_cache(maxsize=None)(f)
def dens(v, d): return {k: x * d for k, x in v.items() if x}                       # values -> masses
def add(*ms):
    o = {}
    for c, m in ms:
        for k, x in m.items(): o[k] = o.get(k, Q(0)) + c * x
    return {k: x for k, x in o.items() if x}
def refl(m): return {-k: x for k, x in m.items()}
def reflf(f): return fun(lambda x: f(-x))
def conv(a, b):
    o = {}
    for i, x in a.items():
        for j, y in b.items(): o[i + j] = o.get(i + j, Q(0)) + x * y
    return o
def star(a, b):                                                                   # image of a x b under (x,y) -> y - x
    o = {}
    for i, x in a.items():
        for j, y in b.items(): o[j - i] = o.get(j - i, Q(0)) + x * y
    return o
def cf(m, f): return fun(lambda x: sum((y * f(x - s) for s, y in m.items()), Q(0)))     # m * f
def pair(f, m): return sum((f(k) * x for k, x in m.items()), Q(0))
def N(f, a, b): return pair(f, star(a, b))
def S(xi, z): return add((1, star(xi, z)), (1, star(z, xi)))
def ST(xi, f): return cf(xi, fun(lambda x: f(x) + f(-x)))
def osc(f): return fun(lambda x: f(x) - f(0))
def lin(*cs): return fun(lambda x: sum((c * f(x) for c, f in cs), Q(0)))
def mass(m): return sum(m.values(), Q(0))
one = lambda x: Q(1)

def solve(A, rhs):
    n = len(A); M = [r[:] + [z] for r, z in zip(A, rhs)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[p] = M[p], M[i]
        piv = M[i][i]; M[i] = [x / piv for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                c = M[r][i]; M[r] = [x - c * y for x, y in zip(M[r], M[i])]
    return [r[-1] for r in M]

# ---------------------------------------------------------------- one instance
def instance(n, ib, nc, nds, seed, sum_p=None, break_Y=None, pointmass=False, wide=0, W_dirty=False, odd_M=False, h1_break=False):
    """nds: list of filter half-widths (one per component; 0 = delta_0).  All hypotheses (I1)-(I7) hold unless a control flag is set."""
    r = random.Random(1000 * n + seed); d = Q(1, n); R = lambda lo, hi, den=997: Q(r.randint(int(lo * den), int(hi * den)), den)
    nds = [x + wide for x in nds]; ndm = max(nds); assert wide or nc + 2 * ndm <= ib
    a0 = R(0.5, 0.7); hv = {k: R(0.3, 2) for k in range(ib, n + 1)}; h = dens(hv, d)
    pv = {k: R(-3, 3) for k in range(ib, n + 1)}
    if sum_p is not None:
        s0 = sum(pv.values()) * d; pv[n - 1] += (sum_p - s0) / d
    p = dens(pv, d); phi = star(h, h)                                              # masses of phi dx
    L = {t: d for t in range(-n, n + 1)}
    for t in list(range(ib, n + 1)) + list(range(-n, -ib + 1)): L[t] = a0 * (h.get(t, Q(0)) + h.get(-t, Q(0))) + phi.get(t, Q(0))   # (I1): "Lebesgue" is fitted
    if h1_break: L[ib + 1] += d / 50; L[-ib - 1] += d / 50
    sa = {t: phi.get(t, Q(0)) - L[t] for t in range(-ib + 1, ib)}
    m = a0 + mass(h) ; mus = add((1, {0: a0}), (1, h))
    Wt = {k: R(-1, 2) for k in range(ib, 4 * n)}
    if W_dirty: Wt[0] = Q(1, 50)
    W = lambda x: Wt.get(abs(x), Q(0))
    Wp = cf(p, W); k0 = n + 2 * ndm + nc - 1
    hg = lambda t: hv.get(t, Q(0)); I = list(range(ib, n + 1))
    A = [[(a0 if x == t else Q(0)) + d * (hg(x - t) + hg(x + t)) for t in I] for x in I]
    sol = solve(A, [W(x) + Wp(x) for x in I]); Yt = dict(zip(I, sol))
    for x in range(n + 1, k0 + 1): Yt[x] = (W(x) + Wp(x) - d * sum((Yt[t] * hg(x - t) for t in range(ib, x - ib + 1)), Q(0))) / a0
    for x in range(k0 + 1, k0 + 1 + n // 5): Yt[x] = R(-5, 5)                        # beyond the range used: arbitrary
    if break_Y is not None: Yt[break_Y] += Q(1, 1000)
    Y = lambda x: Yt.get(x, Q(0))
    # mu and its decomposition
    a1 = a0 + R(-0.05, 0.05)
    cl = {r.randrange(nc): Q(1)} if pointmass else {t: R(1, 3) for t in range(nc)}
    c = mass(cl); eta = {t: x / c for t, x in cl.items()}
    tau = {t: d * R(0, 3) for t in range(nc, n + 1)}
    for _ in range(4): tau[r.randint(nc, n)] += R(0, 0.05)
    mu = add((a1, eta), (1, tau)); k = star(eta, eta); hb = star(eta, tau); mub = add((a1, {0: Q(1)}), (1, hb))
    assert min(hb) >= 1 and max(hb) <= n
    G = {t: x for t, x in hb.items() if t < ib}; rest = {t: x for t, x in hb.items() if t >= ib}
    um = {t: min(x, d / a1) if r.random() < .5 else x * R(0, 1) for t, x in rest.items()}         # any split will do
    e = add((1, rest), (-1, um)); gam = mass(G); al = a1 - a0; ap = al + gam
    hp = add((1, h), (ap, p)); D = add((1, um), (-1, h)); Dt = add((1, um), (-1, hp)); u = um
    J = mass(mu) - m
    # kernels
    w_ = [R(0.2, 1) for _ in nds]; w_ = [x / sum(w_) for x in w_]; Ms = []
    for j, nd in enumerate(nds):
        half = [R(-1, 2) for _ in range(nd + 1)]; half[0] += 2 + nd
        Mm = {t: half[abs(t)] for t in range(-nd, nd + 1)}
        if odd_M and nd: Mm[1] += Q(1, 3)
        s = mass(Mm); Ms.append({t: x / s for t, x in Mm.items()})
    K = add(*[(w, conv(M, M)) for w, M in zip(w_, Ms)])
    K2 = conv(k, K); kk = conv(k, k)
    lam = {}; Lam = lambda x: lam.setdefault(x, Q(1, 20) + Q((x * x * 7 + 3 * x) % 101, 211))        # arbitrary positive function
    KW = cf(K, W); K2W = cf(K2, W); KY = cf(K, Y); q = lin((1, KW), (-1, K2W))
    f = [conv(M, Dt) for M in Ms]                                                   # masses of f_i dx
    Lf = [{t: Lam(t) * x for t, x in fi.items()} for fi in f]
    gD = fun(lambda x: sum((w * sum((M.get(x - s, Q(0)) / d * y for s, y in lf.items()), Q(0)) for w, M, lf in zip(w_, Ms, Lf)), Q(0)))
    g = lin((1, gD), (ap, KY)); y = lin((1, KW), (-1, g), (-1, reflf(g)))
    rho = star(mu, mu); sig = add((1, rho), (-1, L))
    U = cf(mus, W); Uh = cf(h, W); omU = lambda x: 1 - U(x)
    KU = cf(K, omU); K2U = cf(K2, omU); KUk = lin((1, cf(K, Uh)), (-1, cf(K2, Uh)))   # K*(1-U), K2*(1-U), K*(U_h - k*U_h)
    phk = add((1, phi), (-1, conv(k, phi)))
    R0 = add((1, phk), (1, conv(k, sa)), (a1 ** 2, kk)); rp = add((1, conv(k, add((1, h), (a0, p)))), (1, S(h, p)))
    RG = add((1, star(G, hp)), (-gam, conv(k, hp)), (1, star(G, Dt)), (a1, conv(k, G)), (1, star(G, G)))
    zeta = lin((1, Wp), (-1, ST(h, Y))); b0 = R(-9, 9)
    zb = fun(lambda x: zeta(x) if x >= ib else Q(0)); lt = lambda x: Q(1) if x < ib else Q(0)
    psi = lin((1, cf(k, zb)), (-1, zeta), (-b0, cf(k, lt))); tb = cf(K2, lt)
    dUh = lin((1, Uh), (-1, cf(k, Uh)))
    dphi = lambda x: phk.get(x, Q(0)) / d
    ell = [lin((-1, cf(M, dUh)), (1, (lambda M: fun(lambda x: Lam(x) * sum((s * dphi(x - t) for t, s in M.items()), Q(0))))(M))) for M in Ms]
    P = add((1, {0: Q(1)}), (1, p)); KWp = cf(p, KW); pp = add((1, conv(k, p)), (1, star(p, p)))
    ind = {t: L[t] for t in L}                                                      # 1_[-1,1] dx (the fitted Lebesgue measure)
    Lrow = {
     'TW': (r"-\tfrac12\ip{q}{\one_{[-1,1]}-\aref(h+h^-)}-\tfrac12\ip{KW}{\sigma_a}",
            -Q(1, 2) * pair(q, add((1, ind), (-a0, h), (-a0, refl(h)))) - Q(1, 2) * pair(KW, sa)),
     'KK': (r"-\tfrac12a_1^2\ip{KW}{k\conv k}", -Q(1, 2) * a1 ** 2 * pair(KW, kk)),
     'P1': (r"\ip{K_2\conv(1-\U)}{D}", pair(K2U, D)),
     'b0': (r"\alpha'\beta_0\ip{\taub}{\Dt}", ap * b0 * pair(tb, Dt)),
     'psi': (r"\alpha'\ip{K\conv\psi}{\Dt}", ap * pair(cf(K, psi), Dt)),
     'ell': (r"\ip{\ell}{f}", sum((w * pair(l, fi) for w, l, fi in zip(w_, ell, f)), Q(0))),
     'LS': (r"\ip{\gD}{k\conv\sigma_a+a_1^2\,k\conv k}", pair(gD, add((1, conv(k, sa)), (a1 ** 2, kk)))),
     'A1': (r"\alpha'\bigl[(K\conv(1-\U))(0)+\ip{q}{h}-\ip{K\conv(\Uh-k\conv\Uh)}{p}+\ip{KY}{R_0}\bigr]",
            ap * (KU(0) + pair(q, h) - pair(KUk, p) + pair(KY, R0))),
     'B': (r"\alpha'^2\bigl[-\tfrac12N_{KW}(\delta_0+p,\delta_0+p)+\ip{q}{p}+\ip{KY}{\rho_p}+\alpha'\ip{KY}{k\conv p+p\ac p}\bigr]",
           ap ** 2 * (-Q(1, 2) * N(KW, P, P) + pair(q, p) + pair(KY, rp) + ap * pair(KY, pp))),
     'Lrho': (r"\alpha'\ip{\gD}{\rho_p}+\alpha'^2\ip{\gD}{k\conv p+p\ac p}", ap * pair(gD, rp) + ap ** 2 * pair(gD, pp)),
     'KYD': (r"\alpha'^2\ip{KY}{k\conv\Dt+p\ac\Dt+\Dt\ac p}", ap ** 2 * pair(KY, add((1, conv(k, Dt)), (1, star(p, Dt)), (1, star(Dt, p))))),
     'Q': (r"-\tfrac12\ip{W\conv f}{f}+a_1\ip{\Lambda f}{k\conv f}+\ip{\Lambda f}{u\ac f+f\ac\hap}+\alpha'\ip{Y}{f\ac f}",
           sum((w * (-Q(1, 2) * pair(cf(fi, W), fi) + a1 * sum((x * y_ for t, x in lf.items() for y_ in [conv(k, fi).get(t, Q(0))]), Q(0)) / d
                     + sum((x * y_ for t, x in lf.items() for y_ in [add((1, star(u, fi)), (1, star(fi, hp))).get(t, Q(0))]), Q(0)) / d
                     + ap * pair(Y, star(fi, fi))) for w, fi, lf in zip(w_, f, Lf)), Q(0))),
     'Gmain': (r"\ip{\osc(K_2\conv(1-\U))-\osc(K\conv(\Uh-k\conv\Uh))-\alpha K_2W-\alpha'\osc(KW\conv p)}{G}-\gamma\ip{q}{\hap}-\tfrac12N_{KW}(G,G)",
               pair(lin((1, osc(K2U)), (-1, osc(KUk)), (-al, K2W), (-ap, osc(KWp))), G) - gam * pair(q, hp) - Q(1, 2) * N(KW, G, G)),
     'GD': (r"-\ip{KW\conv\Dt}{G}+\gamma\ip{K_2W}{\Dt}", -pair(cf(Dt, KW), G) + gam * pair(K2W, Dt)),
     'Gg': (r"\ip{\gD+\alpha'KY}{R_G}-\gamma\alpha'\ip{KY}{k\conv\Dt}", pair(lin((1, gD), (ap, KY)), RG) - gam * ap * pair(KY, conv(k, Dt))),
     'J2': (r"J^2/(2\mref)", J ** 2 / (2 * m)),
     'e': (r"\ip{K\conv(1-\U)+a_1q-\alpha'KW\conv(\delta_0+p)-KW\conv G+\gamma KW-KW\conv\Dt}{e}-\tfrac12N_{KW}(e,e)+\ip{g}{a_1k\conv e+u\ac e+e\ac u+G\ac e+e\ac e}",
           pair(lin((1, KU), (a1, q), (-ap, cf(P, KW)), (-1, cf(G, KW)), (gam, KW), (-1, cf(Dt, KW))), e) - Q(1, 2) * N(KW, e, e)
           + pair(g, add((a1, conv(k, e)), (1, star(u, e)), (1, star(e, u)), (1, star(G, e)), (1, star(e, e))))),
    }
    Etot = J + J ** 2 / (2 * m) - Q(1, 2) * pair(cf(k, y), sig)
    res = Etot - sum(v for _, v in Lrow.values()); T = {a: v for a, (_, v) in Lrow.items()}
    out = dict(residual=res, Etot=Etot, groups=T, tex={a: t for a, (t, _) in Lrow.items()})
    # further displayed formulas
    rhob = star(mub, mub); hb2 = add((1, hb), (1, refl(hb))); ddk = lambda z: add((1, z), (-1, conv(k, z)))
    cond = add((1, rhob), (-1, conv(k, rho)), (-a1, ddk(hb2)), (-a1 ** 2, {0: Q(1)}), (a1 ** 2, kk))
    out['condensation'] = max([abs(x) for x in cond.values()] or [Q(0)])
    nu = add((1, mub), (-1, mus)); nu2 = add((ap, P), (1, G), (-gam, {0: Q(1)}), (1, Dt), (1, e)); out['nu'] = max([abs(x) for x in add((1, nu), (-1, nu2)).values()] or [Q(0)])
    iD = mass(Dt); out['J (needs int p = -1)'] = J - iD - mass(e)
    Ecl = sum(T[a] for a in 'TW KK P1 b0 psi ell LS A1 B Lrho KYD Q'.split()) + iD ** 2 / (2 * m); Egap = T['Gmain'] + T['GD'] + T['Gg']; Eexc = T['e'] + mass(e) * iD / m
    out['split (needs int p = -1)'] = Etot - Ecl - Egap - Eexc - mass(e) ** 2 / (2 * m)
    out['gap form'] = Egap - (pair(lin((1, osc(KU)), (-al, KW), (a1, q), (-ap, osc(KWp))), G) - gam * pair(q, hp) - pair(cf(Dt, KW), G) + gam * pair(K2W, Dt)
                              + pair(g, RG) - gam * ap * pair(KY, conv(k, Dt)) - Q(1, 2) * N(KW, G, G))
    C0 = lin((1, one), (-1, cf(K, Uh)), (-ap, cf(K, zeta)), (ap ** 2, cf(K, ST(p, Y))))
    Cf = lin((-1, cf(Dt, KW)), (ap, ST(Dt, KY)), (1, ST(u, gD))); CG = cf(G, lin((1, g), (-1, KW)))
    out['excess form'] = T['e'] + a1 * pair(cf(k, y), e) - (pair(lin((1, C0), (1, Cf), (1, CG)), e) - Q(1, 2) * N(KW, e, e) + pair(g, star(e, e)))
    out['false facts'] = dict(maxU=max(abs(U(t) - 1) for t in I), U0=U(0), sum_p=mass(p), peq=max(abs(a0 * pv.get(t, 0) + S(h, p).get(t, 0) / d + hv[t]) for t in I), minmu=min(sig.values()))
    return out

norm = lambda s: re.sub(r'\\\\\[[^\]]*\]|\\\\|&|\\begin\{aligned\}(\[t\])?|\\end\{aligned\}|\\quad|\\displaystyle|\\,|\s', '', s)

if __name__ == '__main__':
    src = {p: norm(open(p).read()) for p in sys.argv[1:]}
    base = instance(20, 4, 2, [1], 0)
    for p, s in src.items():
        miss = [a for a, t in base['tex'].items() if norm(t) not in s]
        print('formulas of the table found verbatim in %s: %d / 17%s' % (p.split('/')[-1], 17 - len(miss), '' if not miss else '   MISSING: ' + ', '.join(miss)))
    runs = [('one kernel', dict(n=25, ib=5, nc=3, nds=[1], seed=1)), ('one kernel', dict(n=30, ib=6, nc=2, nds=[2], seed=2)), ('one kernel', dict(n=32, ib=7, nc=3, nds=[2], seed=3)),
            ('one kernel, int p = -1', dict(n=30, ib=6, nc=2, nds=[2], seed=4, sum_p=Q(-1))), ('mixture of 3', dict(n=32, ib=7, nc=3, nds=[1, 2, 2], seed=5)),
            ('mixture of 2, int p = -1', dict(n=30, ib=7, nc=3, nds=[2, 1], seed=6, sum_p=Q(-1))), ('M = delta_0', dict(n=25, ib=5, nc=3, nds=[0], seed=7)),
            ('M = delta_0, eta a point mass, int p = -1', dict(n=25, ib=5, nc=3, nds=[0], seed=8, pointmass=True, sum_p=Q(-1)))]
    ok = True
    for name, kw in runs:
        o = instance(**kw); z = [o['residual'], o['condensation'], o['nu'], o['gap form'], o['excess form']]
        if 'sum_p' in kw: z += [o['J (needs int p = -1)'], o['split (needs int p = -1)']]
        ok &= all(x == 0 for x in z); ff = o['false facts']
        print('%-44s n=%d b=%d x0=%d delta=%s: E_tot=%.6f (denominator %d digits)  residual of the table: %s   others: %s' % (name, kw['n'], kw['ib'], kw['nc'], kw['nds'], float(o['Etot']), len(str(o['Etot'].denominator)), o['residual'], [str(x) for x in z[1:]]))
        print('      groups: ' + ', '.join('%s %.2e' % (a, float(v)) for a, v in o['groups'].items()))
        print('      not used and false: max|U-1| on [b,1] %.2f, U(0) %.2f, int p %.2f, p-equation defect %.2f, min sigma %.3f' % tuple(float(ff[a]) for a in ('maxU', 'U0', 'sum_p', 'peq', 'minmu')))
    print('ALL ZERO:', ok); assert ok
    print('controls (one used fact broken; the residual must not be 0):')
    kw = dict(n=30, ib=6, nc=2, nds=[2], seed=2)
    for name, extra in [('Y(b+2/n) + 1/1000', dict(break_Y=8)), ('Y at the last point of [b,1+2delta+x0)', dict(break_Y=30 + 4 + 1)), ('a_* h + phi = 1 broken at one point', dict(h1_break=True)), ('W(0) = 1/50', dict(W_dirty=True)), ('M not even', dict(odd_M=True)), ('x0 + 2 delta > b', dict(wide=1))]:
        print('   %-42s residual %.3e' % (name, float(instance(**dict(kw, **extra))['residual'])))
    o = instance(**dict(kw, break_Y=30 + 4 + 2)); print('   %-42s residual %s   (outside the range used: must be 0)' % ('Y at 1+2delta+x0', o['residual']))
    b = instance(**kw); print('   each group dropped once: smallest |residual| = %.2e' % float(min(abs(v) for v in b['groups'].values())))
