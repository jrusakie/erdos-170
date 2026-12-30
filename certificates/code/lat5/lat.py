# Erdos Problem 170, certificate package.  Piece lat5: Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""lat5/lat.py -- exact lattice calculus and instance builders for the check of budA-01's regrouping (2.1)-(2.4).

Own code (nothing imported from expchk, ident or budA).  Everything is exact rational arithmetic (python-flint fmpq).
Lattice: x = j d, d = 1/n;  b = ib d, 1 = n d, cluster on 0..nc-1, filter on |j| <= nd.
  Meas : dict {j: mass}, finite support.                     Fn : lazily evaluated, memoised function Z -> Q (no window, no truncation).
A density with values v has masses v d.  Integrals of functions against measures are finite sums over the support of the measure.
Design differs from expchk/pf.py on purpose: no tails, no polynomial products, no operator objects -- only point evaluation of sums."""
import random
from flint import fmpq, fmpq_mat

Z0 = fmpq(0); ONE = fmpq(1); HALF = fmpq(1, 2)


class Fn:
    __slots__ = ('f', 'm')

    def __init__(s, f):
        s.f = f; s.m = {}

    def __call__(s, x):
        v = s.m.get(x)
        if v is None:
            v = s.f(x); s.m[x] = v
        return v


def as_fn(d):
    """function from a dict of values (0 elsewhere)"""
    return Fn(lambda x: d.get(x, Z0))


class Meas(dict):
    def total(s): return sum(s.values(), Z0)
    def scale(s, c): return Meas({x: v * c for x, v in s.items()})
    def plus(s, o, c=ONE):
        r = Meas(s)
        for x, v in o.items(): r[x] = r.get(x, Z0) + v * c
        return r
    def refl(s): return Meas({-x: v for x, v in s.items()})
    def dens(s, fn, c=ONE):
        """the measure fn(x) c mu(dx)"""
        return Meas({x: v * fn(x) * c for x, v in s.items()})


def conv(mu, f):
    """(mu*f)(x) = sum_s mu(s) f(x-s), f a Fn"""
    it = [(s, v) for s, v in mu.items() if v != 0]
    return Fn(lambda x: sum((v * f(x - s) for s, v in it), Z0))


def corr(mu, f):
    """A[mu,f](t) = int f(x+t) mu(dx)   (mu a measure = density of the first factor, f the second factor)"""
    it = [(s, v) for s, v in mu.items() if v != 0]
    return Fn(lambda t: sum((v * f(x + t) for x, v in it), Z0))


def mconv(mu, nu):
    r = Meas()
    for x, v in mu.items():
        if v != 0:
            for y, w in nu.items(): r[x + y] = r.get(x + y, Z0) + v * w
    return r


def mcorr(mu, nu):
    """A[mu,nu] = image of mu x nu under (x,y) -> y-x"""
    r = Meas()
    for x, v in mu.items():
        if v != 0:
            for y, w in nu.items(): r[y - x] = r.get(y - x, Z0) + v * w
    return r


def pair(f, mu):
    return sum((v * f(x) for x, v in mu.items() if v != 0), Z0)


def lin(*tc):
    """linear combination of functions: lin((c1,f1),(c2,f2),...)"""
    return Fn(lambda x: sum((c * f(x) for c, f in tc), Z0))


D0 = Meas({0: ONE})


class I:
    """instance = bag of primitive data; derived objects are built in groups.py"""
    def __init__(s, **k): s.__dict__.update(k)
    def copy(s, **k):
        r = I(**s.__dict__); r.__dict__.update(k); r.__dict__.pop('_der', None); return r


# ------------------------------------------------------------------------------------------------ random data
class Rnd:
    def __init__(s, seed): s.r = random.Random(seed)
    def q(s, lo, hi, den=None):
        den = den or s.r.choice((89, 97, 101, 103, 107, 109, 113))
        return fmpq(s.r.randint(int(lo * den), int(hi * den)), den)
    def nz(s, lo, hi):
        while True:
            v = s.q(lo, hi)
            if v != 0: return v


GRIDS = [(16, 4, 2, 1), (18, 5, 3, 1), (20, 6, 2, 2), (22, 7, 3, 2), (25, 4, 2, 1), (25, 6, 4, 1), (30, 9, 3, 3), (37, 6, 2, 2), (40, 6, 2, 2), (50, 8, 2, 3)]
#        n, ib, nc, nd     (c = nc d half open: cluster on 0..nc-1, supp k in |j| <= nc-1);  nc + 2 nd <= ib in all of them, with equality except where noted


def rand_k(R, nc, kind):
    """kind: 'eta' (k = eta o eta), 'signed' (even, total 1, signs arbitrary), 'delta' (k = delta_0; eta a point mass)"""
    if kind == 'delta': return Meas(D0)
    if kind == 'eta':
        e = Meas({j: R.q(0, 1) + fmpq(1, 50) for j in range(nc)}); e = e.scale(1 / e.total()); return mcorr(e, e)
    w = {j: R.nz(-.3, .5) for j in range(1, nc)}
    k = Meas({0: 1 - 2 * sum(w.values(), Z0)})
    for j, v in w.items(): k[j] = v; k[-j] = v
    return k


def rand_M(R, nd, d, kind, intM=ONE):
    """filter component as a measure of masses M(x) dx; kind 'delta' -> delta_0; 'signed'/'pos' even with int M = intM"""
    if kind == 'delta': return Meas({0: intM})
    lo = -1 if kind == 'signed' else 0
    h = [R.nz(lo, 3) for _ in range(nd + 1)]; h[0] += 2
    M = Meas({j: h[abs(j)] * d for j in range(-nd, nd + 1)})
    return M.scale(intM / M.total())


def solve_h_from_p(p, a0, ib, n, d):
    """the p-equation a0 p + S_h p + h = 0 on [b,1] solved for h (linear in h: S_h p = S_p h)"""
    P = n - ib + 1; A = fmpq_mat(P, P); rhs = fmpq_mat(P, 1)
    g = lambda x: p.get(x, Z0)
    for i in range(P):
        x = ib + i; rhs[i, 0] = -a0 * g(x)
        for j in range(P):
            y = ib + j; A[i, j] = (ONE if i == j else Z0) + d * (g(y + x) + g(y - x))
    s = A.solve(rhs); return {ib + i: s[i, 0] for i in range(P)}


def solve_p_from_h(h, a0, ib, n, d):
    """the p-equation solved for p (p = -(a0 + S_h)^{-1} h)"""
    P = n - ib + 1; A = fmpq_mat(P, P); rhs = fmpq_mat(P, 1)
    g = lambda x: h.get(x, Z0)
    for i in range(P):
        x = ib + i; rhs[i, 0] = -g(x)
        for j in range(P):
            y = ib + j; A[i, j] = (a0 if i == j else Z0) + d * (g(y + x) + g(y - x))
    s = A.solve(rhs); return {ib + i: s[i, 0] for i in range(P)}


def rand_comps(R, ncomp, nd, d, Mkind, intM=ONE):
    et = [R.q(.2, 1) for _ in range(ncomp)]; t = sum(et, Z0)
    out = []
    for i in range(ncomp):
        kind = Mkind[i % len(Mkind)] if isinstance(Mkind, (list, tuple)) else Mkind
        out.append((et[i] / t, rand_M(R, max(0, nd - i) if kind != 'delta' else 0, d, kind, intM)))
    return out


def free_instance(seed, grid, ncomp=1, kkind='signed', Mkind='signed', apsign=0, solve='h', geom=False, intM=ONE):
    """FREE instance: the only reference equation that holds is the p-equation (budA 2.3).  a1, alpha', beta0, m, u, W, Y, L, sigma_a are
    unrelated random data (alpha' != a1 - a0, H1, the Y-equation, F = 1, F(0) = 1, sum p = -1 all false).
    apsign: +1/-1 forces the sign of alpha', 0 random sign, 'zero' alpha' = 0.   geom: Lam geometric (exponential) with rational square root."""
    R = Rnd(seed); n, ib, nc, nd = grid; d = fmpq(1, n)
    a0 = R.q(.55, .7); a1 = R.q(.55, .7)
    ap = {1: R.q(.02, .3), -1: -R.q(.02, .3), 0: R.nz(-.3, .3), 'zero': Z0}[apsign]
    if solve == 'h':
        p = {x: R.nz(-3, 3) for x in range(ib, n + 1)}; h = solve_h_from_p(p, a0, ib, n, d)
    else:
        h = {x: R.nz(-1, 3) for x in range(ib, n + 1)}; p = solve_p_from_h(h, a0, ib, n, d)
    Wv = {x: R.nz(-1, 2) for x in range(ib, 2 * n + ib)}
    W = Fn(lambda x: Wv.get(abs(x), Z0))
    Y = as_fn({x: R.nz(-6, 6) for x in range(ib, n + nc + 2 * nd + 2)})
    Dt = Meas({x: R.nz(-2, 2) * d for x in range(ib, n + 1)})
    comps = rand_comps(R, ncomp, nd, d, Mkind, intM)
    k = rand_k(R, nc, kkind)
    sa = Meas({})
    for t in range(0, ib): v = R.nz(-1, 1) * d; sa[t] = v; sa[-t] = v
    L = Meas({})
    for t in range(0, n + 1): v = R.nz(0, 2) * d; L[t] = v; L[-t] = v
    if geom:
        s0 = R.r.choice((fmpq(13, 12), fmpq(25, 24), fmpq(12, 13))); r0 = fmpq(15, 64)
        lr = Fn(lambda x: r0 * s0 ** (x - ib))
    else:
        s0 = None; lv = {x: R.q(.2, 2) for x in range(ib - 2 * nd - 3, n + 2 * nd + 4)}; lr = Fn(lambda x: lv.get(x, ONE))
    return I(n=n, ib=ib, nc=nc, nd=nd, d=d, a0=a0, a1=a1, ap=ap, h=h, p=p, W=W, Y=Y, Dt=Dt, comps=comps, k=k, sa=sa, L=L, lr=lr, s0=s0,
             m=R.q(1, 2), beta0=R.nz(-5, 5), Xb=R.nz(-4, 4), kind='free', seed=seed)


def reference(R, grid, p, a0, base):
    """exact rational reference from p (sum p dx = -1) and a0:  h from the p-equation;  L := a0(h + h^-) + h o h on b <= |t| <= 1, base*d per lag on |t| < b (H1);
    W from F = W*mu* = 1 on [b, 1 + 2 delta + c) (then F(0) = <W,h> = -sum p = 1);  Y from its equation on [b, 1 + 2 delta + c), arbitrary beyond."""
    n, ib, nc, nd = grid; d = fmpq(1, n)
    h = solve_h_from_p(p, a0, ib, n, d); hg = lambda x: h.get(x, Z0)
    hm = Meas({x: v * d for x, v in h.items()}); phm = mcorr(hm, hm)
    L = Meas({t: (base * d if abs(t) < ib else a0 * (hg(t) + hg(-t)) * d + phm.get(t, Z0)) for t in range(-n, n + 1)})
    sa = Meas({t: phm.get(t, Z0) - L[t] for t in range(-ib + 1, ib)})
    top = n + 2 * nd + nc
    P = n - ib + 1; A = fmpq_mat(P, P); rhs = fmpq_mat(P, 1)                 # a0 W(x) + sum_t h(t) d W(|x-t|) = 1
    for i in range(P):
        x = ib + i; rhs[i, 0] = ONE
        for t in range(ib, n + 1):
            y = abs(x - t)
            if y >= ib: A[i, y - ib] = A[i, y - ib] + d * h[t]
        A[i, i] = A[i, i] + a0
    s = A.solve(rhs); Wv = {ib + i: s[i, 0] for i in range(P)}
    for x in range(n + 1, top + 1): Wv[x] = (1 - sum((d * h[t] * Wv.get(abs(x - t), Z0) for t in range(ib, n + 1)), Z0)) / a0
    for x in range(top + 1, 2 * n + ib): Wv[x] = R.nz(-1, 2)
    W = Fn(lambda x: Wv.get(abs(x), Z0))
    pm = Meas({x: v * d for x, v in p.items()}); Wp = conv(pm, W)
    A = fmpq_mat(P, P); rhs = fmpq_mat(P, 1)
    for i in range(P):
        x = ib + i; rhs[i, 0] = W(x) + Wp(x)
        for j in range(P):
            t = ib + j; A[i, j] = (a0 if i == j else Z0) + d * (hg(x - t) + hg(x + t))
    s = A.solve(rhs); Yv = {ib + i: s[i, 0] for i in range(P)}
    for x in range(n + 1, top): Yv[x] = (W(x) + Wp(x) - sum((d * h[t] * Yv.get(x - t, Z0) for t in range(ib, n + 1)), Z0)) / a0
    for x in range(top, top + 3): Yv[x] = R.nz(-5, 5)
    Y = as_fn(Yv)
    zb = Wp(ib) - sum((d * h[t] * (Y(ib - t) + Y(t - ib)) for t in range(ib, n + 1)), Z0)          # zeta^(b), zeta^ = W*p - S_h^T Y
    return h, hm, L, sa, W, Y, -zb


def full_instance(seed, grid, ncomp=1, kkind='eta', Mkind='signed', apsign=0, geom=True, beta0='zeta', free_e=True):
    """FULL reference: every fact of the reference holds EXACTLY at once, in rational arithmetic (see reference(); p random with sum p = -1);
    beta0 = -zeta^(b), X_b = a0 p(b) + h(b).  mu1 = a1 eta + tau random (signed allowed), h2 = eta o tau, G = h2|(0,b), h2|[b,1] = u dx + e with an
    arbitrary split; alpha' = a1 + gamma - a0."""
    R = Rnd(seed); n, ib, nc, nd = grid; d = fmpq(1, n)
    a0 = R.q(.55, .7)
    p = {x: R.nz(-3, 3) for x in range(ib, n + 1)}
    p[n] += (-ONE - sum(p.values(), Z0) * d) / d
    h, hm, L, sa, W, Y, bz = reference(R, grid, p, a0, R.q(.5, 1.5)); hg = lambda x: h.get(x, Z0); m = a0 + hm.total()
    comps = rand_comps(R, ncomp, nd, d, Mkind)
    if kkind == 'delta':
        j0 = R.r.randrange(nc); eta = Meas({j0: ONE})                # V = 0: point mass anywhere in [0,c)
    else:
        eta = Meas({j: R.q(0, 1) + fmpq(1, 50) for j in range(nc)}); eta = eta.scale(1 / eta.total())
    k = mcorr(eta, eta)
    for tries in range(200):
        a1 = a0 + R.q(-.1, .1)
        tau = Meas({x: R.q(-.3, 2) * d for x in range(nc, n + 1)})
        h2 = mcorr(eta, tau); gam = sum((v for x, v in h2.items() if 0 < x < ib), Z0); ap = a1 + gam - a0
        if ap == 0: continue
        if apsign in (0, None) or (ap > 0) == (apsign > 0): break
    else: raise RuntimeError('sign of alpha prime')
    assert min(h2) >= 1 and max(h2) <= n
    G = Meas({x: h2.get(x, Z0) for x in range(1, ib)})
    e = Meas({x: h2.get(x, Z0) * (fmpq(R.r.randint(0, 4), 5) if free_e else Z0) for x in range(ib, n + 1)})
    um = Meas({x: h2.get(x, Z0) - e[x] for x in range(ib, n + 1)})
    Dt = Meas({x: um[x] - d * (hg(x) + ap * p[x]) for x in range(ib, n + 1)})
    mu1 = eta.scale(a1).plus(tau)
    if geom:
        s0 = R.r.choice((fmpq(13, 12), fmpq(25, 24))); r0 = fmpq(15, 64); lr = Fn(lambda x: r0 * s0 ** (x - ib))
    else:
        s0 = None; lv = {x: R.q(.2, 2) for x in range(ib - 2 * nd - 3, n + 2 * nd + 4)}; lr = Fn(lambda x: lv.get(x, ONE))
    ins = I(n=n, ib=ib, nc=nc, nd=nd, d=d, a0=a0, a1=a1, ap=ap, h=h, p=p, W=W, Y=Y, Dt=Dt, comps=comps, k=k, sa=sa, L=L, lr=lr, s0=s0,
            m=m, beta0=None, Xb=a0 * p[ib] + h[ib], G=G, e=e, gam=gam, mu1=mu1, eta=eta, tau=tau, kind='full', seed=seed)
    ins.beta0 = bz if beta0 == 'zeta' else R.nz(-5, 5)
    return ins


def facts(I_):
    """maximal defects of the reference facts (0 = holds exactly)"""
    n, ib, nc, nd, d, a0 = I_.n, I_.ib, I_.nc, I_.nd, I_.d, I_.a0
    h = lambda x: I_.h.get(x, Z0); p = lambda x: I_.p.get(x, Z0)
    top = n + 2 * nd + nc
    Shp = lambda x: d * sum((h(y) * p(y + x) + p(y) * h(y + x) for y in range(ib, n + 1)), Z0)
    F = lambda x: a0 * I_.W(x) + d * sum((h(t) * I_.W(x - t) for t in range(ib, n + 1)), Z0)
    phi = lambda x: d * sum((h(y) * h(y + x) for y in range(ib, n + 1)), Z0)
    zeq = lambda x: a0 * I_.Y(x) + d * sum((h(t) * (I_.Y(x - t) + I_.Y(t - x)) for t in range(ib, n + 1)), Z0) - I_.W(x) - d * sum((p(t) * I_.W(x - t) for t in range(ib, n + 1)), Z0)
    mx = lambda it: max(abs(v) for v in it)
    return dict(p_eq=mx(a0 * p(x) + Shp(x) + h(x) for x in range(ib, top)), F_is_1=mx(F(x) - 1 for x in range(ib, top)), F0=F(0) - 1,
                sum_p=d * sum(I_.p.values(), Z0) + 1, H1=mx(a0 * h(x) + phi(x) - I_.L.get(x, Z0) / d for x in range(ib, n + 1)),
                Y_eq=mx(zeq(x) for x in range(ib, top)), sum_k=I_.k.total() - 1,
                k_even=mx(I_.k.get(-x, Z0) - v for x, v in I_.k.items()), ap_rel=I_.ap - (I_.a1 + getattr(I_, 'gam', Z0) - a0))


def physical_instance(seed, grid, V, apv, ncomp=1, u='mix', geom=True, V0=False):
    """reference close to the true one: float Newton for a0 h + h o h = 1 on [b,1] and a0 tuned so that sum p = -1; p rounded to 1e-6 and corrected to
    sum p = -1 exactly, then reference() makes every fact exact.  0 <= u <= 1/a1, k = eta o eta with variance 2V, M >= 0, a1 = a0 + apv."""
    import numpy as np
    R = Rnd(seed); n, ib, nc, nd = grid; d = 1.0 / n; N = n - ib + 1
    def solve(a):
        h = np.linspace(.0, 1.2, N)
        for it in range(60):
            ph = np.array([sum(h[y] * h[y + x] for y in range(0, N - x)) * d if x < N else 0. for x in range(ib, n + 1)])      # (h o h)(x), x = ib..n
            r_ = a * h + ph - 1; J = np.eye(N) * a
            for i in range(N):
                x = ib + i
                for y in range(N):
                    if y + x < N: J[i, y] += d * h[y + x]; J[i, y + x] += d * h[y]
            st = np.linalg.solve(J, r_); h = h - st
            if abs(st).max() < 1e-14: break
        A = np.eye(N) * a
        for i in range(N):
            x = ib + i
            for j in range(N):
                y = ib + j
                if ib <= y + x <= n: A[i, j] += d * h[y + x - ib]
                if ib <= y - x <= n: A[i, j] += d * h[y - x - ib]
        return h, np.linalg.solve(A, -h)
    x0, x1 = .60, .65; f0, f1 = (solve(x)[1].sum() * d + 1 for x in (x0, x1))
    for it in range(40):
        if abs(f1 - f0) < 1e-15: break
        x0, x1, f0 = x1, x1 - f1 * (x1 - x0) / (f1 - f0), f1; f1 = solve(x1)[1].sum() * d + 1
        if abs(f1) < 1e-13: break
    _, pf = solve(x1); a0 = fmpq(round(x1 * 10 ** 6), 10 ** 6); d = fmpq(1, n)
    p = {ib + i: fmpq(round(v * 10 ** 6), 10 ** 6) for i, v in enumerate(pf)}
    p[n] += (-ONE - sum(p.values(), Z0) * d) / d
    h, hm, L, sa, W, Y, bz = reference(R, grid, p, a0, ONE); a1 = a0 + apv
    if V0: k = Meas(D0)
    else:
        q = fmpq(round(V * n * n * 10 ** 6), 10 ** 6); k = Meas({0: 1 - 2 * q, 1: q, -1: q}) if nc == 2 else None       # Z in {0,+-d}: E Z^2 = 2 q d^2 = 2V
        assert k is not None
    hh = lambda x: h[x] + apv * p[x]; Dt = Meas()
    for x in range(ib, n + 1):
        c = R.r.random(); uv = max(Z0, min(1 / a1, hh(x)))
        if u == 'mix': uv = Z0 if c < .15 else (1 / a1 if c < .3 else max(Z0, min(1 / a1, hh(x) + R.q(-.2, .2))))
        Dt[x] = d * (uv - hh(x))
    comps = rand_comps(R, ncomp, nd, d, 'delta' if V0 else 'pos'); s0 = fmpq(round(1000 * 2.718281828459045 ** (2.0 / n)), 1000); r0 = fmpq(15, 64)
    return I(n=n, ib=ib, nc=nc, nd=nd, d=d, a0=a0, a1=a1, ap=apv, h=h, p=p, W=W, Y=Y, Dt=Dt, comps=comps, k=k, sa=sa, L=L, lr=Fn(lambda x: r0 * s0 ** (x - ib)), s0=s0,
             m=a0 + hm.total(), beta0=bz, Xb=a0 * p[ib] + h[ib], kind='free', seed=seed)
