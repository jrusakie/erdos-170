# Erdos Problem 170, certificate package.  Piece ident: Section 5 and Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ident/disc.py  (tag ident) -- exact DISCRETE analogue of the identity of main-05 section 3 and of the objects it uses.

Nothing from code/main is imported; the group formulas below are transcribed from the TABLE of main-05 section 3 (not from test_identity2.py).

Grid x_k = k d, d = 1/n, k = -N..N (array index N <-> x = 0).  Conventions (the continuum ones, with integrals -> sums):
  * a MEASURE is stored by its masses, a FUNCTION by its values; a DENSITY f has values fv and masses fm = fv*d;
  * conv(a,b)[x] = sum_s a[s] b[x-s]  (measure*measure -> measure, measure*function -> function);
  * corr(a,b)[t] = sum_x a[x] b[x+t]  (= A[a,b] of main-05: image of a x b under (x,y) -> y-x);
  * pair(phi,mu) = sum_x phi[x] mu[x] (function against measure).
In this calculus every manipulation used in the paper derivation (Fubini, commutativity/associativity of convolution, evenness, A[f,g] = f^- * g)
holds EXACTLY, so the identity must hold to rounding error as soon as the discrete reference satisfies the discrete versions of the facts used.
"""
import numpy as np

HALF, ONE = 0.5, 1.0          # exact.py replaces them by fmpq(1,2), fmpq(1)


class Grid:
    def __init__(s, n, X=3.0):
        s.n = int(n); s.d = 1.0 / s.n; s.N = int(round(X * s.n)); s.L = 2 * s.N + 1
        s.k = np.arange(-s.N, s.N + 1); s.x = s.k * s.d

    def z(s):
        return np.zeros(s.L)

    def at(s, k):
        return s.N + k


def conv(a, b):
    return np.convolve(a, b, mode='same')          # equal odd lengths: centred -> centred (values beyond the window are dropped)


def rev(a):
    return a[::-1]


def corr(a, b):
    return conv(rev(a), b)


def pair(a, b):
    v = np.dot(a, b)
    return float(v) if isinstance(v, (float, np.floating)) else v


# ----------------------------------------------------------------------------------------------------------------------------------
# discrete references
# ----------------------------------------------------------------------------------------------------------------------------------
def _jac(hv, ib, n, a0, d):
    """J[t,y] = a0 delta_ty + d (h_{y+t} + h_{y-t}),  t,y in [ib,n]  (Jacobian of h -> a0 h + h o h, = a0 + S_h ; its transpose is a0 + S_h^T)."""
    H = np.zeros(2 * n + 2); H[ib:n + 1] = hv
    idx = np.arange(ib, n + 1); T = idx[:, None]; Y = idx[None, :]
    def Hg(i):
        out = np.zeros(i.shape); ok = (i >= 0) & (i <= n); out[ok] = H[i[ok]]; return out
    return a0 * np.eye(len(idx)) + d * (Hg(Y + T) + Hg(Y - T))


def _phi_vals(hv, ib, n, d):
    H = np.zeros(n + 1); H[ib:] = hv
    return d * np.convolve(H[::-1], H)[n:2 * n + 1]      # phi_t = d sum_x h_x h_{x+t}, t = 0..n (values)


def solve_h(n, ib, a0, hv, d, tol=1e-15, itmax=60):
    """Newton for the discrete fixed point a0 h_t + d sum_x h_x h_{x+t} = 1, t = ib..n (h = 0 off [ib,n])."""
    hv = hv.copy()
    for _ in range(itmax):
        res = a0 * hv + _phi_vals(hv, ib, n, d)[ib:] - 1.0
        st = np.linalg.solve(_jac(hv, ib, n, a0, d), res); hv -= st
        if np.abs(st).max() < tol:
            break
    res = a0 * hv + _phi_vals(hv, ib, n, d)[ib:] - 1.0
    return hv, np.abs(res).max()


def _W_extend(wv, hv, ib, n, a0, d, kmax, ones=None):
    """values W(k d), k = 0..kmax: 0 below ib, w on [ib,n], beyond n the recursion a0 W(x) + d sum_s h_s W(x-s) = target(x)."""
    W = np.zeros(kmax + 1); W[ib:n + 1] = wv; s = np.arange(ib, n + 1)
    for k in range(n + 1, kmax + 1):
        tgt = 1.0 if ones is None else ones[k]
        W[k] = (tgt - d * np.dot(hv, W[k - s])) / a0
    return W


def faithful_reference(n, ib, a0_start, hv_start, verbose=False):
    """Discrete reference satisfying ALL the facts listed in main-05 section 3 exactly (to rounding):
       a0 h + h o h = 1 on [b,1] (Lebesgue = mass d per lag, |t|<=1), W even, 0 on (-b,b), F = W*mu* = 1 on [b,3], F(0) = 1 (a0 tuned),
       p solves a0 p + S_h p = -h on [b,1] (so sum p = -1), Y solves a0 Y + S_h^T Y = W + W*p on [b,1.2] (Y = 0 elsewhere)."""
    d = 1.0 / n

    def F0(a0, hv):
        hv, r = solve_h(n, ib, a0, hv, d)
        J = _jac(hv, ib, n, a0, d); wv = np.linalg.solve(J.T, np.ones(len(hv)))
        return d * np.dot(hv, wv) - 1.0, hv, r
    a, b_ = a0_start, a0_start * 1.0005
    fa, hva, _ = F0(a, hv_start); fb, hvb, _ = F0(b_, hva)
    for _ in range(40):                                     # secant on a0 for F(0) = 1
        c = b_ - fb * (b_ - a) / (fb - fa); fc, hvc, r = F0(c, hvb)
        a, fa, hva, b_, fb, hvb = b_, fb, hvb, c, fc, hvc
        if abs(fc) < 1e-15:
            break
    a0, hv = b_, hvb
    return reference_from_h(n, ib, a0, hv, ell='lebesgue')


def reference_from_h(n, ib, a0, hv, ell='lebesgue', W_values=None, p_values=None, Y_tail=None, rng=None, X=3.0):
    """Builds every reference object on the grid from (a0, h).  ell='lebesgue': ell = mass d on |t|<=n (then (R2) must hold for hv);
       ell='fit': ell := a0 h + h o h on [b,1] (so (R2) holds by definition, h arbitrary), = d on |t|<b, 0 beyond 1.
       W_values: None -> the faithful W (F = 1 on [b,3]); else an array of values W(kd), k = 0..N (even extension, zero below ib forced).
       p_values: None -> faithful p = -A^{-1}h; else values on [ib,n].   Y always solves its equation on [b,1] and, by the explicit
       recursion, on (1, 1.2]; Y_tail (optional): replace Y on (k0, 1.2] by arbitrary values (k0 given in Y_tail[0])."""
    g = Grid(n, X); d = g.d; N = g.N; P = n - ib + 1; s_idx = np.arange(ib, n + 1)
    J = _jac(hv, ib, n, a0, d)
    hm = g.z(); hm[g.at(s_idx)] = hv * d
    if W_values is None:
        wv = np.linalg.solve(J.T, np.ones(P)); Wk = _W_extend(wv, hv, ib, n, a0, d, N)
    else:
        Wk = np.array(W_values, float).copy(); Wk[:ib] = 0.0
    Wv = Wk[np.abs(g.k)]                                    # even, zero on |x| < b
    if p_values is None:
        pv = np.linalg.solve(J, -hv)
    else:
        pv = np.array(p_values, float)
    pm = g.z(); pm[g.at(s_idx)] = pv * d
    Wp = conv(pm, Wv)                                       # W*p (function)
    # Y : a0 Y + S_h^T Y = W + W*p  on [ib,n] (closed system), then recursion on (n, 1.2 n]
    kY = int(round(1.2 * n)); Yk = np.zeros(kY + 1)
    Yk[ib:n + 1] = np.linalg.solve(J.T, Wv[g.at(s_idx)] + Wp[g.at(s_idx)])
    for k in range(n + 1, kY + 1):
        t = np.arange(max(k - n, ib), k - ib + 1)
        Yk[k] = (Wv[g.at(k)] + Wp[g.at(k)] - d * np.dot(Yk[t], hv[k - t - ib])) / a0
    if Y_tail is not None:
        k0, vals = Y_tail; Yk[k0 + 1:kY + 1] = vals[:kY - k0]
    Yv = g.z(); Yv[g.at(np.arange(0, kY + 1))] = Yk
    mus = hm.copy(); mus[N] += a0
    phim = corr(hm, hm)                                     # phi as a measure (masses)
    if ell == 'lebesgue':
        ellm = np.where(np.abs(g.k) <= n, d, 0.0)
    else:
        ellm = np.where(np.abs(g.k) <= n, d, 0.0); band = (np.abs(g.k) >= ib) & (np.abs(g.k) <= n)
        ellm[band] = (a0 * (hm + rev(hm)) + phim)[band]
    sigam = np.where(np.abs(g.k) < ib, phim - ellm, 0.0)    # waste of the reference (masses), incl. lag 0
    m = a0 + hm.sum()
    F = conv(mus, Wv); Fh = conv(hm, Wv)
    SY = conv(hm, Yv + rev(Yv))                             # S_h^T Y (x) = int Y(t)[h(x-t)+h(x+t)] dt
    zeta = np.where(g.x > 0, Wp - SY, 0.0)                  # zeta^ = W*p - S_h^T Y on x > 0
    chib = (g.k >= ib).astype(float)                        # 1_[b,inf)
    R = dict(g=g, n=n, ib=ib, a0=a0, b=ib * d, d=d, hv=hv, hm=hm, pm=pm, Wv=Wv, Yv=Yv, mus=mus, phim=phim, ellm=ellm, sigam=sigam,
             m=m, F=F, Fh=Fh, SY=SY, zeta=zeta, chib=chib, kY=kY, Wp=Wp)
    # residuals of the facts (reported, not assumed)
    band = (g.k >= ib) & (g.k <= n)
    R['res_R2'] = np.abs((a0 * hm + phim - ellm)[band]).max() / d
    R['res_F1'] = np.abs((F - 1.0)[(g.k >= ib) & (g.k <= N - n - 1)]).max()
    R['F0'] = F[N]; R['sum_p'] = pm.sum()
    R['res_p'] = np.abs((a0 * pm + corr(hm, pm) + corr(pm, hm) + hm)[band]).max() / d
    yb = (g.k >= ib) & (g.k <= kY)
    R['res_Y'] = np.abs((a0 * Yv + SY - Wv - Wp)[yb]).max()
    return R


# ----------------------------------------------------------------------------------------------------------------------------------
# the measure mu1 and the decomposition of main-05 section 2
# ----------------------------------------------------------------------------------------------------------------------------------
def make_state(R, rng, nc, ndel, comps=None, a1=None, lam=4.0, l0=.055, Lam=None, beta0=None, gapmass=.3, e_mode='excess',
               natoms=12, atom=.01, wobble=.5):
    """nc: cluster atoms on indices 0..nc-1 (c = nc d);  ndel: filter half-width in grid steps (delta = ndel d).
       comps: list of (eta_i, M_i values) for a mixture K = sum eta_i M_i*M_i (default: one filter).
       Returns the dict of every object of main-05 sections 2-3."""
    g = R['g']; d = g.d; N = g.N; n = R['n']; ib = R['ib']; a0 = R['a0']; hm = R['hm']; pm = R['pm']
    S = dict(R)
    if a1 is None:
        a1 = a0 + .02 * rng.normal()
    cl = g.z(); ii = rng.integers(0, nc, 6); np.add.at(cl, g.at(ii), rng.random(6) + .05); cl *= a1 / cl.sum(); eta = cl / a1
    tau = g.z(); x = g.x
    sel = (x > .17) & (g.k <= n); tau[sel] = (hm * (1 + wobble * np.sin(9 * x + 6 * rng.random())))[sel]
    gsel = (g.k >= nc) & (x <= R['b'] + .03); tau[gsel] += gapmass * d * rng.random(gsel.sum())          # mass in the gap region
    ia = rng.integers(nc, n + 1, natoms); np.add.at(tau, g.at(ia), atom * rng.random(natoms))
    mu1 = cl + tau
    k = corr(eta, eta); h2 = corr(eta, tau); mu2 = h2.copy(); mu2[N] += a1
    rho1 = corr(mu1, mu1)
    assert abs(h2[:N + 1]).max() == 0.0 and abs(h2[g.at(n + 1):]).max() == 0.0          # h2 lives on (0,1]
    G = np.where((g.k >= 1) & (g.k < ib), h2, 0.0); rest = np.where((g.k >= ib) & (g.k <= n), h2, 0.0)
    if e_mode == 'excess':
        e = np.maximum(rest - d / a1, 0.0) * rng.random(g.L)
    else:                                                   # any split: random fraction of h2 on [b,1]
        e = rest * rng.random(g.L)
    u = rest - e; D = u - hm
    gam = G.sum(); al = a1 - a0; ap = al + gam
    Dt = D - ap * pm; hh = hm + ap * pm
    J = mu1.sum() - R['m']
    if comps is None:
        jj = np.arange(-ndel, ndel + 1) * d; dl = ndel * d
        Mv = g.z(); Mv[g.at(np.arange(-ndel, ndel + 1))] = np.maximum(0, 1 - (jj / dl) ** 2) * (1 + .3 * np.cos(150 * jj))
        Mv /= Mv.sum() * d; comps = [(1.0, Mv)]
    Km = g.z(); fs = []; gD = g.z()
    if Lam is None:
        Lam = l0 * np.exp(lam * (x - R['b']))
    for et, Mv in comps:
        Mm = Mv * d; Km += et * conv(Mm, Mm)
        fm = conv(Mm, Dt); fs.append((et, Mv, Mm, fm))                         # f_i = M_i * D~  (masses)
        gD += et * conv(Mv, Lam * fm)                                           # M_i * (Lam f_i)  (function)
    Kv = Km / d
    KW = conv(Km, R['Wv']); KY = conv(Km, R['Yv'])
    gfun = gD + ap * KY
    y = KW - gfun - rev(gfun)
    sig = rho1 - R['ellm']
    if beta0 is None:
        beta0 = -R['zeta'][g.at(ib)]
    S.update(a1=a1, eta=eta, tau=tau, mu1=mu1, k=k, h2=h2, mu2=mu2, rho1=rho1, G=G, e=e, u=u, D=D, gam=gam, al=al, ap=ap, Dt=Dt, hh=hh,
             J=J, comps=comps, fs=fs, Km=Km, Kv=Kv, KW=KW, KY=KY, gD=gD, gfun=gfun, y=y, sig=sig, Lam=Lam, beta0=beta0, nc=nc, ndel=ndel)
    return S


# ----------------------------------------------------------------------------------------------------------------------------------
# left-hand side, sub-identities (3.1)-(3.3) and the 17 groups
# ----------------------------------------------------------------------------------------------------------------------------------
def lhs(S):
    return S['J'] + S['J'] ** 2 / (2 * S['m']) - HALF * pair(conv(S['k'], S['y']), S['sig'])


def subidentities(S):
    g = S['g']; N = g.N; d = g.d; m = S['m']; a1 = S['a1']; k = S['k']
    out = {}
    # (3.2) rho2 = k*rho1 + a1 (h2e - k*h2e) + a1^2 (delta0 - k*k)
    rho2 = corr(S['mu2'], S['mu2']); h2e = S['h2'] + rev(S['h2']); kk = conv(k, k); d0 = g.z(); d0[N] = ONE
    rhs32 = conv(k, S['rho1']) + a1 * (h2e - conv(k, h2e)) + a1 ** 2 * (d0 - kk)
    out['(3.2) max|rho2 - rhs| / max|rho2|'] = np.abs(rho2 - rhs32).max() / np.abs(rho2).max()
    # also the two steps: A[h2,h2] = k*(tau o tau),  rho1 = a1^2 k + a1 h2e + tau o tau
    tt = corr(S['tau'], S['tau'])
    out['A[h2,h2]-k*(tau o tau)'] = np.abs(corr(S['h2'], S['h2']) - conv(k, tt)).max()
    out['rho1 - (a1^2 k + a1 h2e + tau o tau)'] = np.abs(S['rho1'] - (a1 ** 2 * k + a1 * h2e + tt)).max()
    # (3.1)
    nu = S['mu2'] - S['mus']; KF = conv(S['Km'], S['F']); Kv_ = conv(S['Km'], 1 - m * S['Wv']); rhos = corr(S['mus'], S['mus'])
    r31 = pair(1 - KF, nu) + pair(conv(nu, Kv_), nu) / (2 * m) + HALF * pair(S['KW'], rho2 - rhos)
    l31 = S['J'] + S['J'] ** 2 / (2 * m)
    out['(3.1) lhs'] = l31; out['(3.1) lhs - rhs'] = l31 - r31
    out['nu(R) - J'] = nu.sum() - S['J']
    # (3.3)
    ell = S['ellm']; EW = pair(1 - KF, nu) + pair(conv(nu, Kv_), nu) / (2 * m) + HALF * pair(S['KW'], conv(k, ell) - rhos + a1 * (h2e - conv(k, h2e)) + a1 ** 2 * (d0 - kk))
    Rm = corr(S['h2'], S['h2']) + a1 * conv(k, h2e) + a1 ** 2 * kk - conv(k, ell)
    out['R - k*sigma'] = np.abs(Rm - conv(k, S['sig'])).max()
    out['(3.3) E_total - (E_W + <g,R>)'] = lhs(S) - (EW + pair(S['gfun'], Rm))
    out['rho* - (a0^2 d0 + ell + sig_a)'] = np.abs(rhos - (S['a0'] ** 2 * d0 + ell + S['sigam'])).max()
    out['KW(0)'] = S['KW'][N]; out['K2W(0)'] = conv(k, S['KW'])[N]
    return out


def groups(S):
    """The 17 groups of main-05 section 3, transcribed from the table (mixture-aware: Q and ell are sums over the components)."""
    g = S['g']; N = g.N; d = g.d; m = S['m']; a0 = S['a0']; a1 = S['a1']; k = S['k']; ap = S['ap']; al = S['al']; gam = S['gam']
    Km = S['Km']; KW = S['KW']; KY = S['KY']; Wv = S['Wv']; Yv = S['Yv']; hm = S['hm']; pm = S['pm']; phim = S['phim']; sigam = S['sigam']
    F = S['F']; Fh = S['Fh']; Dm = S['D']; Dt = S['Dt']; hh = S['hh']; G = S['G']; e = S['e']; um = hm + Dm; Lam = S['Lam']; gD = S['gD']
    one_m = ONE - F
    kc = lambda a: conv(k, a); K1 = lambda a: conv(Km, a); osc = lambda a: a - a[N]
    K2m = conv(k, Km); K2W = conv(K2m, Wv); q = KW - K2W; kk = conv(k, k)
    d0 = g.z(); d0[N] = ONE; dp = d0 + pm
    T = {}
    T['TW'] = -HALF * pair(q, S['ellm'] - a0 * (hm + rev(hm))) - HALF * pair(KW, sigam)
    T['KK'] = -HALF * a1 ** 2 * pair(KW, kk)
    T['P1'] = pair(conv(K2m, one_m), Dm)
    chib = S['chib']; tau_ = kc(K1(1 - chib)); beta0 = S['beta0']
    T['b0'] = ap * beta0 * pair(tau_, Dt)
    zeta = S['zeta']; psi = kc(zeta * chib) - zeta - beta0 * kc(1 - chib)
    T['psi'] = ap * pair(K1(psi), Dt)
    T['ell'] = sum(et * pair(-conv(Mm, Fh - kc(Fh)) + Lam * conv(Mv, phim - kc(phim)), fm)   # ell_i = -M_i*(Fh-k*Fh) + Lam M_i*(phi-k*phi)
                   for et, Mv, Mm, fm in S['fs'])                                   # (M*density = conv(M values, masses))
    T['LS'] = pair(gD, kc(sigam) + a1 ** 2 * kk)
    R0 = phim - kc(phim) + kc(sigam) + a1 ** 2 * kk
    T['A1'] = ap * (K1(one_m)[N] + pair(q, hm) - pair(K1(Fh - kc(Fh)), pm) + pair(KY, R0))
    rhop = kc(hm + a0 * pm) + corr(hm, pm) + corr(pm, hm)
    T['B'] = ap ** 2 * (-HALF * pair(conv(dp, KW), dp) + pair(q, pm) + pair(KY, rhop) + ap * pair(KY, kc(pm) + corr(pm, pm)))
    T['Lrho'] = ap * pair(gD, rhop) + ap ** 2 * pair(gD, kc(pm) + corr(pm, pm))
    T['KYD'] = ap ** 2 * pair(KY, kc(Dt) + corr(pm, Dt) + corr(Dt, pm))
    def Qf(fm):                                                                  # Q(f) of the table, f given by its masses
        fv = fm / d
        return (-HALF * pair(conv(fm, Wv), fm) + a1 * pair(Lam * fv, kc(fm)) + pair(Lam * fv, corr(um, fm) + corr(fm, hh))
                + ap * pair(Yv, corr(fm, fm)))
    T['Q'] = sum(et * Qf(fm) for et, Mv, Mm, fm in S['fs'])
    T['Gmain'] = (pair(osc(conv(K2m, one_m)) - osc(K1(Fh - kc(Fh))) - al * K2W - ap * osc(conv(pm, KW)), G)
                  - gam * pair(q, hh) - HALF * pair(conv(G, KW), G))
    T['GD'] = -pair(conv(Dt, KW), G) + gam * pair(K2W, Dt)
    RG = corr(G, hh) - gam * kc(hh) + corr(G, Dt) + a1 * kc(G) + corr(G, G)
    T['Gg'] = pair(gD + ap * KY, RG) - gam * ap * pair(KY, kc(Dt))
    T['J2'] = S['J'] ** 2 / (2 * m)
    T['e'] = (pair(K1(one_m) + a1 * q - ap * conv(dp, KW) - conv(G, KW) + gam * KW - conv(Dt, KW), e) - HALF * pair(conv(e, KW), e)
              + pair(S['gfun'], a1 * kc(e) + corr(um, e) + corr(e, um) + corr(G, e) + corr(e, e)))
    return T


def check(S):
    L = lhs(S); T = groups(S); rhs = sum(T.values()); scale = max(abs(v) for v in T.values())
    return L, rhs, T, scale
