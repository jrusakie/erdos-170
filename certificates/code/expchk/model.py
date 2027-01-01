# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/model.py -- discrete analogue (exact rationals) of the objects of budB-01 sections 3-4 and of the 17 groups of main-05 section 3.

Nothing is imported from the programs of other pieces.  The formulas below are transcribed from the NOTES:
  * the 17 groups: table of main-05 section 3 (also printed in ident-01 4.3);
  * the gap expansion: budB-01 (3.1) (Psi_x, L0_x, Delta, beta0_x, c_1, c_f), the six sign steps 3.2, n(x) of (3.2);
  * the excess expansion: budB-01 (4.1)-(4.2) (C(t), E_t, refl, c_f), the G-e / e-e bounds (4.3) and the cubic bound 4.3;
  * smallv-01 3.1 (regrouping and the expectation forms of T4, T5, T6, Jb, J1).
Lattice conventions (pf.py): x_k = k d, d = 1/n; measures = masses, functions = values; a density has values v and masses v d.
Translation of the continuum notation:   int f(x) g(x+t) dx -> corr(f, g)(t);  (M*phi) for a function phi -> conv(M masses, phi values);
  M*(Lam f~) -> conv(M values, Lam * f~ masses);  int_{1-x}^1 phi -> d * sum_{n-x < t <= n} phi(t);  CS(y) = sum_{j<=y} K(j).
The point b is the grid point ib, 1 is the grid point n, the cluster lives on 0..nc-1 (c = nc d), the filter on |j| <= ndel (delta = ndel d).
"""
import random
from pf import PF, Q, Z, ONE, HALF, conv, corr, pair, oscat, const, delta, step_ge, step_lt, abs_ge, cumsum_le


def grid_params(n):
    ib = round(.16 * n); nc = max(2, round(.05 * n)); ndel = (ib - nc) // 2
    assert nc + 2 * ndel <= ib
    return ib, nc, ndel


def rnd(r, lo, hi, den=24):
    return Q(r.randint(round(lo * den), round(hi * den)), den)


class Inst:
    """All objects of budB 3-4 built from primitive data.
    Primitive data: n, ib, nc, ndel; a0, a1, ap (alpha'); G (measure on (0,b)), e (measure), Dtv (values of D~), hv, pv (values of h, p),
    W, Y (functions), comps = [(eta_i, Mv_i)] (filter components, values), k (cluster law, measure), lr (function, Lam = lr^2), m,
    optional wb, Yb, c1, beta0, s0 (exponential base of a geometric Lam: Lam(j+1)/Lam(j) = s0^2 on I)."""

    def __init__(s, n, ib, nc, ndel, a0, a1, ap, G, e, Dtv, hv, pv, W, Y, comps, k, lr, m, wb=None, Yb=None, c1=None, beta0=None, s0=None):
        s.n, s.ib, s.nc, s.ndel = n, ib, nc, ndel
        d = Q(1, n); s.d = d
        s.a0, s.a1, s.ap = a0, a1, ap
        s.al = a1 - a0
        s.G, s.e, s.Dtv, s.hv, s.pv, s.W, s.Y, s.k, s.lr, s.m = G, e, Dtv, hv, pv, W, Y, k, lr, m
        s.gam = G.total()
        s.hm = hv * d; s.pm = pv * d
        s.hhv = hv + pv * ap; s.hhm = s.hhv * d                      # h^ = h + alpha' p
        s.Dtm = Dtv * d                                              # D~ (masses)
        s.um = s.hhm + s.Dtm                                         # u = h^ + D~
        s.Lam = lr * lr
        s.wb = W.at(ib) if wb is None else wb                        # w(b) := W(b) (value at the grid point b)
        s.Yb = Y.at(ib) if Yb is None else Yb                        # Y(b)
        s.c1 = (ONE / a0 - ap / (a0 * a0)) if c1 is None else c1     # c_1 = 1/a0 - alpha'/a0^2 (budB 3.1)
        s.beta0 = beta0; s.s0 = s0
        # filter
        s.comps = []
        K = PF(0, [])
        gD = PF(0, [])
        for eta, Mv in comps:
            Mm = Mv * d
            f = conv(Mm, s.Dtm)                                      # f~_i = M_i * D~ (masses)
            fv = f / d
            c = dict(eta=eta, Mv=Mv, Mm=Mm, f=f, fv=fv, Fm=lr * f)  # F_i = sqrt(Lam) f~_i (masses)
            K = K + conv(Mm, Mm) * eta
            gD = gD + conv(Mv, s.Lam * f) * eta                      # sum eta_i M_i*(Lam f~_i)  (= MLf)
            s.comps.append(c)
        s.K = K; s.gD = gD
        s.K2 = conv(k, K)
        s.KW = conv(K, W); s.K2W = conv(k, s.KW); s.q = s.KW - s.K2W
        s.KY = conv(K, Y)
        s.g = gD + s.KY * ap                                         # g = MLf + alpha' KY
        s.mus = delta(0, a0) + s.hm
        s.Fref = conv(s.mus, W); s.Fh = conv(s.hm, W); s.omF = 1 - s.Fref
        s.CS = cumsum_le(K)
        s._cache = {}

    # ------------------------------------------------------------------ helpers
    def cache(s, key, fun):
        if key not in s._cache:
            s._cache[key] = fun()
        return s._cache[key]

    def Fnorm2(s):
        """sum_i eta_i |F_i|^2, |F|^2 = int F^2 = sum F_masses^2 / d"""
        tot = Z
        for c in s.comps:
            tot += c['eta'] * sum((v * v for v in c['Fm'].c), Z) / s.d
        return tot

    # ================================================================== the gap groups (table of main-05 section 3)
    def gap_groups(s):
        G, gam, al, ap, a1, k = s.G, s.gam, s.al, s.ap, s.a1, s.k
        K2omF = s.cache('K2omF', lambda: conv(s.K2, s.omF))
        KFkF = s.cache('KFkF', lambda: conv(s.K, s.Fh - conv(k, s.Fh)))
        KWp = s.cache('KWp', lambda: conv(s.pm, s.KW))
        lo, hi = G.o, G.hi
        lin = Z
        for x in range(lo, hi):
            gx = G.at(x)
            if gx != 0:
                lin += (oscat(K2omF, x) - oscat(KFkF, x) - al * s.K2W.at(x) - ap * oscat(KWp, x)) * gx
        NGG = pair(conv(G, s.KW), G)
        Gmain = lin - gam * pair(s.q, s.hhm) - HALF * NGG
        GD = -pair(conv(s.Dtm, s.KW), G) + gam * pair(s.K2W, s.Dtm)
        RG = corr(G, s.hhm) - conv(k, s.hhm) * gam + corr(G, s.Dtm) + conv(k, G) * a1 + corr(G, G)
        Gg = pair(s.g, RG) - gam * ap * pair(s.KY, conv(k, s.Dtm))
        return Gmain, GD, Gg

    # ================================================================== budB (3.1): Psi_x
    def Delta_pairs(s, c):
        """<Delta^(i), F_i> split as outer (1/sqrt(Lam) part) and inner (sqrt(Lam) part); Delta = [P_o - k*P_o]/sqrt(Lam) + sqrt(Lam)[P_i - k*P_i]"""
        def comp():
            Po = -conv(c['Mm'], s.W) + conv(c['Mm'], s.Y) * s.ap       # P_o = -M*W + alpha' M*Y
            Pi = conv(c['Mm'], s.hhv)                                # P_i = M*h^
            kPo = conv(s.k, Po); kPi = conv(s.k, Pi)
            Fm = c['Fm']; out_ = Z; in_ = Z
            for j, Fv in enumerate(Fm.c):
                if Fv == 0:
                    continue
                t = Fm.o + j; l = s.lr.at(t)
                out_ += (Po.at(t) - kPo.at(t)) / l * Fv
                in_ += l * (Pi.at(t) - kPi.at(t)) * Fv
            return out_, in_
        return s.cache(('Delta', id(c)), comp)

    def L0_parts(s, c, x):
        """<L0_x^(i), F_i> split as outer and inner parts (budB 3.1):
        L0_x(s) = {-[(M*W_c)(s-x) - (M*W_c)(s)] + alpha'[(M*Y_c)(s-x) - (M*Y_c)(s)]}/sqrt(Lam(s)) + sqrt(Lam(s))[(M*h^_c)(s+x) - (M*h^_c)(s)],
        W_c = W - w(b) 1_{|y|>=b},  Y_c = Y - Y(b) 1_[b,inf),  h^_c = h^ + c_1 1_(1,inf)."""
        def mk():
            Wc = s.W - abs_ge(s.ib) * s.wb
            Yc = s.Y - step_ge(s.ib) * s.Yb
            hhc = s.hhv + step_ge(s.n + 1) * s.c1
            return conv(c['Mm'], Wc), conv(c['Mm'], Yc), conv(c['Mm'], hhc)
        MWc, MYc, Mhc = s.cache(('L0fun', id(c)), mk)
        Fm = c['Fm']; out_ = Z; in_ = Z
        for j, Fv in enumerate(Fm.c):
            if Fv == 0:
                continue
            t = Fm.o + j; l = s.lr.at(t)
            o = -(MWc.at(t - x) - MWc.at(t)) + s.ap * (MYc.at(t - x) - MYc.at(t))
            i = Mhc.at(t + x) - Mhc.at(t)
            out_ += o / l * Fv
            in_ += l * i * Fv
        return out_, in_

    def beta0_int(s, x, meas):
        """int beta0_x d(meas), beta0_x(r) = CS(r-b) - CS(r-b-x)"""
        tot = Z
        for j, v in enumerate(meas.c):
            if v != 0:
                r = meas.o + j
                tot += (s.CS.at(r - s.ib) - s.CS.at(r - s.ib - x)) * v
        return tot

    def int_last(s, fun, x):
        """int_{1-x}^1 fun  ->  d * sum_{t = n-x+1}^{n} fun(t)"""
        return s.d * sum((fun.at(t) for t in range(s.n - x + 1, s.n + 1)), Z)

    def cf_at(s, c, x):
        """c_f(x) = int Lam(s) f~(s) f~(s+x) ds"""
        f = c['f']; fv = c['fv']; tot = Z
        for j, v in enumerate(f.c):
            if v != 0:
                t = f.o + j
                tot += s.Lam.at(t) * v * fv.at(t + x)
        return tot

    def refl_at(s, c, t):
        """refl(t) = int Lam(s) f~(s) f~(t-s) ds"""
        f = c['f']; fv = c['fv']; tot = Z
        for j, v in enumerate(f.c):
            if v != 0:
                u = f.o + j
                tot += s.Lam.at(u) * v * fv.at(t - u)
        return tot

    def psi_terms(s, x):
        """the 12 terms of Psi_x (budB (3.1)), coupling split into L0 and Delta"""
        al, ap, a1, k = s.al, s.ap, s.a1, s.k
        KomF = s.cache('KomF', lambda: conv(s.K, s.omF))
        KWp = s.cache('KWp', lambda: conv(s.pm, s.KW))                   # K*(W*p) = (K*W)*p
        Psi6 = s.cache('Psi6', lambda: corr(s.KY, s.hhm))               # Psi6(y) = int KY(z) h^(z+y) dz
        kPsi6_0 = s.cache('kPsi6_0', lambda: conv(k, Psi6).at(0))
        kKY = s.cache('kKY', lambda: conv(k, s.KY))
        kgD = s.cache('kgD', lambda: conv(k, s.gD))
        qh = s.cache('qh', lambda: pair(s.q, s.hhm))
        T = {}
        T['oscKomF'] = oscat(KomF, x)
        T['-alKW'] = -al * s.KW.at(x)
        T['a1q'] = a1 * s.q.at(x)
        T['T4'] = -ap * oscat(KWp, x)
        T['T5'] = -qh
        T['T6'] = ap * (Psi6.at(x) - kPsi6_0)
        T['T7'] = a1 * ap * kKY.at(x)
        L0 = Z; De = Z
        for c in s.comps:
            o, i = s.L0_parts(c, x); do, di = s.Delta_pairs(c)
            L0 += c['eta'] * (o + i); De += c['eta'] * (do + di)
        T['<L0,F>'] = L0
        T['<Delta,F>'] = De
        T['jumpWY'] = (s.wb - ap * s.Yb) * s.beta0_int(x, s.Dtm)
        T['jumph'] = -s.c1 * s.int_last(s.gD, x)
        T['c_f'] = sum((c['eta'] * s.cf_at(c, x) for c in s.comps), Z)
        T['S13'] = a1 * kgD.at(x)
        return T

    def rhs31(s):
        G = s.G; tot = Z; per = {}
        for x in range(G.o, G.hi):
            gx = G.at(x)
            if gx != 0:
                T = s.psi_terms(x); per[x] = T
                tot += sum(T.values(), Z) * gx
        NGG = pair(conv(G, s.KW), G)
        return tot - HALF * NGG + pair(s.g, corr(G, G)), per

    # ---------------------------------------------------------------- simplifications (a), (b) of budB 3.1
    def simplification_a(s, xs):
        """(a): osc(K2*(1-F)) - osc(K*(Fh - k*Fh)) - alpha K2W = osc(K*(1-F)) - alpha KW + a1 q  (pointwise), via
        K2*(1-F) = K*(1-F) + K*(Fh - k*Fh) + a0 q (as functions) and q(0) = 0."""
        K2omF = s.cache('K2omF', lambda: conv(s.K2, s.omF))
        KFkF = s.cache('KFkF', lambda: conv(s.K, s.Fh - conv(s.k, s.Fh)))
        KomF = s.cache('KomF', lambda: conv(s.K, s.omF))
        aux = K2omF - KomF - KFkF - s.q * s.a0                          # must be the zero function (tails included)
        res = [oscat(K2omF, x) - oscat(KFkF, x) - s.al * s.K2W.at(x) - (oscat(KomF, x) - s.al * s.KW.at(x) + s.a1 * s.q.at(x)) for x in xs]
        return aux, s.q.at(0), res

    def simplification_b(s, x):
        """(b): the D~-linear parts of GD and Gg (per unit gap mass at x) = <L0_x + Delta, F> + (w(b) - alpha'Y(b)) int beta0_x D~ - c_1 int_{1-x}^1 MLf,
        split into the W,Y part (outer) and the h^ part (inner); plus c_f(x) = <MLf, D~(.+x)>."""
        k, ap = s.k, s.ap
        K2W_D = s.cache('K2W_D', lambda: pair(s.K2W, s.Dtm))
        KYkD = s.cache('KYkD', lambda: pair(s.KY, conv(k, s.Dtm)))
        KWD = s.cache('KWD', lambda: conv(s.Dtm, s.KW))
        cKYD = s.cache('cKYD', lambda: corr(s.KY, s.Dtm))
        cgh = s.cache('cgh', lambda: corr(s.gD, s.hhm))
        kgh = s.cache('kgh', lambda: pair(conv(k, s.gD), s.hhm))
        cgD = s.cache('cgD', lambda: corr(s.gD, s.Dtm))
        lhs_out = -KWD.at(x) + K2W_D + ap * cKYD.at(x) - ap * KYkD
        lhs_in = cgh.at(x) - kgh
        ro = Z; ri = Z
        for c in s.comps:
            o, i = s.L0_parts(c, x); do, di = s.Delta_pairs(c)
            ro += c['eta'] * (o + do); ri += c['eta'] * (i + di)
        rhs_out = ro + (s.wb - ap * s.Yb) * s.beta0_int(x, s.Dtm)
        rhs_in = ri - s.c1 * s.int_last(s.gD, x)
        cf = sum((c['eta'] * s.cf_at(c, x) for c in s.comps), Z)
        return lhs_out - rhs_out, lhs_in - rhs_in, cgD.at(x) - cf

    # ================================================================== the e-group and budB (4.1)
    def egroup(s):
        k, a1, ap, gam, G, e = s.k, s.a1, s.ap, s.gam, s.G, s.e
        KomF = s.cache('KomF', lambda: conv(s.K, s.omF))
        dp = delta(0) + s.pm
        coef = KomF + s.q * a1 - conv(dp, s.KW) * ap - conv(G, s.KW) + s.KW * gam - conv(s.Dtm, s.KW)
        quad = -HALF * pair(conv(e, s.KW), e)
        gpart = pair(s.g, conv(k, e) * a1 + corr(s.um, e) + corr(e, s.um) + corr(G, e) + corr(e, e))
        return pair(coef, e) + quad + gpart

    def y(s):
        return s.cache('y', lambda: s.KW - s.g - s.g.rev())

    def lhs41(s):
        Ee = s.egroup()
        cross = s.e.total() * s.Dtm.total() / s.m                       # |e| int D~ / m
        ky = pair(conv(s.k, s.y()), s.e) * s.a1                         # a1 int (k*y) de
        return Ee + cross + ky, dict(egroup=Ee, cross=cross, a1ky=ky)

    def C_fun(s):
        """C(t) = 1 - K*Fh - alpha' K*zeta + alpha'^2 K*(S_p^T Y), zeta = W*p - S_h^T Y, S_h^T Y = h*(Y + Y^-)"""
        def mk():
            Yev = s.Y + s.Y.rev()
            zeta = conv(s.pm, s.W) - conv(s.hm, Yev)
            SpY = conv(s.pm, Yev)
            return 1 - conv(s.K, s.Fh) - conv(s.K, zeta) * s.ap + conv(s.K, SpY) * (s.ap * s.ap)
        return s.cache('Cfun', mk)

    def Et_pair(s, c, t, variant='budB'):
        """<E_t^(i), F_i> with E_t(s) = [1/m - (M*W)(t-s) + alpha'((M*Y)(t-s) + (M*Y)(s-t))]/sqrt(Lam(s)) + sqrt(Lam(s))[(M*h^)(t-s) + (M*h^)(t+s)].
        variant 'double' : smallv's coded form, alpha' term = 2 alpha' (M*Yev)(t-s), Yev(u) = Y(|u|) (the error found by v-smallv);
        variant 'noY'    : without the alpha' Y term;  variant 'main05': main-05 section 10's form with u in place of h^ and no alpha'Y term."""
        def mk():
            Yev = s.Y + s.Y.rev()
            return conv(c['Mm'], s.W), conv(c['Mm'], s.Y), conv(c['Mm'], Yev), conv(c['Mm'], s.hhv), conv(c['Mm'], s.um / s.d)
        MW, MY, MYev, Mhh, Mu = s.cache(('Etfun', id(c)), mk)
        Fm = c['Fm']; tot = Z; invm = ONE / s.m
        for j, Fv in enumerate(Fm.c):
            if Fv == 0:
                continue
            u = Fm.o + j; l = s.lr.at(u)
            if variant == 'budB':
                o = invm - MW.at(t - u) + s.ap * (MY.at(t - u) + MY.at(u - t)); i = Mhh.at(t - u) + Mhh.at(t + u)
            elif variant == 'double':
                o = invm - MW.at(t - u) + 2 * s.ap * MYev.at(t - u); i = Mhh.at(t - u) + Mhh.at(t + u)
            elif variant == 'noY':
                o = invm - MW.at(t - u); i = Mhh.at(t - u) + Mhh.at(t + u)
            elif variant == 'main05':
                o = invm - MW.at(t - u); i = Mu.at(t - u) + Mu.at(t + u)
            else:
                raise ValueError(variant)
            tot += o / l * Fv + l * i * Fv
        return tot

    def exc_terms(s, t, variant='budB'):
        C = s.C_fun().at(t)
        Et = sum((c['eta'] * s.Et_pair(c, t, variant) for c in s.comps), Z)
        rf = sum((c['eta'] * s.refl_at(c, t) for c in s.comps), Z)
        cf = sum((c['eta'] * s.cf_at(c, t) for c in s.comps), Z)
        return dict(C=C, Et=Et, refl=rf, cf=cf)

    def rhs41(s, variant='budB'):
        e, G = s.e, s.G; tot = Z; per = {}
        for t in range(e.o, e.hi):
            et = e.at(t)
            if et != 0:
                T = s.exc_terms(t, variant); per[t] = T
                tot += (T['C'] + T['Et'] + T['refl'] + T['cf']) * et
        rest = -pair(conv(G, s.KW), e) + pair(s.g, corr(G, e)) - HALF * pair(conv(e, s.KW), e) + pair(s.g, corr(e, e))
        return tot + rest, per

    # ================================================================== smallv 3.1
    def smallv_regroup(s, xs):
        """osc(K*(1-F)) - alpha KW + a1 q + a1 alpha'(k*KY) = osc(K*(1-Fh)) - a1 E U(x+T), U = W - alpha' Y, T = S + Z (law K2 = k*K)."""
        KomF = s.cache('KomF', lambda: conv(s.K, s.omF))
        Kom1h = conv(s.K, 1 - s.Fh)
        kKY = s.cache('kKY', lambda: conv(s.k, s.KY))
        U = s.W - s.Y * s.ap
        K2 = s.K2
        out = []
        for x in xs:
            lhs = oscat(KomF, x) - s.al * s.KW.at(x) + s.a1 * s.q.at(x) + s.a1 * s.ap * kKY.at(x)
            EU = sum((K2.c[j] * U.at(x + K2.o + j) for j in range(len(K2.c))), Z)     # E U(x+T) = sum_j K2(j) U(x+j)
            out.append(lhs - (oscat(Kom1h, x) - s.a1 * EU))
        return out

    def ES(s, phi, x, law):
        """E phi(x + S), S ~ law (finite measure)"""
        return sum((law.c[j] * phi.at(x + law.o + j) for j in range(len(law.c))), Z)

    def smallv_expectations(s, xs):
        """smallv 3.1, 'every other term as an expectation of a fixed function':
        T4 = -alpha'[E(W*p)(x+S) - E(W*p)(S)];  T5 = -<q,h^> = E Psi5^0(T) - E Psi5^0(S), Psi5^0 = corr(h^,W);
        T6 = alpha'[E Psi6^0(x+S) - E Psi6^0(T)], Psi6^0 = corr(Y,h^);  Jb = -U_b E H^(S), H^(s) = int_{b+s}^{b+s+x} h^ (half-open on the grid)."""
        Wp = conv(s.pm, s.W); KWp = s.cache('KWp', lambda: conv(s.pm, s.KW))
        P5 = corr(s.hhm, s.W); P6 = corr(s.Y, s.hhm)
        Psi6 = s.cache('Psi6', lambda: corr(s.KY, s.hhm)); kPsi6_0 = s.cache('kPsi6_0', lambda: conv(s.k, Psi6).at(0))
        Ub = s.wb - s.ap * s.Yb
        res = {}
        res['T5'] = -pair(s.q, s.hhm) - (s.ES(P5, 0, s.K2) - s.ES(P5, 0, s.K))
        r4 = []; r6 = []; rb = []
        for x in xs:
            r4.append(-s.ap * oscat(KWp, x) - (-s.ap * (s.ES(Wp, x, s.K) - s.ES(Wp, 0, s.K))))
            r6.append(s.ap * (Psi6.at(x) - kPsi6_0) - s.ap * (s.ES(P6, x, s.K) - s.ES(P6, 0, s.K2)))
            EH = Z
            for j, Kj in enumerate(s.K.c):
                sS = s.K.o + j
                EH += Kj * sum((s.hhm.at(r) for r in range(s.ib + sS, s.ib + sS + x)), Z)
            rb.append(-Ub * s.beta0_int(x, s.hhm) - (-Ub * EH))
        res['T4'] = r4; res['T6'] = r6; res['Jb'] = rb
        return res

    # ================================================================== budB 3.3: the k-dependent pieces as 2V int Q dnu
    def nu_representation(s, xs):
        """For k symmetric with V := (1/2) sum z^2 k(z) d^2 > 0 and nu(z) := z^2 k(z) d^2 / V (z = 1..nc-1, a probability):
        (k*Phi)(y) - Phi(y) = 2V sum_z Q^Phi_y(z) nu(z),  Q^Phi_y(z) = (Phi(y+z) + Phi(y-z) - 2Phi(y))/(2 (z d)^2).
        Checks the six representations listed in budB 3.3."""
        k, d = s.k, s.d
        zs = [z for z in range(1, s.nc) if k.at(z) != 0]
        V = sum((Q(z * z) * k.at(z) * d * d for z in range(1, s.nc)), Z)            # 2V = sum_z z^2 d^2 k(z) over z != 0  => V = sum_{z>0} ...
        nu = {z: Q(z * z) * k.at(z) * d * d / V for z in zs}
        def Qy(Phi, y, z):
            return (Phi.at(y + z) + Phi.at(y - z) - 2 * Phi.at(y)) / (2 * (z * d) ** 2)
        def rep(Phi, y):
            return 2 * V * sum((Qy(Phi, y, z) * nu[z] for z in zs), Z)
        out = {}
        out['sum nu - 1'] = sum(nu.values(), Z) - 1
        Psi5 = corr(s.hhm, s.KW)                                                   # Psi5(y) = int KW(r+y) h^(r) dr = corr(h^, KW)(y)
        Psi6 = s.cache('Psi6', lambda: corr(s.KY, s.hhm))
        kPsi6_0 = s.cache('kPsi6_0', lambda: conv(k, Psi6).at(0))
        kKY = s.cache('kKY', lambda: conv(k, s.KY))
        res = []
        for x in xs:
            r1 = s.a1 * s.q.at(x) - (-s.a1 * rep(s.KW, x))
            r4 = s.a1 * s.ap * kKY.at(x) - (s.a1 * s.ap * s.KY.at(x) + s.a1 * s.ap * rep(s.KY, x))
            res.append((r1, r4))
        out['a1 q, a1 al KY'] = res
        out['-<q,h^>'] = -pair(s.q, s.hhm) - rep(Psi5, 0)
        out['-al(k*Psi6)(0)'] = -s.ap * kPsi6_0 - (-s.ap * Psi6.at(0) - s.ap * rep(Psi6, 0))
        out['V'] = V
        return out


# ====================================================================== instance builders
def even_fun(r, lo_abs, hi_abs, lo, hi, den=24):
    """even function, zero on |k| < lo_abs, random values in [lo,hi] on lo_abs <= |k| <= hi_abs"""
    vals = {a: rnd(r, lo, hi, den) for a in range(lo_abs, hi_abs + 1)}
    return PF(-hi_abs, [vals[abs(kk)] if abs(kk) >= lo_abs else Z for kk in range(-hi_abs, hi_abs + 1)]).trim()


def rand_filter(r, ndel, d, intM=ONE, signed=True):
    half = [rnd(r, -1 if signed else 0, 3) for _ in range(ndel + 1)]
    half[0] += 2
    v = PF(-ndel, [half[abs(j)] for j in range(-ndel, ndel + 1)])
    tot = v.total() * d
    return v * (intM / tot)


def rand_k_signed(r, nc):
    w = [rnd(r, -.3, .5) for _ in range(1, nc)]
    k0 = 1 - 2 * sum(w, Z)
    vals = [w[abs(j) - 1] if j != 0 else k0 for j in range(-(nc - 1), nc)]
    return PF(-(nc - 1), vals)


def rand_k_eta(r, nc):
    eta = PF(0, [rnd(r, 0, 1) + Q(1, 24) for _ in range(nc)])
    eta = eta / eta.total()
    return corr(eta, eta)


def free_instance(n, seed, ncomp=1, Ymode='one', kmode='signed', intM=ONE, relation=True, Wmode='even', Gsign=True, esign=True,
                  wide=0, ap_shift=Z, gam_shift=Z, kodd=Z, ksum_shift=Z, M_odd=False):
    """'free' instance: no reference equation holds (a0 h + phi != 1, Y-equation false, F != 1, sum p != -1, m != a0 + int h,
    Lam = lr^2 arbitrary positive, G, e, D~ arbitrary signed, k signed).  Options switch on negative controls."""
    r = random.Random(seed)
    ib, nc, ndel = grid_params(n)
    ndel_used = ndel + wide
    d = Q(1, n)
    a0 = rnd(r, .55, .7); a1 = rnd(r, .55, .7)
    G = PF(1, [rnd(r, -1 if Gsign else 0, 1) * d for _ in range(1, ib)])
    gam = G.total()
    ap = (a1 + gam - a0) if relation else rnd(r, -.2, .2)
    ap += ap_shift
    hv = PF(ib, [rnd(r, -1, 3) for _ in range(ib, n + 1)])
    pv = PF(ib, [rnd(r, -3, 3) for _ in range(ib, n + 1)])
    if Wmode == 'even':
        W = even_fun(r, ib, 2 * n, -1, 2)
    else:                                                       # not even
        W = even_fun(r, ib, 2 * n, -1, 2) + PF(ib + 2, [rnd(r, .5, 1)])
    kY = round(1.2 * n)
    if Ymode == 'one':
        Y = PF(ib, [rnd(r, -6, 6) for _ in range(ib, kY + 1)])
    elif Ymode == 'pos':                                        # nonzero on [0, b) too, zero on negative arguments
        Y = PF(0, [rnd(r, -6, 6) for _ in range(0, kY + 1)])
    else:                                                       # two-sided
        Y = PF(-kY, [rnd(r, -6, 6) for _ in range(-kY, kY + 1)])
    comps = []
    etas = [rnd(r, .2, 1) for _ in range(ncomp)]; et = sum(etas, Z); etas = [x / et for x in etas]
    for i in range(ncomp):
        nd = max(1, ndel_used - i)
        Mv = rand_filter(r, nd, d, intM)
        if M_odd:
            Mv = Mv + PF(1, [Q(1, 3) / d]) - PF(0, [Q(1, 3) / d])            # breaks evenness, keeps int M
        comps.append((etas[i], Mv))
    k = rand_k_signed(r, nc) if kmode == 'signed' else rand_k_eta(r, nc)
    if kodd != 0:
        k = k + PF(1, [kodd]) - PF(0, [kodd])                   # sum preserved, evenness broken
    if ksum_shift != 0:
        k = k + PF(0, [ksum_shift])
    e = PF(ib, [rnd(r, -1 if esign else 0, 1) * d for _ in range(ib, n + 1)])
    Dtv = PF(ib, [rnd(r, -2, 2) for _ in range(ib, n + 1)])
    lr = PF(ib - ndel_used - 3, [rnd(r, .2, 2) for _ in range(ib - ndel_used - 3, n + ndel_used + 4)], ONE, ONE)
    m = rnd(r, 1, 2)
    inst = Inst(n, ib, nc, ndel_used, a0, a1, ap, G, e, Dtv, hv, pv, W, Y, comps, k, lr, m)
    if gam_shift != 0:
        inst.gam = inst.gam + gam_shift                          # negative control: gamma != G(R)
    return inst


# ====================================================================== the 17 groups (table of main-05 section 3) and the full chain
GROUPS17 = ['TW', 'KK', 'P1', 'b0', 'psi', 'ell', 'LS', 'A1', 'B', 'Lrho', 'KYD', 'Q', 'Gmain', 'GD', 'Gg', 'J2', 'e']
CORE = ['TW', 'KK', 'P1', 'b0', 'psi', 'ell', 'LS', 'A1', 'B', 'Lrho', 'KYD', 'Q']      # + (int D~)^2/2m  (main-06 section 7)
GAP = ['Gmain', 'GD', 'Gg']                                                              # main-06 section 10
EXC = ['e']                                                                              # + |e| int D~/m
assert sorted(CORE + GAP + EXC + ['J2']) == sorted(GROUPS17) and len(set(CORE + GAP + EXC + ['J2'])) == 17


def groups17(I):
    """The 17 groups, transcribed from the table of main-05 section 3 (u = h + D = h^ + D~, D = D~ + alpha' p)."""
    k, K, a0, a1, ap, al, gam = I.k, I.K, I.a0, I.a1, I.ap, I.al, I.gam
    hm, pm, hhm, Dtm, W, Y, KW, KY, q = I.hm, I.pm, I.hhm, I.Dtm, I.W, I.Y, I.KW, I.KY, I.q
    L, sigam, phim, beta0 = I.L, I.sigam, I.phim, I.beta0
    kk = conv(k, k); dp = delta(0) + pm; Dm = Dtm + pm * ap
    T = {}
    T['TW'] = -HALF * pair(q, L - (hm + hm.rev()) * a0) - HALF * pair(KW, sigam)
    T['KK'] = -HALF * a1 * a1 * pair(KW, kk)
    T['P1'] = pair(conv(I.K2, I.omF), Dm)
    taub = conv(I.K2, step_lt(I.ib))                                  # tau(r) = P(T' > r - b) = K2 * 1_(-inf,b)
    T['b0'] = ap * beta0 * pair(taub, Dtm)
    chib = step_ge(I.ib)
    zeta = conv(pm, W) - conv(hm, Y + Y.rev())                         # zeta^ = W*p - S_h^T Y (only x > 0 is ever seen)
    psi = conv(k, zeta * chib) - zeta - conv(k, 1 - chib) * beta0
    T['psi'] = ap * pair(conv(K, psi), Dtm)
    T['ell'] = sum((c['eta'] * pair(-conv(c['Mm'], I.Fh - conv(k, I.Fh)) + I.Lam * conv(c['Mv'], phim - conv(k, phim)), c['f'])
                    for c in I.comps), Z)
    T['LS'] = pair(I.gD, conv(k, sigam) + kk * (a1 * a1))
    R0 = phim - conv(k, phim) + conv(k, sigam) + kk * (a1 * a1)
    T['A1'] = ap * (conv(K, I.omF).at(0) + pair(q, hm) - pair(conv(K, I.Fh - conv(k, I.Fh)), pm) + pair(KY, R0))
    rhop = conv(k, hm + pm * a0) + corr(hm, pm) + corr(pm, hm)
    App = corr(pm, pm)
    T['B'] = ap * ap * (-HALF * pair(conv(dp, KW), dp) + pair(q, pm) + pair(KY, rhop) + ap * pair(KY, conv(k, pm) + App))
    T['Lrho'] = ap * pair(I.gD, rhop) + ap * ap * pair(I.gD, conv(k, pm) + App)
    T['KYD'] = ap * ap * pair(KY, conv(k, Dtm) + corr(pm, Dtm) + corr(Dtm, pm))
    Qt = Z
    for c in I.comps:
        f, fv = c['f'], c['fv']; Lf = I.Lam * fv
        Qt += c['eta'] * (-HALF * pair(conv(f, W), f) + a1 * pair(Lf, conv(k, f)) + pair(Lf, corr(I.um, f) + corr(f, hhm)) + ap * pair(Y, corr(f, f)))
    T['Q'] = Qt
    T['Gmain'], T['GD'], T['Gg'] = I.gap_groups()
    T['J2'] = I.J * I.J / (2 * I.m)
    T['e'] = I.egroup()
    return T


def E_total(I):
    """J + J^2/2m - (1/2) <k*y, sigma>"""
    return I.J + I.J * I.J / (2 * I.m) - HALF * pair(conv(I.k, I.y()), I.sigma)


def full_instance(n, seed, sum_p=-1, intM=ONE, perturbY=None, ncomp=1):
    """Stress reference in exact rationals (as ident-01 6.4, own code): every hypothesis H1-H8 of ident-01 1.3 holds EXACTLY
    (H1 by fitting the even 'Lebesgue' measure L := a0(h + h^-) + h o h on b <= |t| <= 1, d per lag on |t| < b; H5 by an exact rational
    solve on [b,1] and the exact recursion up to 1 + 2 delta + c, Y arbitrary beyond), plus sum p = sum_p (default -1: J = int D~ + |e|)
    and int M = intM.  Unused facts are false: F != 1 on [b,inf), F(0) != 1, the p-equation, the exponential form of Lam, positivity of M."""
    from flint import fmpq_mat
    r = random.Random(seed)
    ib, nc, ndel = grid_params(n)
    d = Q(1, n)
    a0 = Q(3, 5) + rnd(r, 0, .1)
    hv = PF(ib, [Q(1, 2) + rnd(r, 0, 2) for _ in range(ib, n + 1)]); hm = hv * d
    pvals = [rnd(r, -3, 3) for _ in range(ib, n + 1)]
    if sum_p is not None:
        pvals[-1] += (Q(sum_p) - sum(pvals, Z) * d) / d
    pv = PF(ib, pvals); pm = pv * d
    W = even_fun(r, ib, 2 * n, -1, 2)
    phim = corr(hm, hm)
    band = hm * a0 + hm.rev() * a0 + phim
    L = PF(-n, [d if abs(t) < ib else band.at(t) for t in range(-n, n + 1)])
    sigam = PF(-(ib - 1), [phim.at(t) - L.at(t) for t in range(-(ib - 1), ib)])
    m = a0 + hm.total()
    Wp = conv(pm, W)
    P = n - ib + 1; A = fmpq_mat(P, P); rhs = fmpq_mat(P, 1)
    for i, x in enumerate(range(ib, n + 1)):
        rhs[i, 0] = W.at(x) + Wp.at(x)
        for j, t in enumerate(range(ib, n + 1)):
            A[i, j] = (a0 if i == j else Z) + hm.at(x - t) + hm.at(x + t)
    sol = A.solve(rhs)
    kY = round(1.2 * n); k0 = n + 2 * ndel + nc - 1                  # grid points of [b, 1 + 2 delta + c)
    Yk = {x: sol[i, 0] for i, x in enumerate(range(ib, n + 1))}
    for x in range(n + 1, k0 + 1):
        Yk[x] = (W.at(x) + Wp.at(x) - sum((hm.at(s_) * Yk.get(x - s_, Z) for s_ in range(ib, n + 1)), Z)) / a0
    for x in range(k0 + 1, kY + 1):
        Yk[x] = rnd(r, -5, 5)
    if perturbY is not None:
        Yk[perturbY] += Q(1, 1000)
    Y = PF(ib, [Yk[x] for x in range(ib, kY + 1)])
    comps = []
    etas = [rnd(r, .2, 1) for _ in range(ncomp)]; et = sum(etas, Z); etas = [x / et for x in etas]
    for i in range(ncomp):
        comps.append((etas[i], rand_filter(r, max(1, ndel - i), d, intM)))
    lr = PF(ib - ndel - 3, [rnd(r, .2, 2) for _ in range(ib - ndel - 3, n + ndel + 4)], ONE, ONE)
    a1 = a0 + rnd(r, -1, 1, 100) / 10
    cl = PF(0, [rnd(r, 1, 3) for _ in range(nc)]); cl = cl * (a1 / cl.total()); eta = cl / a1
    tau = PF(nc, [d * rnd(r, 0, 3) for _ in range(nc, n + 1)])
    for _ in range(4):
        tau = tau + delta(r.randint(nc, n), rnd(r, 0, 1, 50) / 20)
    mu1 = cl + tau
    k = corr(eta, eta); h2 = corr(eta, tau); rho1 = corr(mu1, mu1)
    lo, hi = h2.support()
    assert lo >= 1 and hi <= n
    G = h2.restrict(1, ib - 1); rest = h2.restrict(ib, n)
    e = PF(ib, [rest.at(t) * Q(r.randint(0, 4), 4) for t in range(ib, n + 1)])
    u = rest - e; D = u - hm
    gam = G.total(); al = a1 - a0; ap = al + gam
    Dtm = D - pm * ap
    I = Inst(n, ib, nc, ndel, a0, a1, ap, G, e, Dtm / d, hv, pv, W, Y, comps, k, lr, m, beta0=rnd(r, -9, 9))
    I.L, I.sigam, I.phim, I.rho1, I.mu1, I.Dm = L, sigam, phim, rho1, mu1, D
    I.sigma = rho1 - L
    I.J = mu1.total() - m
    # facts that are FALSE here (reported)
    I.false_facts = dict(
        max_absF_minus_1_on_b1=max(abs(I.Fref.at(t) - 1) for t in range(ib, n + 1)),
        F0=I.Fref.at(0), sum_p=pm.total(),
        p_eq=max(abs((pm * a0 + corr(hm, pm) + corr(pm, hm) + hm).at(t)) for t in range(ib, n + 1)) / d,
        Y_eq_beyond=max(abs((Y * a0 + conv(hm, Y + Y.rev()) - W - Wp).at(t)) for t in range(k0 + 1, kY + 1)),
        Y_eq_inside=max(abs((Y * a0 + conv(hm, Y + Y.rev()) - W - Wp).at(t)) for t in range(ib, k0 + 1)),
        H1_band=max(abs((hm * a0 + phim - L).at(t)) for t in range(ib, n + 1)))
    return I
