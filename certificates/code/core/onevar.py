# Erdos Problem 170, certificate package.  Piece core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core/onevar.py -- certified versions of the one-variable hypotheses H3-H8 of budA-01 section 10 (and the constants W(.2102), max|Y|).

For each function f of budA-01 section 5 the approximant f~ is an EXACT piecewise polynomial (correlations of the approximants, refaudit's corr);
its a.c. second derivative is the piecewise second derivative; rngPW gives rigorous (min,max) on closed cells; the exact function differs by
<= T2 (transfer lemma, [core-01] section 2.2; the term count is checked here: 900 E* M*^2 l^2 <= T2/10).
One-sided ranges are taken on [-L,0] and [0,L] separately (the only slope jump inside [-L,L] is at 0, PROVED in the note, section 2.3).
Ratios g(s)/s^2 with g(0) = g'(0) = 0 are bounded by half the range of g'' on [0,s] (Taylor with integral remainder).
Output: data/core/onevar.json (lo/hi strings of every certified bound), log on stdout."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from q1cert import poly_x

T2 = arb('1e-12')      # universal transfer allowance for values, first and second derivatives of the derived functions (checked below)
LAM_ = 4; C_CUT = fmpq(1, 20); L0 = fmpq(11, 200)

def run(core=None, verbose=True):
    t0 = time.time(); c = core or Core(verbose=verbose); pr = c.pr; r, B, a, b, one = c.r, c.B, c.a, c.b, c.one; z0 = fmpq(0)
    res = {}
    def put(k, v, note=''):
        res[k] = dict(lo=L(v).str(15, radius=False), hi=U(v).str(15, radius=False), mid=arb(v).str(12), note=note); pr('  %-52s %-30s %s' % (k, arb(v).str(10), note))
    h, w, p, Ye, We, phie, sig, X, Shp, pope, zF = c.h, c.w, c.p, c.Ye, c.We, c.phie, c.sig, c.X, c.Shp, c.pope, c.zF
    s16, s17, s11, s12 = fmpq(4, 25), fmpq(17, 100), fmpq(11, 100), fmpq(3, 25)
    # ------------------------------------------------------------------ derived functions (approximants, exact PW)
    Fh = corr(We, h, fmpq(-1, 50), fmpq(6, 5))                    # W*h on [-.02,1.2]
    F = {}
    F['Fp'] = corr(p, Fh, -s17, s17)                              # Fp(s) = int Fh(x+s) p(x) dx
    F['Yphi'] = corr(phie, Ye, -s17, s17)                         # Yphi(s) = int Y(y) phi(y-s) dy
    F['Ysig'] = corr(sig, Ye, z0, s17)                            # Ysig(s) = int_b^{b+s} Y(y) sigma(y-s) dy
    F['Wp'] = corr(We, p, -s17, s17)                              # (W*p)(s)
    F['AXY'] = corr(X, Ye, -s17, s17)                             # A_XY(s) = int X(t) Y(t+s) dt
    F['Gs'] = corr(Shp, Ye, -s12, s12)                            # Gs(s) = int Y(y) S_h p(y-s) dy
    F['PP'] = corr(pope, We, -s12, s12)                           # PP(s) = int W(t+s) pop(t) dt
    F['Yp'] = corr(p, Ye, -s17, s17)                              # Yp(s) = int Y(y) p(y-s) dy
    F['Ypop'] = corr(pope, Ye, -s12, s12)                         # Ypop(s) = int Y(y) pop(y-s) dy
    pr('derived functions built (%.1fs); pieces: %s' % (time.time() - t0, {k: len(v.f) for k, v in F.items()}))
    D2 = {k: d2(v) for k, v in F.items()}
    # ------------------------------------------------------------------ transfer: M* and the term-count bound
    sups = {}
    def sn(nm, G, lo=None, hi=None): sups[nm] = float(U(arb(sup_abs(G, lo, hi))))
    for nm, G, lo, hi in (('h', h, None, None), ('w', w, None, None), ('W[b,1.32]', c.Wc, None, None), ('p', p, None, None), ('Y', Ye, None, None),
                          ('phi', phie, None, None), ('zeta', zF, fmpq(1, 1000), None), ('Fh', Fh, None, None), ('X', X, None, None), ('Shp', Shp, None, None),
                          ('pop', pope, None, None)):
        sn(nm, G, lo, hi); sn(nm + "'", G.der(), lo, hi)
        if nm not in ('p', 'Y', 'X'): sn(nm + "''", d2(G), lo, hi)
    Mstar = max(sups.values()) + 1
    Estar = max(float(U(e)) for e in (r.Ea, r.Eb, r.Eh, r.Eh1, r.Eh2, r.Ew, r.Ew1, r.Ew2, r.EW, r.EW1, r.EW2, r.Ep, r.Ep1, r.Ephi1, r.Ephi2, B['EYa'], B['EY1']))
    Estar = max(Estar, 5.0e-24)                                   # Ez2 of ref2 (zeta'') = 5.0e-24 is the largest constant used anywhere
    bound = 900 * Estar * Mstar ** 2 * 2.6 ** 2
    pr('transfer: E* = %.2e, M* = %.2f (largest sup norm: %s), term-count bound 900 E* M*^2 l^2 = %.2e <= T2/10 = %.0e : %s' % (
        Estar, Mstar, max(sups, key=sups.get), bound, float(T2) / 10, bound <= float(T2) / 10))
    assert bound <= float(T2) / 10
    res['transfer'] = dict(Estar=Estar, Mstar=Mstar, sups=sups, bound=bound, T2=float(T2))
    E2 = lambda g: (g[0] - T2, g[1] + T2)
    # ------------------------------------------------------------------ H3
    pr('--- H3 (two-sided ranges on |s| <= .16; ratios on (0,.16])')
    g = E2(pw_range(D2['Fp'], -s16, s16)); put("Fp'' min |s|<=.16", g[0]); put("Fp'' max |s|<=.16", g[1])
    g = E2(pw_range(D2['Yphi'], -s16, s16)); put("Yphi'' min |s|<=.16", g[0]); put("Yphi'' max |s|<=.16", g[1])
    # ratios g(s)/s^2 on (0,.16] (g(0) = g'(0) = 0 for the exact g): on (0,s_a] half the range of g'' on [0,s_a] (Taylor); on [s_a,.16] cells with
    # centred-form enclosures of g divided by [u^2,v^2]; transfer |g*-g~|/s^2 <= T2/s_a^2 (values of g* - g~ are <= T2 by the transfer lemma)
    s_a = fmpq(1, 100); rho = fmpq(1001, 1000)
    def ratio_range(G, x0, g2near):
        pts = [s_a]
        while pts[-1] < s16: pts.append(min(pts[-1] * rho, s16))
        pts = sorted(set(pts + [q - x0 for q in G.P if s_a < q - x0 < s16]))
        mn, mx = g2near[0] / 2, g2near[1] / 2
        for u, v in zip(pts[:-1], pts[1:]):
            xu, xv = x0 + u, x0 + v; i = G.piece((xu + xv) / 2)
            e = enclose(G.f[i], arb((xu - G.c[i]) / G.r[i]), arb((xv - G.c[i]) / G.r[i]))
            q1, q2 = e / arb(u) ** 2, e / arb(v) ** 2; lo_ = L(q1).min(L(q2)); hi_ = U(q1).max(U(q2))
            mn = arb(L(mn)).min(lo_); mx = arb(U(mx)).max(hi_)
        er = T2 / arb(s_a) ** 2
        return L(mn - er), U(mx + er)
    def antider(Fp_, x0):
        out = []; acc = arb(0)
        for i, q in enumerate(Fp_.f):
            I = q.integral(); g = (I - I(arb(-1))) * arb(Fp_.r[i]) + acc; out.append(g); acc = g(arb(1))
        return PW(Fp_.P, out)
    hd = h.der(); pd = p.der()
    g = ratio_range(F['Ysig'], z0, E2(pw_range(D2['Ysig'], z0, s_a))); put('Ysig/s^2 lower (0,.16]', arb(g[0])); put('Ysig/s^2 upper (0,.16]', arb(g[1]))
    Hc = antider(restrict_to(h, b, b + s17), b)
    g = ratio_range(Hc, b, E2(pw_range(hd, b, b + s_a))); put('Hc/s^2 lower (0,.16]', arb(g[0])); put('Hc/s^2 upper (0,.16]', arb(g[1]))
    pb_ap = p.at(b); Pc = antider(restrict_to(p, b, b + s17), b); Pc = PW(Pc.P, [q - poly_x(Pc, i, [-pb_ap * arb(b), pb_ap]) for i, q in enumerate(Pc.f)])
    g = ratio_range(Pc, b, E2(pw_range(pd, b, b + s_a))); g = (g[0] - 2 * r.Ep / arb(s_a), g[1] + 2 * r.Ep / arb(s_a))
    put('(Pc-p(b+)s)/s^2 lower (0,.16]', arb(g[0])); put('(Pc-p(b+)s)/s^2 upper (0,.16]', arb(g[1]))
    g = pw_range(Ye, b, Q('.2102')); put('max|Y| on [b,.2102]', g[1].max(-g[0]) + B['EY'] + STRIP)
    # C^1 sanity on the approximants (the proof is the formula list of the note): first-derivative jumps inside the ranges
    for k, lo_, hi_ in (('Fp', -s16, s16), ('Yphi', -s16, s16)):
        jj = jumps(F[k].der(), lo_, hi_, 1e-20); pr('  sanity: jumps of %s\' inside |s|<=.16 larger than 1e-20: %s' % (k, [(float(arb(x)), float(j.mid())) for x, j in jj]))
    # ------------------------------------------------------------------ H4, H5
    pr('--- H4 (one-sided second derivatives), H5 (slope jumps at 0)')
    Ls = dict(Wp=s16, AXY=s16, Yp=s16, Gs=s11, PP=s11, Ypop=s11)
    H4 = {}
    for k, Lk in Ls.items():
        gp = E2(pw_range(D2[k], z0, Lk)); gm = E2(pw_range(D2[k], -Lk, z0)); H4[k] = (gp, gm)
        put('%s\'\' on (0,%s] min' % (k, float(Lk)), gp[0]); put('%s\'\' on (0,%s] max' % (k, float(Lk)), gp[1])
        put('%s\'\' on [-%s,0) min' % (k, float(Lk)), gm[0]); put('%s\'\' on [-%s,0) max' % (k, float(Lk)), gm[1])
        d1 = F[k].der(); jz = d1.at(z0, 1) - d1.at(z0, -1)
        jj = [(float(arb(x)), float(j.mid())) for x, j in jumps(d1, -Lk, Lk, 1e-20) if x != z0]
        put('%s\' jump at 0 (approximant)' % k, jz, 'other jumps >1e-20 in [-L,L]: %s' % jj)
    C = c.C
    put('theory: Wp\' jump = -w(b)p(b+)', -C['wb'] * C['pb']); put('theory: AXY\' jump = -X_b Y(b+)', -C['Xb'] * C['Yb']); put('theory: Yp\' jump = -Y(b+)p(b+)', -C['Yb'] * C['pb'])
    # values at 0
    v0 = {k: F[k].at(z0) for k in F}
    put('B0(0) = -PP(0)/2 - Wp(0) + AXY(0) + Gs(0) (approximant)', -v0['PP'] / 2 - v0['Wp'] + v0['AXY'] + v0['Gs'], 'theory: -V~')
    put('-V~ (refaudit, certified)', -C['Vt'])
    put('AXY(0) + Gs(0) (approximant; exact = 0)', v0['AXY'] + v0['Gs'])
    put('Yp(0) + Ypop(0) = <Y,p+pop> (approximant)', v0['Yp'] + v0['Ypop'], 'ref2: -12.7500706334320 +- 1.5e-14')
    yp = v0['Yp'] + v0['Ypop'] + arb(0, 1) * T2; put('<Y,p+pop> (certified, transfer T2)', yp)
    # ------------------------------------------------------------------ H6
    pr('--- H6')
    hpb = C['hpb']; gh1 = U(hpb); pb_ = C['pb']; gp0 = U(pb_)
    lam = arb(LAM_); cc = arb(C_CUT)
    def cells_geo(lo_, hi_, rho):
        pts = [lo_]
        while pts[-1] < hi_:
            nx = pts[-1] * rho
            if pts[-1] < C_CUT < nx: nx = C_CUT
            pts.append(min(nx, hi_))
        return pts
    def enc_on(G, u, v):                                                  # centred-form enclosure of the PW G on [b+u, b+v] (one piece)
        xu, xv = b + u, b + v; i = G.piece((xu + xv) / 2); assert G.P[i] <= xu and xv <= G.P[i + 1]
        return enclose(G.f[i], arb((xu - G.c[i]) / G.r[i]), arb((xv - G.c[i]) / G.r[i]))
    def times_exp_upper(e, u, v):                                         # upper bound of e * exp(lam min(s,c)) for s in [u,v]
        top = U(e); return U(top * ((lam * arb(min(v, C_CUT))).exp() if top >= 0 else (lam * arb(min(u, C_CUT))).exp()))
    def split_at_breaks(G, pts):                                          # add the break points of G (shifted by -b) to the cell list
        return sorted(set(pts + [q - b for q in G.P if pts[0] < q - b < pts[-1]]))
    def ratio_sup(G, kind, s_lo, rho):
        """sup over s in [s_lo,.16] of (g(s) - gh1 s)/s^2 (kind 'h', G = h) or (g(s) - gp0)/s (kind 'p', G = p), g = G(b+s) e^{lam min(s,c)}"""
        best = None; pts = split_at_breaks(G, cells_geo(s_lo, s16, rho))
        for u, v in zip(pts[:-1], pts[1:]):
            top = times_exp_upper(enc_on(G, u, v), u, v)
            if kind == 'h':
                num = U(top - gh1 * arb(u)); val = num / (arb(u) ** 2 if num >= 0 else arb(v) ** 2)
            else:
                num = U(top - gp0); val = num / (arb(u) if num >= 0 else arb(v))
            val = U(val); best = val if best is None else max(best, val)
        return best
    def sup_g(G, s_lo, s_hi, n=400):
        """sup over s in [s_lo,s_hi] (s_hi <= c) of G(b+s) e^{lam s}, uniform cells"""
        best = None; pts = split_at_breaks(G, [s_lo + (s_hi - s_lo) * fmpq(k, n) for k in range(n + 1)])
        for u, v in zip(pts[:-1], pts[1:]):
            val = times_exp_upper(enc_on(G, u, v), u, v); best = val if best is None else max(best, val)
        return best
    # near 0 (s <= smin <= c): (g_h(s) - gh1 s)/s^2 <= sup_[0,s] g_h''/2 and (g_p(s) - gp0)/s <= sup_[0,s] g_p'  (g_h(0) = 0, g_h'(0) = h'(b+) <= gh1, g_p(0) = p(b+) <= gp0)
    smin = fmpq(1, 50)
    Gh2 = add(add(d2(h), hd, 2 * lam), h, lam ** 2)                       # (h'' + 2 lam h' + lam^2 h): g_h'' = this(b+s) e^{lam s} on [0,c]
    Gp1 = add(pd, p, lam)                                                 # (p' + lam p): g_p' = this(b+s) e^{lam s} on [0,c]
    gh2_near = U(sup_g(Gh2, z0, smin) / 2 + T2); gp1_near = U(sup_g(Gp1, z0, smin) + T2)
    gh2_far = U(ratio_sup(h, 'h', smin, fmpq(10002, 10000)) + 2 * r.Eh / arb(smin) ** 2 + T2)
    gp1_far = U(ratio_sup(p, 'p', smin, fmpq(10002, 10000)) + 2 * r.Ep / arb(smin) + T2)
    put("g_h''(0+)/2 = (h''(b+) + 2 lam h'(b+))/2 (approximant)", Gh2.at(b) / 2); put("g_p'(0+) = p'(b+) + lam p(b+) (approximant)", Gp1.at(b))
    put('gh1 = h\'(b+) (upper end)', arb(gh1)); put('gh2 near 0 (sup g_h\'\'/2 on [0,.02])', arb(gh2_near)); put('gh2 on [.02,.16] (cells, ratio 1.0002)', arb(gh2_far))
    gh2 = max(gh2_near, gh2_far); put('gh2', arb(gh2))
    put('gp0 = p(b+) (upper end)', arb(gp0)); put('gp1 near 0 (sup g_p\' on [0,.02])', arb(gp1_near)); put('gp1 on [.02,.16] (cells)', arb(gp1_far))
    gp1 = max(gp1_near, gp1_far); put('gp1', arb(gp1))
    g = pw_range(p, b, Q('.37')); put('min p on [b,.37]', g[0] - r.Ep - STRIP, 'must be > 0'); assert g[0] - r.Ep - STRIP > 0
    for apl in (Q('.006212'), Q('.0071')):
        g = pw_range(add(h, p, arb(apl)), b, Q('.2102')); put('hmax = max (h + %s p) on [b,.2102]' % apl, g[1] + r.Eh + arb(apl) * r.Ep + STRIP)
    g = pw_range(p, b, b + s11); put('pmax = max p on [b,b+.11]', g[1] + r.Ep + STRIP); put('p(b+)', pb_)
    g = pw_range(w, b, Q('.2102')); put('W21 = max w on [b,.2102]', g[1] + r.Ew + STRIP)
    # ------------------------------------------------------------------ H7
    pr('--- H7 (s~ = S_h p + X_b and zeta1 = zeta^ + beta0 on (b-.11,b); both vanish at b-)')
    g = E2(pw_range(Shp.der(), b - s11, b)); put("(S_h p)' on [b-.11,b] min", g[0], 'must be > 0 (then s~ < 0 on (b-.11,b))'); put('s1 = max (S_h p)\' on [b-.11,b]', g[1])
    assert g[0] > 0
    put('S_h p(b-) + X_b (approximant; exact 0)', Shp.at(b, -1) + C['Xb'])
    Ez1 = arb('7.3e-25')                                           # ref2-01 2.4 (|zeta*' - zeta~F'| off strips)
    g = pw_range(zF.der(), b - s11, b); g = (g[0] - Ez1 - T2, g[1] + Ez1 + T2)
    put("zeta^' on [b-.11,b] min", g[0], 'must be > 0 (then zeta1 < 0 on (b-.11,b))'); put("z1 = max zeta^' on [b-.11,b]", g[1]); assert g[0] > 0
    put('zeta^(b) + beta0 (exact 0; approximant)', zF.at(b) + C['beta0'])
    # ------------------------------------------------------------------ reference constants used by the assembly
    pr('--- constants')
    for k in ('a0', 'b', 'wb', 'beta', 'hpb', 'pb', 'Xb', 'Yb', 'beta0', 'wbbeta2', 'Vt', 'omF_pos_lo', 'omF_pos_hi', 'omF_neg_lo', 'omF_neg_hi'): put('const ' + k, C[k])
    res['time'] = time.time() - t0
    json.dump(res, open(OUT + 'onevar.json', 'w'), indent=1)
    pr('onevar done (%.1fs)' % (time.time() - t0))
    return c, res, F

if __name__ == '__main__':
    run()
