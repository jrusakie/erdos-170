# Erdos Problem 170, certificate package.  Piece core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""core/coupling.py -- certified coupling constants H9 and I2 (H10) of budA-01 (Lemma 6.1, Props 6.1, 6.2(a), 6.4, 7.1).

H9.  For a weight rw = Lam^{-+1/2} and a function G with a.c. second derivative G2 (approximant: exact PW piecewise second derivative),
        n(u)^2 := int_I rw(x)^2 G2(x+u)^2 dx = e^{+-lam u} [C(1+delta+u) - C(b-delta+u)],   C(y) := int^y Lam(t)^{-+1} G2(t)^2 dt,
     C nondecreasing, so for u in a cell [u1,u2]:  n(u)^2 <= e^{+-lam u_*} [C(1+delta+u2) - C(b-delta+u1)]  (u_* the worse end).  For ell (two weights)
     the square has a cross term -2 int G2 P2 (Lipschitz in u with constant 2 sup|G2 P2|), handled at the cell midpoint.  All cumulative integrals
     of polynomial x exponential are enclosed by Taylor expansion with remainder (common.cum_int_exp).  delta = .055 (largest I and u-range).
     P* and Y* (two shifts) are bounded by the triangle inequality: sup over one shift for each of the two summands.
     Transfer to the exact functions: in L2 the off-strip difference is <= sqrt(|I|) T2 * 5 and the strips (total width <= 1e4 Eb) add
     <= sqrt(1e4 Eb) * 2 * 1e3 <= 1e-11; we add 1e-9 to every norm.
I2.  I2 = sup_box int_b^1 Lam max(h^2, (1/a1 - h^)^2), h^ = h + al' p: convex in (1/a1, al') (pointwise max of squares of affine functions), so the
     max over the box is at one of the 4 corners; at a corner the integrand is (h^)^2 where h^ >= 1/(2a1) and (1/a1-h^)^2 elsewhere; the sign of
     h^ - 1/(2a1) is certified on cells (bisection with enclosures), cells of width < 1e-18 around the crossing get the sup bound.
Output: data/core/coupling.json."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

LAM_ = 4; L0 = fmpq(11, 200); DEL = fmpq(55, 1000); CC = fmpq(1, 20)
NORM_ADD = arb('1e-9')
A1BOX = (Q('.621922'), Q('.630288')); APBOX = (Q('-.004679'), Q('.006212'))

def sup_norm_shift(Fsq, c_exp, sign_u, umax, ncell, I_lo, I_hi, x0, cross=None):
    """upper bound of sup_{|u|<=umax} [ e^{sign_u lam u} (C(I_hi+u) - C(I_lo+u)) + cross terms ], C(y) = int^y Fsq e^{c_exp (t-x0)} dt.
    Fsq: PW (already squared, weights' constants included); cross = (Gx, Mx, list of (Fsq2, c2, sign2)) optional:
    the ell case passes the cross term separately (see sup_ell)."""
    lam = arb(LAM_); us = [-umax + 2 * umax * fmpq(k, ncell) for k in range(ncell + 1)]
    pts = sorted(set([I_lo + u for u in us] + [I_hi + u for u in us]))
    Cv = dict(zip(pts, cum_int_exp(Fsq, c_exp, pts, x0)))
    best = None
    for u1, u2 in zip(us[:-1], us[1:]):
        ue = u2 if sign_u > 0 else u1
        val = (sign_u * lam * arb(ue)).exp() * (Cv[I_hi + u2] - Cv[I_lo + u1])
        val = U(val); best = val if best is None else max(best, val)
    return best

def sup_ell(Fh2, P2, umax, ncell, I_lo, I_hi, x0):
    """sup_u || Fh2(.+u)/sqrt(Lam) - sqrt(Lam) P2(.+u) ||_{L2(I)}^2 ; l0 factors included"""
    lam = arb(LAM_); l0 = arb(L0); us = [-umax + 2 * umax * fmpq(k, ncell) for k in range(ncell + 1)]
    mids = [(u1 + u2) / 2 for u1, u2 in zip(us[:-1], us[1:])]
    pts = sorted(set([I_lo + u for u in us + mids] + [I_hi + u for u in us + mids]))
    A1 = mul(Fh2, Fh2); A3 = mul(P2, P2); A2 = mul(Fh2, P2)
    C1 = dict(zip(pts, cum_int_exp(A1, -LAM_, pts, x0))); C3 = dict(zip(pts, cum_int_exp(A3, LAM_, pts, x0))); C2 = dict(zip(pts, cum_int_exp(A2, 0, pts, x0)))
    _, g = rngPW(A2, tol=1e-6); Mx = U(g[1].max(-g[0]))                    # sup |Fh2 P2|
    best = None; du = 2 * umax / ncell
    for (u1, u2), um in zip(zip(us[:-1], us[1:]), mids):
        t1 = (lam * arb(u2)).exp() * (C1[I_hi + u2] - C1[I_lo + u1]) / l0
        t3 = (-lam * arb(u1)).exp() * (C3[I_hi + u2] - C3[I_lo + u1]) * l0
        t2 = -2 * (C2[I_hi + um] - C2[I_lo + um]) + 2 * arb(du) * Mx
        val = U(t1 + t2 + t3); best = val if best is None else max(best, val)
    return best, Mx

def i2_corner(c, a1, ap):
    """certified upper bound of int_b^1 Lam max(h^2, (1/a1-h^)^2), h^ = h + ap p (exact h*, p*)"""
    h, p, b, one = c.h, c.p, c.b, c.one; G = add(h, p, arb(ap)); t = arb(1) / arb(a1) / 2; ia = arb(1) / arb(a1)
    segs = []                                                         # (u, v, kind) kind in 'A' (h^ >= t), 'B' (h^ <= t), 'U'
    for i, q in enumerate(G.f):
        st = [(G.P[i], G.P[i + 1])]
        while st:
            u, v = st.pop(); e = enclose(q, arb((u - G.c[i]) / G.r[i]), arb((v - G.c[i]) / G.r[i])) - t
            if e > 0: segs.append((u, v, 'A'))
            elif e < 0: segs.append((u, v, 'B'))
            elif v - u < fmpq(1, 10 ** 18): segs.append((u, v, 'U'))
            else: m = (u + v) / 2; st += [(u, m), (m, v)]
    segs.sort(key=lambda z: z[0])
    pts = sorted(set([z[0] for z in segs] + [z[1] for z in segs]))
    Asq = mul(G, G); Bf = PW(G.P, [ia - q for q in G.f]); Bsq = mul(Bf, Bf)
    CA = dict(zip(pts, cum_int_exp(Asq, LAM_, pts, b))); CB = dict(zip(pts, cum_int_exp(Bsq, LAM_, pts, b)))
    tot = arb(0); nU = 0
    for u, v, k in segs:
        if k == 'A': tot += CA[v] - CA[u]
        elif k == 'B': tot += CB[v] - CB[u]
        else:
            nU += 1; tot += arb(v - u) * arb(3) ** 2 * (LAM_ * (arb(v) - arb(b))).exp()       # integrand <= 9 e^{lam(x-b)} (|h^|,|1/a1-h^| <= 3)
    tot = tot * arb(L0)
    nA = sum(1 for z in segs if z[2] == 'A'); nB = sum(1 for z in segs if z[2] == 'B')
    return tot, (nA, nB, nU)

def run(core=None, verbose=True, ncell=840):
    t0 = time.time(); c = core or Core(verbose=verbose); pr = c.pr; r, B, a, b, one = c.r, c.B, c.a, c.b, c.one
    res = {}
    def put(k, v, note=''):
        res[k] = dict(lo=L(v).str(15, radius=False), hi=U(v).str(15, radius=False), mid=arb(v).str(12), note=note); pr('  %-58s %-30s %s' % (k, arb(v).str(10), note))
    C = c.C; lam = arb(LAM_); l0 = arb(L0)
    I_lo, I_hi = b - DEL, one + DEL; umax = CC + DEL
    Jlo, Jhi = b - CC - 2 * DEL, one + CC + 2 * DEL                   # [b-.16, 1.16]
    ctx.prec = 300
    # ------------------------------------------------------------------ functions
    Fh = corr(c.We, c.h, fmpq(-1, 50), fmpq(6, 5)); Fh2 = restrict_to(d2(Fh), Jlo, Jhi)
    P2 = restrict_to(d2(c.phie), Jlo, Jhi)
    Z2 = restrict_to(d2(restrict_to(c.zF, b, fmpq(6, 5))), b, Jhi)                          # Z1'' = zeta^'' on (b,1.16], 0 below b
    X2 = restrict_to(d2(c.Shp).scale(-1), b, one)                                           # X~'' = -(S_h p)'' on (b,1), 0 elsewhere
    pr('functions ready (%.1fs); pieces Fh2 %d, P2 %d, Z2 %d, X2 %d' % (time.time() - t0, len(Fh2.f), len(P2.f), len(Z2.f), len(X2.f)))
    # sanity: kinks (jumps of the first derivative) inside J
    for nm, G in (('Fh', Fh), ('phi', c.phie), ('zeta', c.zF), ('X=-S_hp', c.Shp.scale(-1))):
        jj = [(round(float(arb(x)), 6), float(j.mid())) for x, j in jumps(G.der(), Jlo, Jhi, 1e-12)]
        pr('  sanity: jumps of %s\' in [b-.16,1.16] (approximant, > 1e-12): %s' % (nm, jj))
    # ------------------------------------------------------------------ (a) ell
    Hsq, Mx = sup_ell(Fh2, P2, umax, ncell, I_lo, I_hi, b)
    Hell = arb(Hsq).sqrt() + NORM_ADD; put('H*_ell = sup_u |H_u|_{L2(I)}', Hell, 'budA (45 shifts): 13.626')
    # ------------------------------------------------------------------ (b) psi_A, (c) rho_r
    zsq = sup_norm_shift(mul(Z2, Z2), -LAM_, +1, umax, ncell, I_lo, I_hi, b)
    HA = (arb(zsq) / l0).sqrt() + NORM_ADD; put("H*_A = sup_u |Z1''(.+u)/sqrt(Lam)|", HA, 'budA: 101.656')
    xsq = sup_norm_shift(mul(X2, X2), LAM_, -1, umax, ncell, I_lo, I_hi, b)
    Hr = (arb(xsq) * l0).sqrt() + NORM_ADD; put("H*_r = sup_u |sqrt(Lam) X''(.+u)|", Hr, 'budA: 23.114')
    # ------------------------------------------------------------------ (d) P*, Y* (triangle inequality over the two summands)
    pop = c.pope; Ye = c.Ye
    SpY = add(corr(Ye.reflect(), c.p, fmpq(-1, 5), fmpq(13, 10)), corr(Ye, c.p, fmpq(-1, 5), fmpq(13, 10)), 1)
    # ||sqrt(Lam) f(.-v)||^2 = e^{lam v} int_{I-v} Lam f^2 : in the shift variable u = -v this is e^{-lam u} [C(I_hi+u) - C(I_lo+u)]
    n_p = (arb(sup_norm_shift(mul(c.p, c.p), LAM_, -1, umax, ncell, I_lo, I_hi, b)) * l0).sqrt()
    n_pop = (arb(sup_norm_shift(mul(pop, pop), LAM_, -1, DEL, ncell, I_lo, I_hi, b)) * l0).sqrt()
    n_Y = (arb(sup_norm_shift(mul(Ye, Ye), -LAM_, +1, umax, ncell, I_lo, I_hi, b)) / l0).sqrt()
    n_SpY = (arb(sup_norm_shift(mul(SpY, SpY), -LAM_, +1, DEL, ncell, I_lo, I_hi, b)) / l0).sqrt()
    Pst = n_p + n_pop + 2 * NORM_ADD; Yst = n_Y + n_SpY + 2 * NORM_ADD
    put('sup_v |sqrt(Lam) p(.-v)|, |v|<=.105', n_p); put('sup_s |sqrt(Lam) pop(.-s)|, |s|<=.055', n_pop); put('P* <= sum', Pst, 'budA (grid, joint sup): 2.4553')
    put('sup_v |Y(.-v)/sqrt(Lam)|, |v|<=.105', n_Y); put('sup_s |S_p^T Y(.-s)/sqrt(Lam)|, |s|<=.055', n_SpY); put('Y* <= sum', Yst, 'budA (grid, joint sup): 17.0333')
    # unshifted norms (sanity vs ref2: Npp = |sqrt(Lam)(p+pop)| on [b,1.055] = 2.1738; N3 = |(Y+S_p^TY)/sqrt(Lam)| = 13.6295)
    G2 = add(c.p, pop, 1); G3 = add(Ye, SpY, 1)
    v2 = cum_int_exp(mul(G2, G2), LAM_, [b, one + DEL], b); v3 = cum_int_exp(mul(G3, G3), -LAM_, [b, one + DEL], b)
    put('sanity: |sqrt(Lam)(p+pop)| on [b,1.055]', ((v2[1] - v2[0]) * l0).sqrt(), 'ref2: 2.17381573653'); put('sanity: |(Y+S_p^TY)/sqrt(Lam)| on [b,1.055]', ((v3[1] - v3[0]) / l0).sqrt(), 'ref2 (S_p^TY on [b,1.055]): 13.6295339827')
    # ------------------------------------------------------------------ kink data (Lemma 6.1) with certified jump sizes and weights
    Lam = lambda x: l0 * (lam * (arb(x) - c.ab)).exp()
    w_inv = lambda xi: 1 / Lam(max(I_lo, xi - umax)).sqrt()            # sup of Lam^{-1/2} over x in I, |x-xi| <= c+delta (decreasing weight)
    w_dir = lambda xi: Lam(min(I_hi, xi + umax)).sqrt()                # sup of Lam^{1/2} (increasing weight)
    a0 = C['a0']; wb = C['wb']; pb = C['pb']; Yb = C['Yb']
    Ez1 = arb('7.3e-25')
    J_ell = wb / a0
    J_A = [(b, widen(c.zF.der().at(b), Ez1 + T2_), 'zeta1\'(b+)'), (2 * b, wb * pb, 'w(b)p(b+)'), (one - b, -wb / a0 ** 2 - Yb / a0, '-w(b)/a^2 - Y(b+)/a')]
    Xpb = widen(c.Shp.der().at(b, 1), T2_)                            # (S_h p)'(b+) = -X'(b+)
    J_r = [(b, Xpb, "X'(b+) = -(S_h p)'(b+)"), (one - b, pb / a0, 'p(b+)/a0')]
    put('ell kink: |J| = w(b)/a0 at 1-b', J_ell); put('   weight sup Lam^{-1/2}', w_inv(one - b))
    put('   check: jump of Fh\' at 1-b (approximant)', Fh.der().at(one - b, 1) - Fh.der().at(one - b, -1))
    sJw_ell = abs(J_ell) * w_inv(one - b)
    sJw_A = arb(0)
    for xi, J, nm in J_A:
        put('psi_A kink at %.6f: |J| (%s)' % (float(arb(xi)), nm), abs(J)); put('   weight psi_A at %.6f' % float(arb(xi)), w_inv(xi)); sJw_A += abs(J) * w_inv(xi)
    for xi, J, nm in ((2 * b, None, ''), (one - b, None, '')):
        put('   check: jump of zeta\' at %.6f (approximant)' % float(arb(xi)), c.zF.der().at(xi, 1) - c.zF.der().at(xi, -1))
    sJw_r = arb(0)
    for xi, J, nm in J_r:
        put('rho_r kink at %.6f: |J| (%s)' % (float(arb(xi)), nm), abs(J)); put('   weight rho_r at %.6f' % float(arb(xi)), w_dir(xi)); sJw_r += abs(J) * w_dir(xi)
    put('   check: jump of -(S_hp)\' at 1-b (approximant)', -(c.Shp.der().at(one - b, 1) - c.Shp.der().at(one - b, -1)))
    put('sum |J| w (ell)', sJw_ell, 'budA .25842*1.3512 = .3492'); put('sum |J| w (psi_A)', sJw_A, 'budA 59.01'); put('sum |J| w (rho_r)', sJw_r, 'budA 12.05')
    ceps = (arb(2) / 3).sqrt() * arb(2) ** (arb(-1) / 4); put('c_eps = (2/3)^(1/2) 2^(-1/4)', ceps)
    # ------------------------------------------------------------------ I2 (H10)
    pr('--- I2 = sup_box int_b^1 Lam max(h^2,(1/a1-h^)^2) (corners)')
    I2v = []
    for a1 in A1BOX:
        for ap in APBOX:
            v, cnt = i2_corner(c, a1, ap); v = v + arb('1e-20'); I2v.append(v); put('I2 corner a1=%s al\'=%s' % (a1, ap), v, 'segments A/B/U %s' % (cnt,))
    I2 = I2v[0]
    for v in I2v[1:]: I2 = I2.max(v)
    put('I2 (max over corners, upper end used)', arb(U(I2)), 'budA .8832 on the old box; filtA/filtB used .8829')
    out = dict(Hell=Hell, HA=HA, Hr=Hr, Pst=Pst, Yst=Yst, sJw_ell=sJw_ell, sJw_A=sJw_A, sJw_r=sJw_r, ceps=ceps, I2=arb(U(I2)))
    res['used'] = {k: dict(hi=U(v).str(15, radius=False)) for k, v in out.items()}
    res['time'] = time.time() - t0; res['ncell'] = ncell
    json.dump(res, open(OUT + ('coupling.json' if ncell == 2100 else 'coupling_%d.json' % ncell), 'w'), indent=1)
    pr('coupling done (%.1fs)' % (time.time() - t0))
    return out

T2_ = arb('1e-12')

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 840
    run(ncell=n)
