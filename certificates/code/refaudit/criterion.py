# Erdos Problem 170, certificate package.  Piece refaudit: Section 3 and Appendix A; verify.py group(s): reference.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""refaudit/criterion.py -- the a posteriori criterion for the reference, formula by formula as printed in Appendix A of the paper (Table tab:reference-data,
Lemmas lem:reference-newton, -slope, -dual, -convex, Theorem thm:reference-criterion, Table tab:reference-criterion), for the half-widths d = 1e-6 and 1e-4.
Written separately from certify.py, which proves the same with slightly different groupings; both use core.py (piecewise polynomials) and opnorm.py (inverse operators).
Arithmetic: ball arithmetic, 500 bits.  u(x) / l(x) are upper / lower ends of balls, so every number below is a bound in the direction in which it is used.
Output: data/refaudit/criterion.json (decimals rounded outwards)."""
from data import *
from opnorm import inv_norms
ctx.prec = 500; D = load(); a, b, h, w, p, one = D.a, D.b, D.h, D.w, D.p, D.one; bt = arb(b); ZERO = arb(0)
def u(x): return hi(arb(x))
def l(x): return lo(arb(x))
def need(x, text):
    if not bool(x): raise AssertionError('criterion violated: ' + text)
def out(x, up_=True, digits=14):
    """decimal string rounded upwards (downwards)"""
    v = arb(x).upper() if up_ else arb(x).lower(); s = '%.*e' % (digits, float(v)); m, e = s.split('e'); k = 0
    while not bool(arb(s) >= v if up_ else arb(s) <= v): k += 1; s = '%.*fe%s' % (digits, float(m) + (k if up_ else -k) * 10.0 ** -digits, e)
    return s
def minus(F, k): return PW(F.P, [q - k for q in F.f])
def jumps(F): return sum((up(F.f[i + 1](arb(-1)) - F.f[i](arb(1))) for i in range(len(F.f) - 1)), ZERO)
def ends(F, x=None, y=None, tol=1e-12): return rngPW(F, x, y, tol=tol)[1]                       # enclosures of minimum and maximum on [x, y]
def sup(F, tol=1e-12): r = ends(F, tol=tol); return u(r[1].max(-r[0]))
def d1(F): return F.der()
def d2(F): return F.der().der()

# ---------------------------------------------------------------- residuals and norms of the approximation (Table tab:reference-data)
phi = corr(h, h, fmpq(0), one)
r1 = minus(add(h.scale(a), phi, 1, clip(merge(h.P, phi.P), b, one)), 1); r3 = minus(add(w.scale(a), corr(even(w), h, b, one), 1), 1)
r4 = add(add(corr(h, p, b, one), corr(p, h, b, one), 1), add(p.scale(a), h, 1), 1)
e1, e1p, e1pp = supnorm(r1), supnorm(d1(r1)), supnorm(d2(r1)); e2 = up(h.f[0](arb(-1))); e3, e3p, e3pp = supnorm(r3), supnorm(d1(r3)), supnorm(d2(r3)); e4 = supnorm(r4); e5 = up(1 - inner(w, h))
dh = d1(h); H = sup(h, 1e-15); Lh = sup(dh); neg = u((-ends(dh)[0]).max(ZERO)); jh = u(jumps(h) + e2); TV = u(2 * H + 2 * neg + 2 * jh); H1 = u(h.integral() + arb(10) ** -30)
Wi = sup(w); wmin = l(ends(w)[0]); W1 = u(w.integral()); P = sup(p); P1 = u(inner(p, p).sqrt() * (1 - bt).sqrt()); Lp = sup(d1(p), 1e-9); pb = l(p.f[0](arb(-1))); nu = l(-(inner(w, p) + inner(w, corr(p, p, b, one)))); jw = jumps(w)
UP = dict(eps1=e1, eps1p=e1p, eps1pp=e1pp, eps2=e2, eps3=e3, eps3p=e3p, eps3pp=e3pp, eps4=e4, eps5=e5, H=H, H1=H1, L=Lh, T=TV, W=Wi, W1=W1, P=P, P1=P1, Lp=Lp, j=jh, jw=jw, minus_min_dh=neg)
res = dict(data_upper={k: out(v) for k, v in UP.items()}, data_lower=dict(nu=out(nu, False), p_at_b=out(pb, False), w_min=out(wmin, False)), windows={})

def newton(r_res, r_bd, p0, Ph, Rn, d):
    """radii with (eq:reference-newtoncond); found by iteration, then checked"""
    ra = rh = ZERO; m = 1 - 2 * bt + 2 * d
    for _ in range(80):
        Q = ra * rh + m * rh * rh; A = u((r_bd + Rn * (r_res + Q)) / p0); B = u(Rn * (r_res + Q) + Ph * A)
        if bool(A <= ra) and bool(B <= rh): break
        ra, rh = u(A * arb('1.0001')), u(B * arb('1.0001'))
    Q = ra * rh + m * rh * rh
    need(bool(r_bd + Rn * (r_res + Q) <= p0 * ra) and bool(Rn * (r_res + Q) + Ph * ra <= rh) and bool(2 * Rn * Q < p0 * ra) and bool(2 * Rn * Q * (1 + Ph / p0) < rh), '(C2) radii'); return ra, rh

def window(dq, factor):
    d = arb(dq); need(4 * d < bt, 'd < b/4'); rho = u(80 * d); Rn, Rt = inv_norms(D, 400, d0=float(d) * 1.0000001, rho=rho, Lip=Lh)      # (C1); inv_norms stops if the condition fails
    cp = u(ends(dh, b, b + dq)[1]); g = ends(d1(phi), b - dq, b + 2 * dq); sm, sp = l(-g[1]), u(-g[0])                                   # slopes of h~ and of the autocorrelation near b
    r_res = u(e1 + (1 + a) * e2 + (d * sp).max(H * (cp * d * d / 2 + e2 * d))); r_bd = u(e2 + cp * d); gp = u(d * P * (H + 2 * TV) + d * d * P * cp)
    Pe = u(Rn * (e4 + e2 + gp)); p0 = l(pb - d * Lp - Pe); Ph = u(P + Pe); need(p0 > 0, '(C2) p_0 > 0')
    ra, rh = newton(r_res, r_bd, p0, Ph, Rn, d); Rh = u(rh + r_bd); need(bool(Rh <= rho) and bool(ra <= rho), '(C2) radii at most rho'); am = l(a - ra)
    den = 1 - Rh / am - d * (H + Rh) / am; need(den > 0, '(C3) denominator'); ET = u((Rh + jh + (2 * Rh * TV + ra * Lh + e1p) / am + d * (Lh + (H + Rh) * TV / am)) / den)
    Ef = u(Rh * (2 * TV + ET)); c1 = l((sm - Ef) / (a + ra)); c2 = u((sp + Ef) / am)
    rw = u(Rt * (e3 + ra * Wi + 2 * Rh * (W1 + d * Wi) + d * Wi * (2 * H + TV))); rU = u(rw * (H1 + Rh) + (W1 + d * Wi) * Rh + d * Wi * H)
    Umax = u(ends(corr(w, h, fmpq(0), b + dq), b - dq, b + dq)[1]); need(rw < wmin, '(C4) w > 0'); need(rU < 1 - Umax, '(C4) U < 1')
    P1d = u(P1 + d * P); Cg = u(c2 * (2 * Rh + H)); Pc = u(Rn * (e4 + e2 + gp + Rh * (1 + 2 * P1d) + ra * P)); need(c1 > 2 * Rn * Cg * d, '(C3) c_1'); Ga = u((P + Pc) / (c1 - 2 * Rn * Cg * d))
    z = u(Pc + 2 * Rn * Cg * Ga * d); Z = u(z * (1 - bt + d) + 2 * d * (c2 * Ga + P)); W_ = u(Wi + rw); mono = l(pb - d * Lp - Pc); need(mono > 0, '(C5) p(b) - d L_p - P_c')
    cvx = l(nu - rw * (P1d + P1d * P1d / 2) - 4 * d * W_ * P * (1 + P1d) - W_ * (Z * (1 + P1d) + Z * Z / 2)); need(cvx > 0, '(C5) convexity constant')
    ra0, rh0 = newton(e1, e2, l(pb - Rn * e4), u(P + Rn * e4), Rn, ZERO); rw0 = u(Rt * (e3 + ra0 * Wi + 2 * rh0 * W1)); G0 = u(e5 + rw0 * (H1 + rh0) + W1 * rh0); need(G0 / (2 * cvx) < d / Ga, '(C6)')
    da = u(G0 / (2 * cvx)); Ea = u(ra0 + da); Eb = u(Ga * da); Eh = u(rh0 + ((P + Pc) * da + Rn * Cg * Eb * Eb).max(c2 * Eb)); Ew = u(Rt * (e3 + Ea * Wi + 2 * Eh * (W1 + Eb * Wi) + Eb * Wi * (2 * H + TV))); Em = u(ra0 + (1 - bt) * rh0 + G0 * G0 / (4 * cvx))
    uniq = u(4 * Rn * (1 - bt + d) * factor * (1 + Ph / p0))
    hiv = dict(R=Rn, R_T=Rt, c_plus=cp, sigma_plus=sp, r_a=ra, R_h=Rh, E_T=ET, r_w=rw, r_U=rU, P_hat=Ph, c_2=c2, C_g=Cg, P_c=Pc, Gamma=Ga, Z=Z, max_U=Umax, defect0=G0, defect0_over_2cvx=da, E_a=Ea, E_b=Eb, E_h=Eh, E_w=Ew, E_m=Em, uniqueness=uniq)
    lov = dict(sigma_minus=sm, p_0=p0, c_1=c1, slope_margin=mono, convexity=cvx, dual_margin=l(1 - Umax - rU), d_over_Gamma=l(d / Ga))
    return dict(d=str(dq), upper={k: out(v) for k, v in hiv.items()}, lower={k: out(v, False) for k, v in lov.items()}, conditions='C1-C6 hold')

for dq in (fmpq(1, 10 ** 6), fmpq(1, 10 ** 4)):
    res['windows'][str(dq)] = r = window(dq, arb('0.018')); print('d = %s: (C1)-(C6) hold' % dq)
    for k in ('upper', 'lower'): print('  %s bounds: ' % k + ', '.join('%s %.6e' % (n, float(v)) for n, v in r[k].items()))
res['m_approx'] = (a + h.integral()).str(60); print('a~ + int h~ =', res['m_approx']); print('residuals and norms: ' + ', '.join('%s %.6e' % (k, float(v)) for k, v in res['data_upper'].items()), res['data_lower'])
json.dump(res, open(OUT + 'criterion.json', 'w'), indent=1)
