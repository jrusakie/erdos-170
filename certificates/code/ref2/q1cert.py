# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/q1cert.py -- O4(b): the one-variable functions of main-05 7.2 (definitions of code/main/N3.py) as exact piecewise polynomials, and
  (i)   Q1''(z) >= 2.1528 - 22.6 z^2  on |z|<=.16,
  (ii)  theta(x) <= w(b) beta x^2 (1+2.7 x^2)  on 0<x<=.11   (for x<0 the literal definitions give theta=0),
  (iii) 2q(z)/z^2 -> c0.
 q(z)  = (Psi(z)+Psi(-z))/2 - Psi(0),  Psi(z) = int_b^inf W(t) phi(t+z) dt          (phi = h o h, even, 0 for |t|>=1)
 B1(x) = int_b^{b+x} w(t) sigma(t-x) dt   (sigma = phi-1 on (0,b)),   B2(x) = int_0^x (1-F(b+s-x)) h(b+s) ds,   theta = B1+B2,  Q1 = q - theta/2.
Arithmetic: arb on exact PW functions built from refaudit's approximants; transfer to the exact functions: [ref2-01] section 4."""
import sys, json, time, bisect
sys.path.insert(0, 'code/ref2')
from base import *

STRIP = arb('1e-26')    # generous bound for every strip / tiny-jump / one-sided-limit effect (note 1.2): checked below to dominate them

def poly_pw(F, coeffs):
    """F + polynomial in x (coeffs in x, exact rationals) as a PW (exact re-expansion on every piece)"""
    return PW(F.P, [q + poly_x(F, i, coeffs) for i, q in enumerate(F.f)])

def poly_x(F, i, coeffs):
    c, r_ = arb(F.c[i]), arb(F.r[i]); x = arb_poly([c, r_]); g = arb_poly([0]); xp = arb_poly([1])
    for a_ in coeffs: g += xp * arb(a_); xp = xp * x
    return g

def sup_absP(F, lo=None, hi=None, tol=1e-10):
    _, g = rngPW(F, lo, hi, tol=tol); return U(g[1].max(-g[0]))

def build(r):
    b, one, h, w = r.bq, r.one, r.h, r.w; z0 = fmpq(0)
    phi = corr(h, h, z0, one); phie = PW(phi.reflect().P[:-1] + phi.P, phi.reflect().f + phi.f)          # even phi on [-1,1]
    Wp = restrict_to(r.Wfull, b, fmpq(6, 5))
    Z = fmpq(17, 100)
    Psi = corr(Wp, phie, -Z, Z)
    Pr = Psi.reflect(); P0 = Psi.at(z0)
    PsiR = restrict_to(Psi, z0, Z); PrR = restrict_to(Pr, z0, Z); q = add(PsiR, PrR, 1).scale(arb(1) / 2); q = PW(q.P, [g - P0 for g in q.f])
    sig = restrict_to(phi, z0, b); sig = PW(sig.P, [g - 1 for g in sig.f])
    B1m = corr(Wp, sig, -b, z0); B1 = B1m.reflect()                                    # B1(x) = corr(W_+,sigma)(-x), x in [0,b]
    F = restrict_to(corr(w, h, z0, b + fmpq(1, 100)), z0, b); g1F = PW(F.P, [1 - g for g in F.f])
    B2m = corr(h, g1F, -b, z0); B2 = B2m.reflect()                                    # B2(x) = corr(h,1-F)(-x)
    th = add(B1, B2, 1); Zt = fmpq(4, 25)
    Q1 = add(restrict_to(q, z0, Zt), restrict_to(th, z0, Zt).scale(arb(-1) / 2), 1)
    return dict(phi=phi, Psi=Psi, q=q, B1=B1, B2=B2, th=th, Q1=Q1, F=F, sig=sig, Wp=Wp)

def jump_sum(G, skip=()):
    return sum((up(G.f[i + 1](arb(-1)) - G.f[i](arb(1))) for i in range(len(G.f) - 1) if G.P[i + 1] not in skip), arb(0))

def transfers(r, B):
    """note 4.1-4.3: transfer bounds exact-minus-approximant for q'', theta'' and the third derivatives of h (near b+) and phi (on (0,b))."""
    a, b, one, h, w = r.a, r.bq, r.one, r.h, r.w; am = a - r.Ea; X = fmpq(4, 25); T = {}
    phi, F, sig = B['phi'], B['F'], B['sig']
    h1f, h2f, h3f = h.der(), h.der().der(), h.der().der().der()
    # crude a priori sup norms of the exact functions (approximant range + transfer + STRIP)
    M1 = U(sup_absP(h1f) + r.Eh1 + STRIP); M2 = U(sup_absP(h2f) + r.Eh2 + STRIP); H3 = sup_absP(h3f, b, one - b)
    Hm = U(sup_absP(h) + r.Eh + STRIP)
    # jumps of the approximant h~ (all internal breaks, 1-b included) and its value at b~ (the exact h vanishes at b)
    J0 = U(jump_sum(h) + up(h.at(b))); J1 = U(jump_sum(h1f))
    tinyJ = U(J1 * M1 + 2 * J0 * M2)
    r1 = add(h.scale(a), restrict_to(phi, b, one), 1); r1 = PW(r1.P, [g - 1 for g in r1.f]); e1ppp = supnorm(r1.der().der().der())
    h1L1 = U((1 - arb(b)) * M1)                                                   # int |h~'| <= (1-b) sup|h~'|
    # (4.3)  phi''' = -int h'(x) h''(x+t) dx on (0,b);  a h''' = h''(1-t)/a + int h'(x)h''(x+t)dx on (b,1-b)  (exact; approximants up to r1''' and jumps)
    E3phi = U((1 - arb(b)) * r.Eh1 * M2 + h1L1 * r.Eh2 + tinyJ + STRIP)
    E3h = U((E3phi + r.Eh2 / am + M2 * r.Ea / am ** 2 + e1ppp + r.Ea * H3) / am + STRIP)
    M3 = U(H3 + E3h); M4h = U((M3 / am + M1 * M2 + M1 * M3) / am); M4phi = U(M1 * (M2 + M3))
    strip3h = U(4 * r.Eb * M4h); strip3phi = U(4 * r.Eb * M4phi)
    T.update(M1=M1, M2=M2, H3=H3, M3=M3, M4h=M4h, M4phi=M4phi, J0=J0, J1=J1, tinyJ=tinyJ, e1ppp=e1ppp, E3phi=E3phi, E3h=E3h, strip3h=strip3h, strip3phi=strip3phi)
    # check that STRIP dominates 10*Eb*(sup of the next derivative) for all point values used (next derivatives bounded by 1e3, printed)
    nxt = [M2, M3, sup_absP(w.der(), b, b + X), sup_absP(w.der().der(), b, b + X), sup_absP(w.der().der().der(), b, b + X), sup_absP(F.der().der(), fmpq(1, 10), b), sup_absP(phi.der().der().der(), fmpq(1, 10), b + fmpq(1, 100))]
    T['next_max'] = U(max(nxt, key=lambda v: float(v)))
    assert bool(10 * r.Eb * T['next_max'] < STRIP / 10) and bool(tinyJ < STRIP / 10) and bool(strip3h < STRIP) and bool(strip3phi < STRIP)
    # (4.1) q'' : |q*''-q~''| <= sup|W*-W~| int_{-1}^{1}|phi*''| + int_b^{6/5}|W~| sup|phi*''-phi~''| + STRIP
    EWm = U(r.Ew.max(r.EW)); Wl1 = U(sup_absP(B['Wp']) * (fmpq(6, 5) - arb(b))); P2 = U(sup_absP(phi.der().der()) + r.Ephi2 + STRIP)
    T['Eq2'] = U(EWm * 2 * P2 + Wl1 * r.Ephi2 + STRIP)
    # (4.2) theta'' = A0 B'(x) + C'(x) E0 + A'(0) B(x) + C(x) E'(0) + int_0^x [A''(x-v) B(v) + C(v) E''(x-v)] dv
    Ephi0 = U(2 * Hm * (1 - arb(b)) * r.Eh + STRIP)
    w0 = U(abs(w.at(b)) + r.Ew + STRIP); w1 = U(abs(w.der().at(b)) + r.Ew1 + STRIP); h1 = U(abs(h1f.at(b)) + r.Eh1 + STRIP)
    Bp = U(sup_absP(phi.der(), fmpq(0), b) + r.Ephi1 + STRIP); Bm = U(sup_absP(sig) + Ephi0)
    Cp = U(sup_absP(F.der()) + r.EF1 + STRIP); Cm = U(sup_absP(PW(F.P, [1 - g for g in F.f])) + r.EF + STRIP)
    A2m = U(sup_absP(w.der().der(), b, b + X) + r.Ew2 + STRIP); E2m = U(sup_absP(h2f, b, b + X) + r.Eh2 + STRIP)
    S = STRIP; ew, ew1, ew2, ep1, ef, ef1, eh1, eh2 = [U(e + S) for e in (r.Ew, r.Ew1, r.Ew2, r.Ephi1, r.EF, r.EF1, r.Eh1, r.Eh2)]   # each difference + STRIP (shift b* vs b~)
    T['Eth2'] = U(ew * Bp + w0 * ep1 + ef1 * U(up(h.at(b)) + S) + Cp * U(up(h.at(b)) + S) + ew1 * Bm + w1 * Ephi0 + ef * h1 + Cm * eh1
                  + arb(X) * (ew2 * Bm + A2m * Ephi0 + ef * E2m + Cm * eh2) + 10 * S)
    return T

def geo_min_over_x4(D, lo, hi, E0):
    """rigorous lower bound of min over [lo,hi] of (D(x) - E0 x^2)/x^4, D a PW polynomial; geometric subdivision + centred forms"""
    best = None; u = lo
    while u < hi:
        v = min(u * fmpq(21, 20), hi); st = [(u, v, 0)]
        while st:
            p, q_, d = st.pop(); m = (p + q_) / 2; i = min(max(bisect.bisect_right(D.P, m) - 1, 0), len(D.f) - 1)
            if D.P[i] > p or D.P[i + 1] < q_:                                       # split at the break inside
                cut = [z for z in D.P if p < z < q_][0]; st += [(p, cut, d), (cut, q_, d)]; continue
            zu, zv = arb((p - D.c[i]) / D.r[i]), arb((q_ - D.c[i]) / D.r[i]); e = enclose(D.f[i], zu, zv)
            num = e - arb(E0) * arb(q_) ** 2
            val = num / arb(q_) ** 4 if bool(num >= 0) else num / arb(p) ** 4
            lowv = L(val)
            if lowv < 0 and d < 40: st += [(p, m, d + 1), (m, q_, d + 1)]; continue
            best = lowv if best is None else best.min(lowv)
        u = v
    return best

def best_C(F, F0, lo, hi, N=2000):
    """sampled sup of (F0 - F(z))/z^2 on [lo,hi] (numerical, for information)"""
    m = arb(-100)
    for k in range(N + 1):
        z = lo + (hi - lo) * fmpq(k, N); m = m.max((F0 - F.at(z, -1 if z == hi else 1)) / arb(z) ** 2)
    return m

def best_C_theta(th, wbb, lo, hi, N=2000):
    m = arb(-100)
    for k in range(N + 1):
        z = lo + (hi - lo) * fmpq(k, N); m = m.max((th.at(z, -1 if z == hi else 1) / (wbb * arb(z) ** 2) - 1) / arb(z) ** 2)
    return m

def local_theta(r, B, T, xs):
    """Lemma 4.4 of the note: for 0 < x <= xs (exact functions)
         (theta(x) - w0 beta x^2)/x^4 <= [w1 B2 + f1 h2 + w0 sup B3 + j sup E3 + sup A2 MB + sup C2 ME]/24 + xs (|w1| M3B + |f1| M3E)/120,
       A(u)=w(b+u), B(v)=sigma(b-v), C(v)=1-F(b-v), E(u)=h(b+u), sups over [0,xs] (B3 = B''' = -phi'''(b-v), E3 = h'''(b+u), A2 = w''(b+u),
       C2 = -F''(b-v));  w0=w(b), w1=w'(b+), B2=phi''(b), f1=F'(b-), h1=h'(b+), h2=h''(b+), j=a w0, beta=a h1, MB >= B(v)/v, ME >= E(u)/u."""
    b, a = r.bq, r.a; h, w = r.h, r.w; phi, F = B['phi'], B['F']; x2 = 2 * xs
    for G, lo_, hi_ in ((phi, b - x2, b), (F, b - x2, b), (h, b, b + x2), (w, b, b + x2)):
        assert not any(lo_ < z < hi_ for z in G.P), 'a break inside the local interval'
    h1f, h2f, h3f = h.der(), h.der().der(), h.der().der().der(); w2f = w.der().der(); p2f, p3f = phi.der().der(), phi.der().der().der(); F1f, F2f = F.der(), F.der().der()
    E = lambda v, e: v + arb(0, 1) * (e + STRIP)
    w0 = E(w.at(b), r.Ew); w1 = E(w.der().at(b), r.Ew1); h1 = E(h1f.at(b), r.Eh1); h2 = E(h2f.at(b), r.Eh2); B2 = E(p2f.at(b), r.Ephi2)
    f1 = E(F1f.at(b, -1), r.EF1); aa = E(a, r.Ea); j = aa * w0; beta = aa * h1
    _, g = rngPW(p3f, b - x2, b, tol=1e-16); supB3 = U(-g[0] + T['E3phi'] + T['strip3phi']); M3B = U(g[1].max(-g[0]) + T['E3phi'] + T['strip3phi'])
    _, g = rngPW(h3f, b, b + x2, tol=1e-16); supE3 = U(g[1] + T['E3h'] + T['strip3h']); M3E = U(g[1].max(-g[0]) + T['E3h'] + T['strip3h'])
    _, g = rngPW(w2f, b, b + x2, tol=1e-16); supA2 = U(g[1] + r.Ew2 + STRIP)
    _, g = rngPW(F2f, b - x2, b, tol=1e-16); supC2 = U(-g[0] + r.EF2 + STRIP)
    assert bool(supA2 > 0) and bool(supC2 > 0)
    xsa = arb(xs)
    assert bool(beta - abs(B2) * xsa / 2 - M3B * xsa ** 2 / 6 > 0) and bool(h1 - abs(h2) * xsa / 2 - M3E * xsa ** 2 / 6 > 0)   # B, E >= 0 on [0,xs]
    MB = U(beta + abs(B2) * xsa / 2 + M3B * xsa ** 2 / 6); ME = U(h1 + abs(h2) * xsa / 2 + M3E * xsa ** 2 / 6)
    lead = (w1 * B2 + f1 * h2 + w0 * supB3 + j * supE3 + supA2 * MB + supC2 * ME) / 24
    rem = xsa * (abs(w1) * M3B + abs(f1) * M3E) / 120
    c4 = (w1 * B2 + f1 * h2 - w0 * p3f.at(b, -1) + j * h3f.at(b) + w2f.at(b) * beta - F2f.at(b, -1) * h1) / 24    # exact formula, values +- transfer
    ids = dict(jh1_minus_w0beta=j * h1 - w0 * beta, w0B2_plus_jh2=w0 * B2 + j * h2, w1beta_plus_f1h1=w1 * beta + f1 * h1)        # identities (note 4.4)
    return dict(bound=U(lead + rem), lead=lead, rem=rem, c4=c4, w0=w0, beta=beta, supB3=supB3, supE3=supE3, supA2=supA2, supC2=supC2, ids=ids,
                phi3L=p3f.at(b, -1), phi3R=p3f.at(b), h3R=h3f.at(b))

def run(verbose=True):
    t0 = time.time(); r = Ref(verbose=verbose); b, one = r.bq, r.one; res = {}
    pr = (lambda *z: print(*z, flush=True)) if verbose else (lambda *z: None)
    def put(k, v, note=''):
        res[k] = dict(mid=arb(v).str(15), lo=L(v).str(16, radius=False), hi=U(v).str(16, radius=False), note=note); pr('  %-58s %-34s %s' % (k, arb(v).str(12), note))
    B = build(r); q, th, Q1 = B['q'], B['th'], B['Q1']; pr('build done (time %.1f)' % (time.time() - t0))
    T = transfers(r, B); Eq2, Eth2 = T['Eq2'], T['Eth2']
    pr('transfer: |q*\'\'-q~\'\'| <= %.2e, |theta*\'\'-theta~\'\'| <= %.2e, E3phi %.2e, E3h %.2e, a priori M1 %.3f M2 %.3f M3 %.2f M4h %.1f M4phi %.1f, next-derivative max %.1f, jumps J0 %.1e J1 %.1e, r1\'\'\' %.1e (time %.1f)'
       % (float(Eq2), float(Eth2), float(T['E3phi']), float(T['E3h']), float(T['M1']), float(T['M2']), float(T['M3']), float(T['M4h']), float(T['M4phi']), float(T['next_max']), float(T['J0']), float(T['J1']), float(T['e1ppp']), time.time() - t0))
    for k in ('Eq2', 'Eth2', 'E3phi', 'E3h', 'M3', 'M4h', 'M4phi', 'e1ppp', 'tinyJ'): res['T_' + k] = '%.3e' % float(T[k])
    wb = r.w.at(b); beta = r.a * r.h.der().at(b); wbb = wb * beta
    Ewbb = U(r.Ew * 2 + r.Eh1 + r.Ea * 4 + 2 * STRIP); wbbE = wbb + arb(0, 1) * Ewbb; wbbL = L(wbbE)          # w*(b) beta* in this ball
    Tab = json.load(open(TAB))['table']; c0ref = Tab["c0=int_b^1 w phi''"]['mid']
    q2 = q.der().der(); th2 = th.der().der(); Q12 = Q1.der().der(); EQ = U(Eq2 + Eth2 / 2)
    put("q''(0) = Psi''(0) = lim 2q(z)/z^2", q2.at(fmpq(0)) + arb(0, 1) * Eq2, 'c0 of main-05: 2.46357'); res['c0 refaudit table'] = c0ref; pr('  c0 (refaudit table)', c0ref)
    put("theta''(0+)", th2.at(fmpq(0)) + arb(0, 1) * Eth2, '= 2 w(b) beta exactly (note 4.4)'); put('w(b) beta', wbbE)
    put("theta(0), theta'(0) (approximant, exact = 0)", arb(up(th.at(fmpq(0)))).max(arb(up(th.der().at(fmpq(0))))))
    put("theta'''(0+) (approximant, exact = 0)", th.der().der().der().at(fmpq(0)))
    put("Q1''(0) = c0 - w(b) beta", Q12.at(fmpq(0)) + arb(0, 1) * EQ)
    # ---- (i)  D(z) = Q1''(z) - 2.1528 + 22.6 z^2 >= 0 on [0,.16]
    Dz = poly_pw(Q12, [fmpq(-21528, 10000), 0, fmpq(226, 10)]); _, g = rngPW(Dz, tol=1e-16)
    put("(i) min_[0,.16] Q1''-2.1528+22.6z^2", g[0] - EQ, 'must be >= 0')
    q2r = restrict_to(q2, fmpq(0), fmpq(4, 25)); Dq = poly_pw(q2r, [fmpq(-21528, 10000), 0, fmpq(226, 10)]); _, g = rngPW(Dq, tol=1e-16)
    put("(i') min_[0,.16] q''-2.1528+22.6z^2 (Q1=q for z<0 if theta=0 there)", g[0] - Eq2, 'must be >= 0')
    _, g2 = rngPW(Q12, tol=1e-16); put("min Q1'' on [0,.16]", g2[0] - EQ); put("Q1''(.16)", Q12.at(fmpq(4, 25), -1) + arb(0, 1) * EQ)
    put("-Q1''''(0+)/2 (approximant): best C as z->0", -Q1.der().der().der().der().at(fmpq(0)) / 2, 'NUMERICAL')
    Cbest = best_C(Q12, Q12.at(fmpq(0)), fmpq(1, 100), fmpq(4, 25)); put("sup (Q1''(0)-Q1''(z))/z^2, z in [.01,.16] sampled", Cbest, 'NUMERICAL')
    # ---- (ii) theta(x) <= w(b)beta x^2 (1+2.7x^2) on (0,.11]: (a) [xs,.11] from the approximant + transfer, (b) (0,xs] local lemma
    xs = fmpq(1, 10 ** 6)
    th11 = restrict_to(th, fmpq(0), fmpq(11, 100))
    D2 = PW(th11.P, [poly_x(th11, i, [0, 0, wbbL, 0, fmpq(27, 10) * wbbL]) - th11.f[i] for i in range(len(th11.f))])
    E0 = U(Eth2 / 2 + up(th.at(fmpq(0))) / arb(xs) ** 2 + up(th.der().at(fmpq(0))) / arb(xs))      # |theta*-theta~|(x) <= E0 x^2 for x >= xs
    mn = geo_min_over_x4(D2, xs, fmpq(11, 100), E0)
    put('(ii-a) min_[1e-6,.11] (w(b)b x^2(1+2.7x^2)-theta)/x^4', mn, 'must be > 0 (transfer included)')
    loc = local_theta(r, B, T, xs)
    put('(ii-b) sup_(0,1e-6] (theta-w(b)b x^2)/x^4 (Lemma 4.4)', loc['bound'], 'must be < 2.7 w(b) beta')
    put('2.7 w(b) beta (lower end used)', fmpq(27, 10) * wbbL)
    put('  c4 = lim (theta-w(b)b x^2)/x^4 (exact formula)', loc['c4']); put('  c4/(w(b) beta) = best constant C as x->0', loc['c4'] / wbbE)
    put('  lemma: x^5 remainder (times xs)', loc['rem']); put("  phi'''(b-), phi'''(b+), h'''(b+) (approximant)", loc['phi3L']); pr('     ', loc['phi3R'].str(10), loc['h3R'].str(10))
    for k, v in loc['ids'].items(): put('  identity ' + k, v, 'must contain 0')
    put('c4 (approximant theta\'\'\'\'(0+)/24)', th.der().der().der().der().at(fmpq(0)) / 24, 'NUMERICAL cross-check of the exact formula')
    Cth = best_C_theta(th, wbb, fmpq(1, 200), fmpq(11, 100)); put('sup C(x)=(theta/(w(b)b x^2)-1)/x^2, x in [.005,.11] sampled', Cth, 'NUMERICAL')
    Cth16 = best_C_theta(th, wbb, fmpq(1, 200), fmpq(4, 25)); put('same on [.005,.16]', Cth16, 'NUMERICAL')
    for x in (fmpq(1, 20), fmpq(11, 100), fmpq(4, 25)):
        put('theta(%s)/(w(b)beta x^2)' % float(x), th.at(x, -1) / (wbb * arb(x) ** 2)); put('2q(%s)/z^2' % float(x), 2 * q.at(x, -1) / arb(x) ** 2)
    json.dump(res, open(OUT + 'q1cert.json', 'w'), indent=1); pr('time %.1f' % (time.time() - t0)); return r, B, res

if __name__ == '__main__':
    run()
