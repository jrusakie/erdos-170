# Erdos Problem 170, certificate package.  Piece ref2: Appendix B; verify.py group(s): auxiliary.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ref2/p1cert.py -- O4(c): inequality (P1) of main-05 section 4, and O4(d): one-variable facts of sections 1, 7.3, 8-10 that do not involve the filter.
 (P1)  G(x) := W(x) - alpha' Y(x) - kappa Lam(x) (1/a1 - h(x) - alpha' p(x))_+ >= 0 on [b,1],   W - alpha' Y >= 0 on [1,1.2],
       for all (a1, alpha') in [.6219,.6303] x [-.0048,.0071];  kappa = 1.3, Lam(x) = .055 e^{4(x-b)}.
 Reduction (note 5.1): G is increasing in a1 and concave in alpha'  =>  it suffices to take a1 = .6219 and alpha' at the two end points.
 Arithmetic: arb; W~, Y~, h~, p~ are exact PW polynomials (refaudit + ysolve) on the same partition of [b,1]; branch and bound on cells with centred forms,
 Lam enclosed by monotonicity; errors exact-minus-approximant from base.py / ycert.ybuild (+ STRIP for the b*-b~ shift)."""
import sys, json, time
sys.path.insert(0, 'code/ref2')
from ycert import *
STRIP = arb('1e-26')
KAP = fmpq(13, 10); L0 = fmpq(11, 200); LAMBDA = 4

def cell_enc(F, u, v):
    """enclosure of the PW polynomial F on [u,v] (one piece; the first piece is used, polynomially extended, slightly left of its start)"""
    i = F.piece(max((u + v) / 2, F.P[0])); return enclose(F.f[i], arb((u - F.c[i]) / F.r[i]), arb((v - F.c[i]) / F.r[i]))

def point(F, x):
    i = F.piece(max(x, F.P[0])); return F.f[i](arb((x - F.c[i]) / F.r[i]))

def p1_min(r, Y, ap, a1, EY, tol=fmpq(1, 10 ** 7), split=32):
    """certified enclosure [lo, up] of min_{[b*,1]} G for fixed (a1, alpha'), and an x where the upper bound is attained."""
    b, one = r.bq, r.one; ap = fmpq(ap) if not isinstance(ap, fmpq) else ap; apa = arb(ap); inv = arb(1) / arb(a1)
    P1 = add(r.w, Y, -apa); P2 = add(r.h, r.p, apa)                                   # w~ - alpha' Y~ ,  h~ + alpha' p~  (same partition)
    e1 = U(r.Ew + abs(apa) * EY + 2 * STRIP); e2 = U(r.Eh + abs(apa) * r.Ep + 2 * STRIP)
    bs = arb(b) - arb(0, 1) * r.Eb                                                     # b* in this ball
    lam_hi = lambda x: arb(L0) * (LAMBDA * (arb(x) - bs)).exp().upper() * 1
    lam_lo = lambda x: arb(L0) * (LAMBDA * (arb(x) - bs)).exp().lower() * 1
    def lower(u, v):
        A = cell_enc(P1, u, v); D = inv - cell_enc(P2, u, v)
        return L(A - e1 - arb(KAP) * U(lam_hi(v)) * arb(U(D + e2)).max(arb(0)))
    def upper(x):
        A = point(P1, x); D = inv - point(P2, x)
        return U(A + e1 - arb(KAP) * L(lam_lo(x)) * arb(L(D - e2)).max(arb(0)))
    x0 = b - fmpq(1, 10 ** 32)                                                         # covers b* (|b*-b~| <= 1.5e-33)
    cells = []
    for i in range(len(P1.f)):
        u, v = (x0 if i == 0 else P1.P[i]), P1.P[i + 1]
        for k in range(split): cells.append((u + (v - u) * fmpq(k, split), u + (v - u) * fmpq(k + 1, split)))
    ub = None; arg = None
    for u, v in cells:
        for x in (u, v, (u + v) / 2):
            val = upper(x)
            if ub is None or val < ub: ub, arg = val, x
    lb = None; st = list(cells); n = 0
    while st:
        u, v = st.pop(); n += 1; lo_ = lower(u, v)
        if lo_ >= ub - arb(tol): lb = lo_ if lb is None else lb.min(lo_); continue
        m = (u + v) / 2; val = upper(m)
        if val < ub: ub, arg = val, m
        if v - u < fmpq(1, 10 ** 12): lb = lo_ if lb is None else lb.min(lo_); continue
        st += [(u, m), (m, v)]
    return lb, ub, arg, n

def run(verbose=True):
    t0 = time.time(); r = Ref(verbose=verbose); a, b, one = r.a, r.bq, r.one; X2 = fmpq(6, 5); res = {}
    pr = (lambda *z: print(*z, flush=True)) if verbose else (lambda *z: None)
    def put(k, v, note=''):
        res[k] = dict(mid=arb(v).str(15), lo=L(v).str(16, radius=False), hi=U(v).str(16, radius=False), note=note); pr('  %-62s %-32s %s' % (k, arb(v).str(10), note))
    B = ybuild(r); Y, Ye, EY, EYa, Ym = B['Y'], B['Ye'], B['EY'], B['EYa'], B['Ym']
    pr('Y~ loaded: |Y*-Y~| <= %.2e on [b,1], %.2e on [b,1.2]  (time %.1f)' % (float(EY), float(EYa), time.time() - t0))
    # ---------------- (c) (P1) on [b,1]
    pr('--- (P1) on [b,1]: min of G = W - a\'Y - 1.3 Lam (1/a1 - h - a\'p)_+   (a1 = .6219, the worst case)')
    out = {}
    for ap in (fmpq(-48, 10000), fmpq(71, 10000), fmpq(-47, 10000), fmpq(89, 10000)):
        lb, ub, arg, n = p1_min(r, Y, ap, fmpq(6219, 10000), EY)
        tag = "alpha'=%+.4f" % float(arb(ap)); out[tag] = (lb, ub, arg)
        put('(P1) min_[b,1] G, ' + tag, arb(lb).union(arb(ub)), 'at x = %.6f (%d cells)' % (float(arb(arg)), n))
    # value at b (attained there for alpha' < 0)
    for ap in (fmpq(-48, 10000), fmpq(71, 10000)):
        Gb = (r.w.at(b) + arb(0, 1) * r.Ew) - arb(ap) * (Y.at(b) + arb(0, 1) * EY) - arb(KAP) * arb(L0) * (1 / arb(fmpq(6219, 10000)) - arb(ap) * (r.p.at(b) + arb(0, 1) * r.Ep) - arb(0, 1) * r.Eh)
        put("G(b+), alpha'=%+.4f, a1=.6219" % float(arb(ap)), Gb + arb(0, 1) * STRIP)
    # monotonicity in a1 check at the other end of the box (for information): a1 = .6303
    lb, ub, arg, n = p1_min(r, Y, fmpq(-48, 10000), fmpq(6303, 10000), EY); put("(P1) min_[b,1] G, alpha'=-.0048, a1=.6303 (information)", arb(lb).union(arb(ub)), 'at x = %.6f' % float(arb(arg)))
    # ---------------- (P1) on [1,1.2]:  W - alpha' Y >= 0
    pr('--- (P1) on [1,1.2]: min of W - a\'Y')
    W12 = restrict_to(r.Wfull, one, X2); Y12 = restrict_to(Ye, one, X2)
    for ap in (fmpq(-48, 10000), fmpq(71, 10000), fmpq(89, 10000)):
        Fp = add(W12, Y12, -arb(ap)); _, g = rngPW(Fp, tol=1e-14)
        put("min_[1,1.2] (W - alpha'Y), alpha'=%+.4f" % float(arb(ap)), g[0] - arb(0, 1) * U(r.EW + abs(arb(ap)) * EYa + STRIP))
    _, g = rngPW(W12, tol=1e-14); put('min W on [1,1.2]', g[0] - arb(0, 1) * U(r.EW + STRIP)); put('max W on [1,1.2]', g[1] + arb(0, 1) * U(r.EW + STRIP))
    # ---------------- (d) one-variable facts
    pr('--- (d) data of section 1 and one-variable facts of sections 7.3-10 (no filter)')
    E = lambda v, e: v + arb(0, 1) * (e + STRIP)
    aa = E(a, r.Ea); w0 = E(r.w.at(b), r.Ew); h1 = E(r.h.der().at(b), r.Eh1); pb = E(r.p.at(b), r.Ep); j = aa * w0; beta = aa * h1
    put('a0', aa); put('b', E(arb(b), r.Eb)); put('w(b)', w0); put('j = a0 w(b)', j); put("h'(b+)", h1); put("beta = a0 h'(b+)", beta); put('p(b+)', pb)
    put('p on [1-b,1] + 1/a0^2 (approximant, exact = 0)', r.p.at(fmpq(9, 10)) + 1 / a ** 2)
    pp = corr(r.p, r.p, b, one); G2 = add(r.p, pp, 1)
    Vt = inner(r.w, G2) + arb(0, 1) * U(r.Ew * l1_upper(G2) + l1_upper(r.w) * r.Ep * (1 + 2 * (r.P1 + r.Ep)) + 100 * r.Eb)
    put("V~ = <w, p + p o p>", Vt, 'refaudit: -2.30176507581717'); put("p(b+)^2 j / h'(b+)", pb ** 2 * j / h1, "main-05 s.8 writes B -> -V~ + this = 2.30; -V~ alone = 2.3018")
    X3 = fmpq(2102, 10000); _, g = rngPW(r.w, b, X3, tol=1e-14)
    put('W(.2102)', E(r.w.at(X3), r.Ew)); put('max W on [b,.2102]', E(g[1], r.Ew)); put('min W on [b,.2102]', E(g[0], r.Ew))
    _, g = rngPW(r.w, tol=1e-14); put('max W on [b,1]', E(g[1], r.Ew)); put('min W on [b,1]', E(g[0], r.Ew))
    lam1 = arb(L0) * (LAMBDA * (1 - (arb(b) + arb(0, 1) * r.Eb))).exp(); put('Lam(1) = .055 e^{4(1-b)}', lam1)
    # unfiltered part of C_e(t) (K = delta_0): a0 W(t) - alpha' zeta^(t) = (a0 + alpha') W - alpha' a0 Y on [b,1]
    for ap in (fmpq(-48, 10000), fmpq(71, 10000), fmpq(89, 10000)):
        apa = arb(ap); Ce = add(r.w.scale(a + apa), Y.scale(a), -apa); eC = U((a + abs(apa) + r.Ea) * r.Ew + r.Ea * B['Wm'] + abs(apa) * (a * EY + r.Ea * Ym) + STRIP)
        _, g = rngPW(Ce, tol=1e-14); put("min_[b,1] a0 W - alpha' zeta^, alpha'=%+.4f" % float(arb(ap)), g[0] - arb(0, 1) * eC)
        for t in (b, fmpq(1, 5), fmpq(3, 10)): put("   at t=%.4f" % float(arb(t)), Ce.at(t) + arb(0, 1) * eC)
        _, g = rngPW(Ce, fmpq(3, 10), one, tol=1e-14); put("   min on [.3,1]", g[0] - arb(0, 1) * eC)
    # prototype mismatch: code/main/N1.py Yext integrates S_h^T Y over t in [b,1] only; for x in (1+b,1.2] it omits (1/a) int_1^{x-b} Y(t) h(x-t) dt
    X1 = one + b; Yr = restrict_to(Ye, one, X2 - b); Dm = corr(Yr.reflect(), r.h, X1, X2).scale(1 / a)
    _, g = rngPW(Dm, tol=1e-12); put('N1-prototype omission on (1+b,1.2]: max', g[1], '(1/a) int_1^{x-b} Y(t)h(x-t)dt, NUMERICAL-size (approximants)')
    put('   min', g[0]); put('   value at 1.2', Dm.at(X2, -1))
    json.dump(res, open(OUT + 'p1cert.json', 'w'), indent=1); pr('time %.1f' % (time.time() - t0)); return res

if __name__ == '__main__':
    run()
