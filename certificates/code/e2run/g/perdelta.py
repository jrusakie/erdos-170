# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/perdelta.py -- data for one value of delta; budget box (vcert-01): a1 + gamma <= .6328125
(exact rational 6328125/10^7).
Everything that is computed at one grid value of delta (exact rational) for one shape:
 gap:    for every x-cell of XC and every rectangle R of (a1,gamma): rigorous lower bound of n0 (without G15) over cell x R  [n0lo],
         lower bound of (1/2) inf of the combined second derivative Xi (law part: 2V int N dnu >= 2V Nlo)              [Nlo],
         Gram data of L0_x = A_x + ap B_x at the nodes of XC                                                           [gramx];
 excess: for every t-cell of TC and ap-interval: lower bound of C(t) over cell x interval                              [Clo],
         Gram data of E_t = EA_t + ap EB_t at the nodes of TC                                                          [gramt].
Output: data/fix3g/pd_<shape>_<delta>.json (arb balls as strings; lower/upper ends are rigorous)."""
import sys, os, json
sys.path.insert(0, 'code/e2run/g')
from scalars import Scalars
from couplings import Couplings, Qstar
from filters import *

A1LO, A1HI, GMAX, SUMMAX = fmpq(621922, 10 ** 6), fmpq(630288, 10 ** 6), fmpq(4416, 10 ** 6), fmpq(6328125, 10 ** 7)
def rectangles():
    """cover of the budget box B (round2-spec 1) by rectangles [a1lo,a1hi] x [glo,ghi] in (a1, gamma)"""
    Rs = []; a_mid = fmpq(6262, 10 ** 4); a_c = SUMMAX - GMAX          # .6283965: corner of the cut
    for (u, v) in ((A1LO, a_mid), (a_mid, a_c)):
        Rs += [(u, v, fmpq(0), GMAX / 2), (u, v, GMAX / 2, GMAX)]
    n = 8
    for k in range(n):
        u = a_c + (A1HI - a_c) * fmpq(k, n); v = a_c + (A1HI - a_c) * fmpq(k + 1, n); g = SUMMAX - u
        Rs += [(u, v, fmpq(0), g / 2), (u, v, g / 2, g)]
    return Rs
def xcells(b):
    P = [fmpq(k, 500) for k in range(0, 81)] + [b]                     # step .002 on [0,.16], then [.16, b]
    return P
def tcells(b):
    P = [b] + [fmpq(k, 500) for k in range(81, 150)] + [fmpq(k, 100) for k in range(30, 101)]
    return P
def apints(aq):
    lo_, hi_ = A1LO - aq, SUMMAX - aq                                     # alpha' range of B: [a1min - a0, .6328125 - a0]
    return [(lo_ + (hi_ - lo_) * fmpq(k, 8), lo_ + (hi_ - lo_) * fmpq(k + 1, 8)) for k in range(8)]

def s_(x): return x.str(25, radius=True) if isinstance(x, arb) else str(x)

def pw_cellmin(F, cells, tol=1e-11):
    """rigorous lower bounds of the PW F on each cell [cells[i], cells[i+1]] (F's support must cover them)"""
    out = []
    for a, b_ in zip(cells[:-1], cells[1:]):
        m = None
        for i in range(len(F.f)):
            u, v = F.P[i], F.P[i + 1]
            if v <= a or u >= b_: continue
            za = arb(-1) if u >= a else arb((a - F.c[i]) / F.r[i]); zb = arb(1) if v <= b_ else arb((b_ - F.c[i]) / F.r[i])
            mn, mx = rng(F.f[i], tol, za, zb); m = mn if m is None else m.min(mn)
        out.append(m)
    return out

def pw_cellrange(F, cells, tol=1e-9):
    out = []
    for a, b_ in zip(cells[:-1], cells[1:]):
        lo_ = hi_ = None
        for i in range(len(F.f)):
            u, v = F.P[i], F.P[i + 1]
            if v <= a or u >= b_: continue
            za = arb(-1) if u >= a else arb((a - F.c[i]) / F.r[i]); zb = arb(1) if v <= b_ else arb((b_ - F.c[i]) / F.r[i])
            mn, mx = rng(F.f[i], tol, za, zb); lo_ = mn if lo_ is None else lo_.min(mn); hi_ = mx if hi_ is None else hi_.max(mx)
        if a < F.P[0] or b_ > F.P[-1]:                                    # outside the support the function is 0
            lo_ = arb(0) if lo_ is None else lo_.min(arb(0)); hi_ = arb(0) if hi_ is None else hi_.max(arb(0))
        out.append((lo_, hi_))
    return out

def imul(c, f):
    """inf of the product of two intervals c=(lo,hi), f=(lo,hi) (arb endpoints)"""
    cands = [c[0] * f[0], c[0] * f[1], c[1] * f[0], c[1] * f[1]]; m = cands[0]
    for z in cands[1:]: m = m.min(z)
    return m

def run(R, S, dl, out=None, verbose=True, do_gram=True):
    t0 = time.time(); b = R.b; a0 = R.a0; aq = R.aq; c = CUT
    sc = Scalars(R, S, dl, verbose=verbose)
    XC = xcells(b); RS = rectangles(); res = dict(shape=S.name, dl=q2s(dl), V=q2s(sc.V), XC=[q2s(q) for q in XC], RS=[[q2s(q) for q in r_] for r_ in RS])
    # ---------------- gap n0: common partition of the 13 coefficient PWs on [0,b]
    terms = sc.n0_terms(); Pc = clip(merge(*[F.P for _, F in terms] + [XC]), fmpq(0), b)
    Fr = [F.restrict(Pc) for _, F in terms]
    cap2 = lin([(1, sc.P6p), (R.Yb, sc.Jp), (1 / a0 ** 2, sc.Phidp)], fmpq(0), b); ca1ap = lin([(1, sc.KY), (-1, sc.Phip)], fmpq(0), b)
    cap2r = pw_cellrange(cap2, XC); ca1apr = pw_cellrange(ca1ap, XC)
    n0lo = []
    for (u, v, gl, gh) in RS:
        wh = U_(arb(gh) / a0 ** 2 + max(((arb(z) - a0) ** 2 / (a0 ** 2 * arb(z))) for z in (u, v)))    # w = 1/a1 - c_1 <= wh on R
        mins = None
        for a1 in (u, v):
            for g in (gl, gh):
                ap = a1 + g - aq; co = [f(arb(a1), arb(ap), arb(wh)) for f, _ in terms]
                polys = [sum((cc * Fk.f[j] for cc, Fk in zip(co, Fr)), arb_poly([0])) for j in range(len(Pc) - 1)]
                mv = pw_cellmin(PW(Pc, polys), XC)
                mins = mv if mins is None else [x.min(y) for x, y in zip(mins, mv)]
        da1 = arb(v - u); dg = arb(gh - gl)
        rem = [(2 * (cr[1] + car[1])).max(arb(0)) * da1 ** 2 / 8 + (2 * cr[1]).max(arb(0)) * dg ** 2 / 8 for cr, car in zip(cap2r, ca1apr)]
        n0lo.append([m - r_ for m, r_ in zip(mins, rem)])
    res['n0lo'] = [[s_(x) for x in row] for row in n0lo]
    t_n0 = time.time() - t0
    # ---------------- law part: N_x(z) >= (1/2) sum_k inf_window coef_k F_k''
    W2 = [(sc.KW2, 'x'), (sc.Psi5h2, '0'), (sc.Psi5p2, '0'), (sc.Psi6h2, '0'), (sc.Psi6p2, '0'), (sc.KY2, 'x'), (sc.Phih2, 'x'), (sc.Phip2, 'x')]
    win0 = []
    for F, kind in W2:
        if kind == '0': win0.append(rng_on(F, -c, c))
    # ranges of the x-terms on windows [x1-c, x2+c]: fine cells of length .002 then max/min over windows
    fine = [fmpq(k, 500) for k in range(-25, 107)]                       # [-.05, .212] covers [x1-c, x2+c] = [-.05, b+.05] for x2 <= b
    xr = {}
    for F, kind in W2:
        if kind == 'x': xr[id(F)] = pw_cellrange(F, fine)
    assert fine[0] <= -c and fine[-1] >= b + c
    def winrange(F, a, b_):
        lo_ = hi_ = None
        for (u, v), (l, h) in zip(zip(fine[:-1], fine[1:]), xr[id(F)]):
            if v <= a or u >= b_: continue
            lo_ = l if lo_ is None else lo_.min(l); hi_ = h if hi_ is None else hi_.max(h)
        return lo_, hi_
    Nlo = []
    for (u, v, gl, gh) in RS:
        a1r = (arb(u), arb(v)); apr = (arb(u + gl - aq), arb(v + gh - aq)); ap2r = (arb(0) if apr[0] * apr[1] < 0 else (apr[0] ** 2).min(apr[1] ** 2), (apr[0] ** 2).max(apr[1] ** 2))
        prod = lambda A, B: ((A[0] * B[0]).min(A[0] * B[1]).min(A[1] * B[0]).min(A[1] * B[1]), (A[0] * B[0]).max(A[0] * B[1]).max(A[1] * B[0]).max(A[1] * B[1]))
        neg = lambda A: (-A[1], -A[0])
        a1apr = prod(a1r, apr)
        c0 = [(arb(1), arb(1)), apr, neg(apr), neg(ap2r)]                 # Psi5h'', Psi5p'', -ap Psi6h'', -ap^2 Psi6p''
        base = sum((imul(cc, f) for cc, f in zip(c0, win0)), arb(0))
        row = []
        for x1, x2 in zip(XC[:-1], XC[1:]):
            a_, b_ = x1 - c, x2 + c
            tot = base + imul(neg(a1r), winrange(sc.KW2, a_, b_)) + imul(a1apr, winrange(sc.KY2, a_, b_)) + imul(neg(a1r), winrange(sc.Phih2, a_, b_)) + imul(neg(a1apr), winrange(sc.Phip2, a_, b_))
            row.append(tot / 2)
        Nlo.append(row)
    res['Nlo'] = [[s_(x) for x in row] for row in Nlo]
    t_law = time.time() - t0 - t_n0
    # ---------------- excess C(t) per t-cell and ap-interval
    TC = tcells(b); AI = apints(aq); res['TC'] = [q2s(q) for q in TC]; res['AI'] = [[q2s(p), q2s(q)] for p, q in AI]
    Pt = clip(merge(sc.KFh.P, sc.Kz.P, sc.KSpY.P, TC), b, R.one); KF, Kz, KS = [F.restrict(Pt) for F in (sc.KFh, sc.Kz, sc.KSpY)]
    KSr = pw_cellrange(sc.KSpY, TC); Clo = []
    for (p1, p2) in AI:
        mins = None
        for ap in (p1, p2):
            apa = arb(ap); polys = [arb_poly([1]) - KF.f[j] - Kz.f[j] * apa + KS.f[j] * apa * apa for j in range(len(Pt) - 1)]
            mv = pw_cellmin(PW(Pt, polys), TC); mins = mv if mins is None else [x.min(y) for x, y in zip(mins, mv)]
        rem = [k[1].max(arb(0)) * arb(p2 - p1) ** 2 / 4 for k in KSr]
        Clo.append([m - r_ for m, r_ in zip(mins, rem)])
    res['Clo'] = [[s_(x) for x in row] for row in Clo]
    t_C = time.time() - t0 - t_n0 - t_law
    res['times'] = dict(scalars_gap=sc.t_gap, scalars_exc=sc.t_exc, n0=t_n0, law=t_law, C=t_C)
    if verbose: print('  %s dl=%.6f: n0 %.1f s, law %.1f s, C %.1f s' % (S.name, float(dl), t_n0, t_law, t_C), flush=True)
    # ---------------- Gram data
    if do_gram:
        t1 = time.time(); Cp = Couplings(R, S, dl, k=sc.k); gx = []; ex = []
        for x in XC:
            if x == 0: gx.append(None); continue
            G, err = Cp.gram_gap(x); gx.append({k_: s_(v_ + arb(0, 1) * err) for k_, v_ in G.items()})
        t2 = time.time()
        gt = []
        for t in TC:
            G, err = Cp.gram_exc(t); gt.append({k_: s_(v_ + arb(0, 1) * err) for k_, v_ in G.items()})
        res['gramx'] = gx; res['gramt'] = gt; res['times'].update(gram_gap=t2 - t1, gram_exc=time.time() - t2)
        if verbose: print('  %s dl=%.6f: gram gap %.1f s (%d pts), gram exc %.1f s (%d pts)' % (S.name, float(dl), t2 - t1, len(XC), time.time() - t2, len(TC)), flush=True)
    res['time'] = time.time() - t0
    if out: json.dump(res, open(out, 'w'))
    return res, sc

if __name__ == '__main__':
    R = RefObjects(); nm = sys.argv[1]; dl = fmpq(int(sys.argv[2]), 10 ** 6); S = Shape(nm)
    res, sc = run(R, S, dl, out=DAT + 'pd_%s_%s.json' % (nm, sys.argv[2]), do_gram=(len(sys.argv) < 4))
    print('total %.1f s' % res['time'])
