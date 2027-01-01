# Erdos Problem 170, certificate package.  Piece coreT4: Section 10 and Appendix I; verify.py group(s): assembly, transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""coreT4/transfer_items.py -- independent itemisation of core-01's transfer lemma ([core-01], section 2.2).

What is checked.  Core evaluates derived functions D (correlations of the reference functions) on their APPROXIMANTS (exact piecewise
polynomials, refaudit's PW class) and widens every range by a fixed slack (T2 = 1e-12 in onevar.py, NORM_ADD = 1e-9 / T2_ = 1e-12 in
coupling.py).  Here, for every such use (a "site": function, derivative order, interval), D*^(m) - D~^(m) is written as an explicit list of
terms and every term is bounded in arb with the certified transfer constants of refaudit/ref2:

  D(t) = int f(x) g(x+t) dx.  Each derivative is moved onto g ('g') or f ('f'); the a.c. part of D^(m) is then a finite sum of
    ('int', i, j)  +- int f^(i)(y-t) g^(j)(y) dy
    ('bg',  r, q)  +- sum_k [g^(r)]_{y_k} f^(q)(y_k - t)      (jumps of g^(r) at its break points y_k)
    ('bf',  r, q)  +- sum_j [f^(r)]_{x_j} g^(q)(x_j + t)      (jumps of f^(r) at its break points x_j)
  (gen_terms below; e.g. 'gg' gives int(0,2) + bg(1,0) - bg(0,1), 'ff' gives int(2,0) + bf(1,0) - bf(0,1), 'gf' gives -int(1,1) - bf(0,1) - bg(0,1)).
  The representation is chosen so that every factor is differentiated at most to its certified transfer order (h, W, phi: 2; p, Y, X: 1;
  derived factors: what is itemised for them here).

Bounds per term (off the strips of D; every break point of every approximant -- including the spurious ones -- gets its own term):
  integral term   TB_f[i] |g*^(j)|_1 + |f~^(i)|_1 TB_g[j] + (strips of f and g: width 2 DEL per break point, integrand <= 2 A A)
  break term      TBJ_phi[r] A_psi[q] + |[phi~^(r)]| (TB_psi[q] + DEL S_psi[q+1])         (phi = jumping factor, psi = evaluated factor)
  with TB = transfer bound off strips, A = a-priori sup of the exact function (valid everywhere), S = sup of the approximant (Chebyshev l1),
  TBJ_phi[r] = 2 (TB_phi[r] + 2 DEL (A_phi[r+1] + S_phi[r+1])) the jump difference (exact jump at the exact break vs approximant jump),
  DEL = 40 Eb >= every break-point shift and strip half-width.  A range of D~^(m) transfers to D*^(m) with TB_D[m] + 2 DEL (A_D[m+1] + S_D[m+1]).
A-priori sups: base functions from the approximant + transfer + strip excursion, the order above the transfer order from refaudit
(|h'''| <= 38.6, |w'''| <= 59.8, |W'''| <= 56.7) and from the equations for p'' and Y'' (derived below); derived functions from the same term lists
with every term bounded by products of a-priori sups (no circularity).

Hypotheses (from other pieces, not re-proved here): the transfer constants of refaudit-01 / ref2-01 (loaded from their code: Ref, ybuild; the
zeta^ constants are recomputed with ycert's formulas), the strip convention of ref2-01 section 1.2, the identities used for p' and Y (ref2-01
1.3 and 2.1), and that every true break point of an exact function is (within DEL of) a break point of its approximant.
Output: data/coreT4/transfer_items.json; log on stdout.  Imports core's common.Core read-only; writes nothing outside data/coreT4/."""
import sys, os, json, time
sys.dont_write_bytecode = True
ROOT = '.'
sys.path.insert(0, ROOT + '/code/core')
from common import Core, PW, corr, add, restrict_to, supnorm, l1_upper, sup_abs, arb, fmpq, ctx, U, L, STRIP
OUTD = ROOT + '/data/coreT4/'
THR = 1e-15                                      # |approximant jump| above this: counted as a TRUE break (exact break table); below: spurious
DQ = fmpq(1, 10 ** 29)                           # rational widening (>= DEL) for the activity test of break terms

def gen_terms(seq):
    """term list of D^(len(seq)) for D(t) = int f(x) g(x+t) dx; seq: which factor receives each derivative"""
    T = [('int', 0, 0, 1)]
    for ch in seq:
        N = []
        for k, i, j, sg in T:
            if k == 'int':
                N += [('int', i, j + 1, sg), ('bg', j, i, sg)] if ch == 'g' else [('int', i + 1, j, -sg), ('bf', i, j, -sg)]
            elif k == 'bg': N.append(('bg', i, j + 1, -sg))
            else: N.append(('bf', i, j + 1, sg))
        T = N
    return T

def jumps_all(G):
    """(x, |jump| upper, jump mid) at every break point of the PW G, support end points included (G = 0 outside)"""
    out = []; n = len(G.f)
    for i, x in enumerate(G.P):
        left = G.f[i - 1](arb(1)) if i > 0 else arb(0); right = G.f[i](arb(-1)) if i < n else arb(0)
        d = right - left; out.append((x, U(abs(d)), float(d.mid())))
    return out

def nonzero_cells(G):
    return [(G.P[i], G.P[i + 1]) for i, q in enumerate(G.f) if any(not cf.is_zero() for cf in q.coeffs())]

class Node:
    """a function: approximant PW, transfer order, TB[m] (m <= ord), A[m] (m <= ord+1), approximant sups/L1 norms/jumps, flattened term counts"""
    def __init__(s, name, F, ordT):
        s.name, s.F, s.ord = name, F, ordT
        s.Dv = [F]
        for _ in range(ordT + 2): s.Dv.append(s.Dv[-1].der())
        s.lo, s.hi = F.P[0], F.P[-1]; s.len = arb(s.hi - s.lo); s.nb = len(F.P)
        s.S = [U(supnorm(G)) for G in s.Dv]
        s.N1 = [U(l1_upper(G)) for G in s.Dv[:ordT + 2]]
        s.J = [jumps_all(s.Dv[r_]) for r_ in range(ordT + 2)]
        s.nz = [nonzero_cells(G) for G in s.Dv]
        s.TB, s.A, s.cnt, s.items = {}, {}, {m: (1, 1) for m in range(ordT + 1)}, {}
    def TBJ(s, r_):
        assert r_ <= s.ord, (s.name, r_); return U(2 * (s.TB[r_] + XW * (s.A[r_ + 1] + s.S[r_ + 1])))
    def N1x(s, m):                                   # upper bound of |F*^(m)|_1 (strips included)
        return U(s.N1[m] + s.len * s.TB[m] + s.nb * XW * s.A[m])
    def N1A(s, m):
        return s.N1x(m) if (m <= s.ord and m in s.TB) else U(s.len * s.A[m])

def active(nd, q, lo_, hi_):
    lo_ -= DQ; hi_ += DQ
    return any(u <= hi_ and v >= lo_ for u, v in nd.nz[q])

def corr_eval(f, g, seq, t0, t1, mode, keep=False):
    """bound for D = corr(f,g), D^(len(seq)) on t in [t0,t1]: mode 'TB' (exact - approximant, off strips) or 'A' (a-priori sup of the exact).
    Returns (bound, n_true, n_all, items)"""
    tot = arb(0); nt = na = 0; items = []
    for k, i, j, sg in gen_terms(seq):
        if k == 'int':
            if mode == 'TB':
                assert i <= f.ord and j <= g.ord
                e1 = U(f.TB[i] * g.N1x(j)); e2 = U(f.N1[i] * g.TB[j])
                es = U(XW * (f.nb * (f.A[i] + f.S[i]) * g.A[j] + g.nb * f.S[i] * (g.A[j] + g.S[j])))
                e = U(e1 + e2 + es); ct, ca = f.cnt[i][0] * g.cnt[j][0], f.cnt[i][1] * g.cnt[j][1]
                if keep: items.append(dict(kind='int', sign=sg, f='%s^(%d)' % (f.name, i), g='%s^(%d)' % (g.name, j), bound=float(e),
                                           parts=dict(TBf_x_L1g=float(e1), L1f_x_TBg=float(e2), strips=float(es)), flat_true=ct, flat_all=ca))
            else:
                e = U(min(f.A[i] * g.N1A(j), f.N1A(i) * g.A[j])); ct = ca = 0
            tot += e; nt += ct; na += ca
            continue
        jn, vn = (g, f) if k == 'bg' else (f, g)
        r_, q = i, j
        for x, Jm, Jmid in jn.J[r_]:
            lo_, hi_ = (x - t1, x - t0) if k == 'bg' else (x + t0, x + t1)
            if not active(vn, q, lo_, hi_): continue
            tru = abs(Jmid) > THR
            if mode == 'TB':
                assert q <= vn.ord
                e = U(jn.TBJ(r_) * vn.A[q] + Jm * (vn.TB[q] + DEL * vn.S[q + 1])); ct, ca = (vn.cnt[q][0] if tru else 0), vn.cnt[q][1]
                if keep: items.append(dict(kind=k, sign=sg, jump='[%s^(%d)]' % (jn.name, r_), value='%s^(%d)' % (vn.name, q), x=float(arb(x).mid()),
                                           loc=LAB(x), jump_mid=Jmid, true=tru, bound=float(e), flat_true=ct, flat_all=ca))
            else:
                e = U((Jm + jn.TBJ(r_)) * vn.A[q]); ct = ca = 0
            tot += e; nt += ct; na += ca
    return U(tot), nt, na, items

class Corr(Node):
    """derived node D = corr(f, g) with representation seqs[m]"""
    def __init__(s, name, F, ordT, f, g, seqs, t0=None, t1=None):
        Node.__init__(s, name, F, ordT); s.f, s.g, s.seqs = f, g, seqs
        s.t0 = F.P[0] if t0 is None else t0; s.t1 = F.P[-1] if t1 is None else t1
    def build(s):
        for m in range(s.ord + 2):
            s.A[m] = corr_eval(s.f, s.g, s.seqs[m], s.t0, s.t1, 'A')[0]
        for m in range(s.ord + 1):
            e, nt, na, it = corr_eval(s.f, s.g, s.seqs[m], s.t0, s.t1, 'TB', keep=True)
            s.TB[m] = e; s.cnt[m] = (nt, na); s.items[m] = it
        return s

class Sum(Node):
    """D = sum of corr parts (same approximant as core's object)"""
    def __init__(s, name, F, ordT, parts):
        Node.__init__(s, name, F, ordT); s.parts = parts
    def build(s):
        for m in range(s.ord + 2): s.A[m] = U(sum((p.A[m] for p in s.parts), arb(0)))
        for m in range(s.ord + 1):
            s.TB[m] = U(sum((p.TB[m] for p in s.parts), arb(0))); s.cnt[m] = (sum(p.cnt[m][0] for p in s.parts), sum(p.cnt[m][1] for p in s.parts))
        return s

LAB = None; DEL = XW = None

def run():
    global LAB, DEL, XW
    t0 = time.time(); log = []
    def pr(*z):
        line = ' '.join(str(v) for v in z); log.append(line); print(line, flush=True)
    c = Core(verbose=False); r, B = c.r, c.B; a, b, one = c.a, c.b, c.one; ab = arb(b); bf = float(ab.mid())
    def LAB_(x):
        xf = float(arb(x).mid())
        for k in range(-3, 4):
            for m in range(-6, 7):
                if abs(xf - (k + m * bf)) < 1e-12:
                    if m == 0: return '%d' % k
                    sb = ('%+d' % m).replace('+1', '+').replace('-1', '-') if abs(m) == 1 else '%+d' % m
                    return ('%s%sb' % ('' if k == 0 else k, sb)).lstrip('+') if k != 0 else ('%sb' % sb).lstrip('+')
        return '%.6g' % xf
    LAB = LAB_
    Eb = U(r.Eb); DEL = U(40 * Eb); XW = U(2 * DEL)
    am = B['am']; amr = arb(am)
    # ------------------------------------------------------------------ certified transfer constants (inputs)
    E = {k: U(getattr(r, k)) for k in 'Ea Eb Eh Eh1 Eh2 Ew Ew1 Ew2 EW EW1 EW2 Ephi1 Ephi2 Ep Ep1'.split()}
    E['EYa'], E['EY1'] = U(B['EYa']), U(B['EY1'])
    EWm, EW1m, EW2m = U(B['EWm']), U(B['EW1m']), U(B['EW2m'])
    Ym, Y1n, H1, ER0, ER1, ER2, EYa, EY1 = (B[k] for k in 'Ym Y1n H1 ER0 ER1 ER2 EYa EY1'.split())
    E['Ez0'] = U((a + r.Ea) * EYa + r.Ea * Ym + EWm + 100 * r.Eb)                     # ycert.run formulas (ref2-01 2.4), recomputed
    E['EzF'] = U(ER0 + EYa * 2 * H1 + 2 * r.Eh * Y1n + 100 * r.Eb)
    E['Ez1'] = U(ER1 + 3 * EYa / am + 2 * r.Eh1 * Y1n + r.Ea / am ** 2 * Ym + 1000 * r.Eb)
    Ih2 = U(sup_abs(r.h.der().der()) * (1 - ab) + r.Eh2); hpb = r.h.der().at(b)
    E['Ez2'] = U(ER2 + EYa * (2 * Ih2 + hpb + r.Eh1) + EY1 / am + 2 * r.Eh2 * Y1n + 2 * r.Eh1 * Ym + 4 * r.Ea * sup_abs(c.Ye.der()) + 10 ** 4 * r.Eb)
    E['Ephi0'] = U(2 * r.Hm * (1 - ab) * r.Eh + STRIP)                                  # |phi*-phi~| (ref2-01 3.x: 2 Hm (1-b) Eh + STRIP)
    E['EWm'], E['EW1m'], E['EW2m'] = EWm, EW1m, EW2m
    pr('transfer constants (upper ends): ' + ', '.join('%s %.3e' % (k, float(v)) for k, v in E.items()))
    pr('ref2-01 values: Ez0 9.2e-26, EzF 2.7e-25, Ez1 7.3e-25, Ez2 5.0e-24 (recomputed above); DEL = 40 Eb = %.3e' % float(DEL))
    # ------------------------------------------------------------------ approximants (exactly as core builds them)
    h, p, Ye, We, phie, sig, X, Shp, pope, zF = c.h, c.p, c.Ye, c.We, c.phie, c.sig, c.X, c.Shp, c.pope, c.zF
    z0 = fmpq(0); s17, s16, s12, s11, s_a = fmpq(17, 100), fmpq(4, 25), fmpq(3, 25), fmpq(11, 100), fmpq(1, 100)
    Fh_ = corr(We, h, fmpq(-1, 50), fmpq(6, 5))
    SpYa_ = corr(Ye.reflect(), p, fmpq(-1, 5), fmpq(13, 10)); SpYb_ = corr(Ye, p, fmpq(-1, 5), fmpq(13, 10)); SpY_ = add(SpYa_, SpYb_, 1)
    Shpa_ = corr(h, p, z0, one); Shpb_ = corr(p, h, z0, one)
    phiap_ = corr(h, h, -one, one)
    F = dict(Fp=corr(p, Fh_, -s17, s17), Yphi=corr(phie, Ye, -s17, s17), Ysig=corr(sig, Ye, z0, s17), Wp=corr(We, p, -s17, s17), AXY=corr(X, Ye, -s17, s17),
             Gs=corr(Shp, Ye, -s12, s12), PP=corr(pope, We, -s12, s12), Yp=corr(p, Ye, -s17, s17), Ypop=corr(pope, Ye, -s12, s12))
    pr('approximants built (%.1fs); pieces: Fh %d, SpY %d, %s' % (time.time() - t0, len(Fh_.f), len(SpY_.f), {k: len(v.f) for k, v in F.items()}))
    # ------------------------------------------------------------------ base nodes
    nh = Node('h', h, 2); nW = Node('W', We, 2); np_ = Node('p', p, 1); nY = Node('Y', Ye, 1); nYm = Node('Y-', Ye.reflect(), 1)
    nphi = Node('phi', phie, 2); nsig = Node('sig', sig, 2); nX = Node('X', X, 1); nz = Node('zeta', zF, 2)
    lam = arb(4)
    # h: transfer Eh, Eh1, Eh2; a priori |h'''| <= 38.6 (refaudit-01 l.83), |h''''| <= 355.6 near b (q1cert M4h) for the strip excursion of h'''
    nh.TB = {0: E['Eh'], 1: E['Eh1'], 2: E['Eh2']}
    nh.A[3] = U(arb('38.6') + XW * arb('355.6'))
    for m in (2, 1, 0): nh.A[m] = U(nh.S[m] + nh.TB[m] + XW * nh.A[m + 1])
    # W (even, [-1.3,1.3] cut): EWm = max(Ew,EW) etc.; |w'''| <= 59.8, |W'''| <= 56.7 (refaudit-01 l.83); 4th derivative <= 1e4 (generous) for the excursion
    nW.TB = {0: EWm, 1: EW1m, 2: EW2m}
    nW.A[3] = U(arb('59.8') + XW * arb('1e4'))
    for m in (2, 1, 0): nW.A[m] = U(nW.S[m] + nW.TB[m] + XW * nW.A[m + 1])
    def SJ(nd, r_):                                  # a-priori sum over all break points of |exact jumps of nd^(r)|
        return U(sum((Jm for _, Jm, _ in nd.J[r_]), arb(0)) + nd.nb * nd.TBJ(r_))
    # p: transfer Ep (sup on [b*,1], continuation), Ep1; a priori p' and p'' from  a p' = -h' + int h'(x)p(x+t)dx - int p(x)h'(x+t)dx + p(1-t)/a
    np_.TB = {0: E['Ep'], 1: E['Ep1']}
    np_.A[0] = U(np_.S[0] + E['Ep'] + STRIP)
    h1L1 = nh.N1x(1)
    np_.A[1] = U((nh.A[1] + 2 * h1L1 * np_.A[0] + np_.A[0] / amr) / amr)
    #   a p'' = -h'' + int h' p'(.+t) + sum_k [p]_k h'(y_k-t) - int p h''(.+t) - sum_k [h']_k p(y_k-t) - p'(1-t)/a   (a.c. parts)
    np_.A[2] = arb('1e30')                                     # placeholder for TBJ_p[0] (needs A_p[1] only)
    SJp0 = U(sum((Jm for _, Jm, _ in np_.J[0]), arb(0)) + np_.nb * U(2 * (np_.TB[0] + XW * (np_.A[1] + np_.S[1]))))
    SJh1 = SJ(nh, 1); SJh0 = SJ(nh, 0)
    pL1 = U(np_.N1[0] + np_.len * np_.TB[0] + np_.nb * XW * np_.A[0])
    np_.A[2] = U((nh.A[2] + h1L1 * np_.A[1] + SJp0 * nh.A[1] + pL1 * nh.A[2] + SJh1 * np_.A[0] + np_.A[1] / amr) / amr)
    pr('a priori: |p*| <= %.4g, |p*\'| <= %.4g, |p*\'\'| <= %.4g  (approximant sups %.4g, %.4g, %.4g)' % (float(np_.A[0]), float(np_.A[1]), float(np_.A[2]), float(np_.S[0]), float(np_.S[1]), float(np_.S[2])))
    # Y: a* Y + S_h^T Y = R := W + W*p on [b*,1.2];  (S_h^T f) = f conv h + corr(f,h):  |(S^T f)'| <= 2(|f| |h'|_1 + sum|[h]| |f|),
    #    |(S^T f)''| <= 2(|f| |h''|_1 + sum|[h']| |f| + sum|[h]| |f'|);  |R'| <= |W'|(1+|p|_1) + sum|[W]| |p|;  |R''| <= |W''|(1+|p|_1) + sum|[W']||p| + sum|[W]||p'|
    nY.TB = {0: E['EYa'], 1: E['EY1']}
    nY.A[0] = U(nY.S[0] + E['EYa'] + STRIP)
    SJW0 = SJ(nW, 0); SJW1 = SJ(nW, 1)
    AR1 = U(nW.A[1] * (1 + pL1) + SJW0 * np_.A[0]); AR2 = U(nW.A[2] * (1 + pL1) + SJW1 * np_.A[0] + SJW0 * np_.A[1])
    nY.A[1] = U((AR1 + 2 * (nY.A[0] * h1L1 + SJh0 * nY.A[0])) / amr)
    h2L1 = nh.N1x(2)
    nY.A[2] = U((AR2 + 2 * (nY.A[0] * h2L1 + SJh1 * nY.A[0] + SJh0 * nY.A[1])) / amr)
    pr('a priori: |Y*| <= %.4g, |Y*\'| <= %.4g, |Y*\'\'| <= %.4g  (approximant sups %.4g, %.4g, %.4g)' % (float(nY.A[0]), float(nY.A[1]), float(nY.A[2]), float(nY.S[0]), float(nY.S[1]), float(nY.S[2])))
    nYm.TB, nYm.A = dict(nY.TB), dict(nY.A)
    # phi = h o h: transfer from refaudit (Ephi0, Ephi1, Ephi2); a priori sups from the correlation corr(h,h) (term lists, mode 'A')
    nphiap = Corr('phi_ap', phiap_, 2, nh, nh, {0: '', 1: 'g', 2: 'gf', 3: 'gff'})
    for m in range(4): nphi.A[m] = corr_eval(nh, nh, nphiap.seqs[m], -one, one, 'A')[0]
    nphi.TB = {0: E['Ephi0'], 1: E['Ephi1'], 2: E['Ephi2']}
    nsig.TB = dict(nphi.TB); nsig.A = dict(nphi.A); nsig.A[0] = U(nphi.A[0] + 1)
    # X = h + a p:  X* - X~ = (h*-h~) + a~(p*-p~) + (a*-a~) p*
    ahi = U(a + r.Ea)
    nX.TB = {0: U(E['Eh'] + ahi * E['Ep'] + E['Ea'] * np_.A[0]), 1: U(E['Eh1'] + ahi * E['Ep1'] + E['Ea'] * np_.A[1])}
    for m in range(3): nX.A[m] = U(nh.A[m] + ahi * np_.A[m])
    # zeta^ = W*p - S_h^T Y on (0,1.2]: transfer EzF, Ez1, Ez2 (ref2); a priori zeta'' from the same bounds as R'' and (S^T Y)''
    nz.TB = {0: E['EzF'], 1: E['Ez1'], 2: E['Ez2']}
    nz.A[2] = U(AR2 + 2 * (nY.A[0] * h2L1 + SJh1 * nY.A[0] + SJh0 * nY.A[1]))
    nz.A[1] = U(nz.S[1] + nz.TB[1] + XW * nz.A[2]); nz.A[0] = U(nz.S[0] + nz.TB[0] + XW * nz.A[1])
    nz.A[3] = arb('1e30')                                       # not used
    base = [nh, nW, np_, nY, nYm, nphi, nsig, nX, nz]
    # ------------------------------------------------------------------ derived nodes (nested first)
    nFh = Corr('Fh', Fh_, 2, nW, nh, {0: '', 1: 'g', 2: 'gg', 3: 'ggg'}).build()
    nSa = Corr('Shp_a', Shpa_, 2, nh, np_, {0: '', 1: 'f', 2: 'ff', 3: 'fff'}).build()
    nSb = Corr('Shp_b', Shpb_, 2, np_, nh, {0: '', 1: 'g', 2: 'gg', 3: 'ggg'}).build()
    nShp = Sum('Shp', Shp, 2, [nSa, nSb]).build()
    npop = Corr('pop', pope, 2, np_, np_, {0: '', 1: 'g', 2: 'gf', 3: 'gff'}).build()
    nSpa = Corr('SpY_a', SpYa_, 0, nYm, np_, {0: '', 1: 'g'}).build()
    nSpb = Corr('SpY_b', SpYb_, 0, nY, np_, {0: '', 1: 'g'}).build()
    nSpY = Sum('SpY', SpY_, 0, [nSpa, nSpb]).build()
    top = dict(Fp=(np_, nFh, {0: '', 1: 'g', 2: 'gg', 3: 'ggg'}), Yphi=(nphi, nY, {0: '', 1: 'f', 2: 'ff', 3: 'fff'}), Ysig=(nsig, nY, {0: '', 1: 'f', 2: 'ff', 3: 'fff'}),
               Wp=(nW, np_, {0: '', 1: 'f', 2: 'ff', 3: 'fff'}), AXY=(nX, nY, {0: '', 1: 'g', 2: 'gf', 3: 'gff'}), Gs=(nShp, nY, {0: '', 1: 'f', 2: 'ff', 3: 'fff'}),
               PP=(npop, nW, {0: '', 1: 'g', 2: 'gg', 3: 'ggg'}), Yp=(np_, nY, {0: '', 1: 'g', 2: 'gf', 3: 'gff'}), Ypop=(npop, nY, {0: '', 1: 'f', 2: 'ff', 3: 'fff'}))
    N = {}
    for k, (f_, g_, sq) in top.items(): N[k] = Corr(k, F[k], 2, f_, g_, sq).build()
    nested = [nFh, nSa, nSb, nShp, npop, nSpa, nSpb, nSpY]
    pr('nodes built (%.1fs)' % (time.time() - t0))
    for nd in base + nested + list(N.values()):
        pr('  %-6s ord %d  breaks %3d  TB %s  A %s  S %s  flat terms (true/all) %s' % (nd.name, nd.ord, nd.nb, ['%.2e' % float(nd.TB[m]) for m in sorted(nd.TB)],
           ['%.3g' % float(nd.A[m]) for m in sorted(nd.A) if m <= nd.ord + 1], ['%.3g' % float(v) for v in nd.S[:nd.ord + 2]], [nd.cnt[m] for m in sorted(nd.cnt)]))
    # ------------------------------------------------------------------ sites (every place where core adds a slack to an approximant quantity)
    T2 = arb('1e-12'); NORM = arb('1e-9')
    sites = []
    def site(name, where, bound, slack, nt, na, items=None, note='', base=None):
        sites.append(dict(name=name, where=where, bound=U(bound), slack=U(slack), n_true=nt, n_all=na, items=items or [], note=note, base=base))
    def rsite(name, where, nd, m, t0_, t1_, slack=T2, note=''):
        e, nt, na, it = corr_eval(nd.f, nd.g, nd.seqs[m], t0_, t1_, 'TB', keep=True)
        site(name, where, U(e + XW * (nd.A[m + 1] + nd.S[m + 1])), slack, nt, na, it, note)
    def ssite(name, where, nd, m, t0_, t1_, slack=T2, note=''):          # sum node (Shp): parts over the range
        e = arb(0); nt = na = 0; it = []
        for pt in nd.parts:
            e1, a1, b1, i1 = corr_eval(pt.f, pt.g, pt.seqs[m], t0_, t1_, 'TB', keep=True); e += e1; nt += a1; na += b1; it += i1
        site(name, where, U(e + XW * (nd.A[m + 1] + nd.S[m + 1])), slack, nt, na, it, note)
    rsite("Fp'' range |s|<=.16", 'onevar.py:57', N['Fp'], 2, -s16, s16)
    rsite("Yphi'' range |s|<=.16", 'onevar.py:58', N['Yphi'], 2, -s16, s16)
    rsite("Ysig'' range [0,.01] (Taylor part of the ratio)", 'onevar.py:80', N['Ysig'], 2, z0, s_a)
    rsite('Ysig values on [.01,.16] (ratio error T2/s_a^2)', 'onevar.py:72,80', N['Ysig'], 0, s_a, s16)
    for k, Lk in (('Wp', s16), ('AXY', s16), ('Yp', s16), ('Gs', s11), ('PP', s11), ('Ypop', s11)):
        rsite("%s'' one-sided range (0,%s]" % (k, float(Lk)), 'onevar.py:95', N[k], 2, z0, Lk)
        rsite("%s'' one-sided range [-%s,0)" % (k, float(Lk)), 'onevar.py:95', N[k], 2, -Lk, z0)
    e1, a1, b1, i1 = corr_eval(np_, nY, '', z0, z0, 'TB', keep=True); e2, a2, b2, i2 = corr_eval(npop, nY, '', z0, z0, 'TB', keep=True)
    site('<Y,p+pop> = Yp(0) + Ypop(0) (one T2 for the sum)', 'onevar.py:109',
         e1 + e2 + XW * (N['Yp'].A[1] + N['Yp'].S[1] + N['Ypop'].A[1] + N['Ypop'].S[1]), T2, a1 + a2, b1 + b2, i1 + i2)
    # base-function sites with T2 (core adds T2 on top of nothing / of its own base terms)
    site("h' range [b,b+.01] (Hc ratio, Taylor part)", 'onevar.py:82', E['Eh1'] + XW * (nh.A[2] + nh.S[2]), T2, 1, 1)
    site('Hc values on [.01,.16] (ratio error T2/s_a^2)', 'onevar.py:72,82', s17 * E['Eh'] + 2 * Eb * nh.A[0] + nh.nb * XW * 2 * nh.A[0], T2, 2, 2,
         note='Hc*(s)-Hc~(s) = int_{b~}^{b~+s}(h*-h~) + shifts of both limits (<= Eb each) + strips')
    site("p' range [b,b+.01] (Pc ratio, Taylor part)", 'onevar.py:84', E['Ep1'] + XW * (np_.A[2] + np_.S[2]), T2, 1, 1)
    site('Pc values on [.01,.16] (ratio error T2/s_a^2; p(b+) handled by the separate 2Ep/s_a)', 'onevar.py:72,84',
         s17 * E['Ep'] + 2 * Eb * np_.A[0] + np_.nb * XW * 2 * np_.A[0], T2, 2, 2)
    smin = fmpq(1, 50); cc = fmpq(1, 20); eN = (lam * arb(smin)).exp(); eC = (lam * arb(cc)).exp()
    gh = (E['Eh2'] + 2 * lam * E['Eh1'] + lam ** 2 * E['Eh'] + (Eb + XW) * (nh.A[3] + 2 * lam * nh.A[2] + lam ** 2 * nh.A[1] + nh.S[3] + 2 * lam * nh.S[2] + lam ** 2 * nh.S[1])) * eN / 2
    site("g_h''/2 near 0 (sup on [0,.02])", 'onevar.py:149', gh, T2, 3, 3, note='g_h\'\' = (h\'\'+2 lam h\'+lam^2 h)(b+s) e^{lam s}; shift of b and excursion included')
    gp = (E['Ep1'] + lam * E['Ep'] + (Eb + XW) * (np_.A[2] + lam * np_.A[1] + np_.S[2] + lam * np_.S[1])) * eN
    site("g_p' near 0 (sup on [0,.02])", 'onevar.py:149', gp, T2, 2, 2)
    site('gh2 on [.02,.16] (ratio (g_h - gh1 s)/s^2)', 'onevar.py:150', (E['Eh'] + (Eb + XW) * nh.A[1]) * eC / arb(smin) ** 2,
         2 * E['Eh'] / arb(smin) ** 2 + T2, 1, 1, note='core adds 2Eh/smin^2 + T2')
    site('gp1 on [.02,.16] (ratio (g_p - gp0)/s)', 'onevar.py:151', (E['Ep'] + (Eb + XW) * np_.A[1]) * eC / arb(smin),
         2 * E['Ep'] / arb(smin) + T2, 1, 1, note='core adds 2Ep/smin + T2')
    ssite("(S_h p)' range [b-.11,b]", 'onevar.py:164', nShp, 1, b - s11, b)
    site("zeta^' range [b-.11,b]", 'onevar.py:168', E['Ez1'] + XW * (nz.A[2] + nz.S[2]), arb('7.3e-25') + T2, 1, 1, note='core adds Ez1 = 7.3e-25 (hard-coded) + T2')
    # base ranges with their own constants + STRIP (onevar.py:86,157-161): check that STRIP covers the excursion
    site('max|Y| on [b,.2102] (EY + STRIP)', 'onevar.py:86', U(B['EY']) + XW * (nY.A[1] + nY.S[1]), U(B['EY']) + STRIP, 1, 1, note='[b,.2102] is inside [b,1], where |Y*-Y~| <= EY', base=U(B['EY']))
    site('min p on [b,.37], pmax (Ep + STRIP)', 'onevar.py:157,160', E['Ep'] + XW * (np_.A[1] + np_.S[1]), E['Ep'] + STRIP, 1, 1, base=E['Ep'])
    site('hmax = max(h + .0071 p) on [b,.2102] (Eh + apl Ep + STRIP)', 'onevar.py:159', E['Eh'] + arb('.0071') * E['Ep'] + XW * (nh.A[1] + nh.S[1] + np_.A[1] + np_.S[1]),
         E['Eh'] + arb('.006212') * E['Ep'] + STRIP, 2, 2, note='slack shown for the smaller apl', base=U(E['Eh'] + arb('.0071') * E['Ep']))
    site('W21 = max w on [b,.2102] (Ew + STRIP)', 'onevar.py:161', E['Ew'] + XW * (nW.A[1] + nW.S[1]), E['Ew'] + STRIP, 1, 1, base=E['Ew'])
    # ------------------------------------------------------------------ coupling.py (L2 norms + NORM_ADD; kink sizes + T2_)
    l0 = arb(fmpq(11, 200)); DELc = fmpq(55, 1000); Ilo, Ihi = b - DELc, one + DELc
    winv2 = ((lam * arb(DELc)).exp() - (-lam * (arb(Ihi) - ab)).exp()) / (lam * l0)      # int_I Lam^{-1}
    wdir2 = l0 * ((lam * (arb(Ihi) - ab)).exp() - (-lam * arb(DELc)).exp()) / lam        # int_I Lam
    winv = winv2.sqrt(); wdir = wdir2.sqrt()
    winvmax = 1 / (l0 * (lam * (arb(Ilo - fmpq(105, 1000)) - ab)).exp()).sqrt()          # sup over x in I and shifts (generous)
    wdirmax = (l0 * (lam * (arb(Ihi + fmpq(105, 1000)) - ab)).exp()).sqrt()
    def stripL2(nd, m, wmax): return U((nd.nb * XW).sqrt() * 2 * nd.A[m] * wmax)
    site('H*_ell: |Fh\'\'/sqrt(Lam) - sqrt(Lam) phi\'\'|_L2 (shifts)', 'coupling.py:100',
         nFh.TB[2] * winv + E['Ephi2'] * wdir + stripL2(nFh, 2, winvmax) + stripL2(nphi, 2, wdirmax), NORM, nFh.cnt[2][0] + 1, nFh.cnt[2][1] + 1)
    site("H*_A: |zeta^''/sqrt(Lam)|_L2 (shifts)", 'coupling.py:103', E['Ez2'] * winv + stripL2(nz, 2, winvmax), NORM, 1, 1)
    e_ = arb(0); nt = na = 0
    for pt in nShp.parts:
        e1, a1, b1, _ = corr_eval(pt.f, pt.g, pt.seqs[2], b, one, 'TB'); e_ += e1; nt += a1; na += b1
    site("H*_r: |sqrt(Lam) (S_h p)''|_L2 on (b,1) (shifts)", 'coupling.py:105', e_ * wdir + stripL2(nShp, 2, wdirmax), NORM, nt, na)
    site('P*: n_p + n_pop (2 NORM_ADD)', 'coupling.py:114', E['Ep'] * wdir + stripL2(np_, 0, wdirmax) + npop.TB[0] * wdir + stripL2(npop, 0, wdirmax), 2 * NORM,
         1 + npop.cnt[0][0], 1 + npop.cnt[0][1])
    site('Y*: n_Y + n_SpY (2 NORM_ADD)', 'coupling.py:114', E['EYa'] * winv + stripL2(nY, 0, winvmax) + nSpY.TB[0] * winv + stripL2(nSpY, 0, winvmax), 2 * NORM,
         1 + nSpY.cnt[0][0], 1 + nSpY.cnt[0][1])
    site("kink zeta1'(b+) (Ez1 + T2_)", 'coupling.py:128', E['Ez1'] + XW * (nz.A[2] + nz.S[2]), arb('7.3e-25') + T2, 1, 1, note='core adds Ez1 = 7.3e-25 (hard-coded) + T2_')
    ssite("kink (S_h p)'(b+) (T2_)", 'coupling.py:129', nShp, 1, b, b)
    ap_max = arb('.006212'); I2b = 6 * (E['Eh'] + ap_max * E['Ep']) * l0 * ((lam * (1 - ab)).exp() - 1) / lam + (nh.nb + np_.nb) * XW * 18 * l0 * (lam * (1 - ab)).exp()
    site('I2 corners: int_b^1 Lam max(h^2,(1/a1-h^)^2), h^ = h + al\' p (+1e-20)', 'coupling.py:150', I2b, arb('1e-20'), 2, 2,
         note='integrand Lipschitz in h^ with constant 2*3; |h^*-h^~| <= Eh + .006212 Ep off strips')
    # ------------------------------------------------------------------ consistency: spurious approximant jumps must be <= 2 TB (exact function smooth there)
    bad = []
    for nd in base + nested + list(N.values()):
        for r_ in range(nd.ord + 1):
            for x, Jm, Jmid in nd.J[r_]:
                if abs(Jmid) <= THR and not (Jm <= 2 * nd.TB[r_]): bad.append((nd.name, r_, LAB(x), float(Jm)))
    pr('check: every spurious approximant jump (|J| <= %.0e) is <= 2 TB of its order: %s %s' % (THR, not bad, bad[:5]))
    pr("note: core hard-codes Ez1 = 7.3e-25 (onevar.py:167, coupling.py:126); ycert's formula gives %s (upper end); the excess %.2e is absorbed by T2" % (
        E['Ez1'].str(6), float(E['Ez1'] - arb('7.3e-25'))))
    # ------------------------------------------------------------------ summary
    pr('--- sites (bound = itemised transfer bound incl. strips; slack = what core adds; margin = slack/bound, or (slack-E)/(bound-E) when core adds its own base constant E + STRIP)')
    worst = None; tot = arb(0); ntt = nta = 0
    for s_ in sites:
        if s_['base'] is not None: ratio = (s_['slack'] - s_['base']) / (s_['bound'] - s_['base'])      # allowance STRIP vs strip excursion
        else: ratio = s_['slack'] / s_['bound']
        s_['margin'] = float(ratio.mid())
        tot += s_['bound']; ntt += s_['n_true']; nta += s_['n_all']
        if worst is None or s_['margin'] < worst['margin']: worst = s_
        pr('  %-72s %-16s bound %.3e  slack %.1e  margin %.3e  terms true/all %d/%d' % (s_['name'], s_['where'], float(s_['bound']), float(s_['slack']), s_['margin'], s_['n_true'], s_['n_all']))
    # sites of onevar.py that use T2 itself: the largest bound among them
    t2s = [s_ for s_ in sites if abs(float(s_['slack']) - 1e-12) < 1e-20]
    maxT2 = max(t2s, key=lambda z: float(z['bound']))
    pr('max bound among the %d sites whose slack is exactly T2 = 1e-12: %.3e (%s) -> margin %.3e' % (len(t2s), float(maxT2['bound']), maxT2['name'], float(T2 / maxT2['bound'])))
    pr('smallest margin over all sites: %.3e (%s)' % (worst['margin'], worst['name']))
    pr('sum of all site bounds: %.3e ; flattened terms: %d with true breaks only, %d with every approximant break point' % (float(tot), ntt, nta))
    sumT2 = U(sum((s_['bound'] for s_ in t2s), arb(0)))
    pr('sum of the bounds of the %d T2 sites: %.3e' % (len(t2s), float(sumT2)))
    # counts per distinct (function, order) used by core (node full ranges; nested functions counted where core uses them directly)
    used = [(N[k], 2) for k in ('Fp', 'Yphi', 'Ysig', 'Wp', 'AXY', 'Gs', 'PP', 'Yp', 'Ypop')] + [(N['Ysig'], 0), (N['Yp'], 0), (N['Ypop'], 0), (nShp, 1), (nShp, 2), (nFh, 2), (npop, 0), (nSpY, 0)]
    cf_t = sum(nd.cnt[m][0] for nd, m in used); cf_a = sum(nd.cnt[m][1] for nd, m in used)
    pr('flattened terms per distinct derived (function, order) used by core (%d of them): %d true-break terms, %d with every approximant break point' % (len(used), cf_t, cf_a))
    pr('   ' + ', '.join('%s^(%d) %d/%d' % (nd.name, m, nd.cnt[m][0], nd.cnt[m][1]) for nd, m in used))
    # compact list of the TRUE-break terms of every site (the exact-side terms of core's lemma)
    pr('--- true-break terms per site (kind, jump factor at its exact break, evaluated factor, |jump|, bound); spurious terms summed')
    for s_ in sites:
        if not s_['items']: continue
        tr = [it for it in s_['items'] if it['kind'] == 'int' or it.get('true')]
        sp = [it for it in s_['items'] if it['kind'] != 'int' and not it.get('true')]
        pr('  %s:' % s_['name'])
        for it in tr:
            if it['kind'] == 'int': pr('     int  %s x %s   bound %.2e (flat %d/%d)' % (it['f'], it['g'], it['bound'], it['flat_true'], it['flat_all']))
            else: pr('     %s   %s at %s (|J| %.3g) x %s   bound %.2e (flat %d/%d)' % (it['kind'], it['jump'], it['loc'], abs(it['jump_mid']), it['value'], it['bound'], it['flat_true'], it['flat_all']))
        pr('     + %d spurious-break terms, total bound %.2e' % (len(sp), sum(it['bound'] for it in sp)))
    # core's own numbers, recomputed in arb from data/core/onevar.json
    OV = json.load(open(ROOT + '/data/core/onevar.json'))['transfer']
    Ms = arb(repr(OV['Mstar'])); Es = arb('5.0e-24'); l = arb('2.6')
    term1 = U(3 * Es * Ms ** 2 * l ** 2); b900 = U(900 * Es * Ms ** 2 * l ** 2); strip_core = U(arb('1e4') * Eb * Ms ** 3); strip_txt = U(arb('1e4') * Es * Ms ** 3)
    pr("core: M* = %s, E* = 5.0e-24, per-term 3E*M*^2l^2 = %.4e, 900E*M*^2l^2 = %.10e (onevar.json: %.10e)" % (OV['Mstar'], float(term1), float(b900), OV['bound']))
    pr('core strip term 1e4*Eb*M*^3 = %.3e (core-01 text says <= 4e-14, which is 1e4*E**M*^3 = %.3e)' % (float(strip_core), float(strip_txt)))
    pr('margins vs T2: T2/(900E*M*^2l^2) = %.1f ; T2/(900E*M*^2l^2 + 1e4 Eb M*^3) = %.1f ; T2/(2.56e-16 + 4e-14) = %.2f' % (
        float(T2 / b900), float(T2 / (b900 + strip_core)), float(T2 / (arb('2.56e-16') + arb('4e-14')))))
    pr('flattened count with every approximant break: %d terms -> N*3E*M*^2l^2 = %.3e (<= T2/10: %s); true-break count %d -> %.3e' % (
        nta, float(nta * term1), bool(nta * term1 <= T2 / 10), ntt, float(ntt * term1)))
    maxterm = 0.0; maxname = ''
    for s_ in sites:
        for it in s_['items']:
            if it['bound'] > maxterm: maxterm, maxname = it['bound'], '%s: %s' % (s_['name'], it.get('jump', it.get('f')))
    for nd in nested + list(N.values()):
        for m, its in nd.items.items():
            for it in its:
                if it['bound'] > maxterm: maxterm, maxname = it['bound'], '%s^(%d): %s' % (nd.name, m, it.get('jump', it.get('f')))
    pr('largest single (unflattened) term bound: %.3e (%s) vs core per-term bound %.3e' % (maxterm, maxname, float(term1)))
    # ------------------------------------------------------------------ output
    def nd_json(nd):
        return dict(name=nd.name, ord=nd.ord, breaks=nd.nb, TB={m: float(v) for m, v in nd.TB.items()}, A={m: float(v) for m, v in nd.A.items() if m <= nd.ord + 1},
                    S=[float(v) for v in nd.S], L1=[float(v) for v in nd.N1], flat_terms={m: list(v) for m, v in nd.cnt.items()},
                    true_jumps={r_: [(LAB(x), Jmid) for x, Jm, Jmid in nd.J[r_] if abs(Jmid) > THR] for r_ in range(nd.ord + 1)},
                    max_spurious_jump={r_: max([float(Jm) for x, Jm, Jmid in nd.J[r_] if abs(Jmid) <= THR] + [0.0]) for r_ in range(nd.ord + 1)},
                    items={m: its for m, its in nd.items.items()})
    res = dict(README='coreT4 itemised transfer lemma ([coreT4-01]). bound/slack/margin per site; terms per site and per nested node.',
               constants={k: float(v) for k, v in E.items()}, DEL=float(DEL), THR=THR,
               base=[nd_json(nd) for nd in base], nested=[nd_json(nd) for nd in nested], top=[nd_json(nd) for nd in N.values()],
               sites=[dict(name=s_['name'], where=s_['where'], bound=float(s_['bound']), slack=float(s_['slack']), margin=s_['margin'], n_true=s_['n_true'],
                           n_all=s_['n_all'], note=s_['note'], base=(float(s_['base']) if s_['base'] is not None else None), items=s_['items']) for s_ in sites],
               summary=dict(sum_site_bounds=float(tot), max_T2_site=dict(name=maxT2['name'], bound=float(maxT2['bound']), margin=float(T2 / maxT2['bound'])),
                            worst_site=dict(name=worst['name'], margin=worst['margin']), flat_true=ntt, flat_all=nta,
                            core_term=float(term1), core_bound=float(b900), core_bound_json=OV['bound'], core_strip_Eb=float(strip_core), core_strip_text_Estar=float(strip_txt),
                            margin_core_terms=float(T2 / b900), margin_core_terms_strip=float(T2 / (b900 + strip_core)), margin_core_text=float(T2 / (arb('2.56e-16') + arb('4e-14'))),
                            N_all_times_term=float(nta * term1), largest_item=maxterm, largest_item_name=maxname, sum_T2_sites=float(sumT2),
                            per_function_true=cf_t, per_function_all=cf_a, spurious_check_ok=not bad, Ez1_certified=float(E['Ez1'])),
               time=time.time() - t0, log=log)
    json.dump(res, open(OUTD + 'transfer_items.json', 'w'), indent=1)
    pr('done (%.1fs) -> data/coreT4/transfer_items.json' % (time.time() - t0))
    return res

if __name__ == '__main__':
    run()
