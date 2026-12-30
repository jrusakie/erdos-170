# Erdos Problem 170, certificate package.  Piece coreT4: Section 10 and Appendix I; verify.py group(s): assembly, transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""coreT4/second_estimate.py -- second, cruder estimate of the transfer errors of the second derivatives (Certificate cert:cluster-transfer, last sentence).

For the nine correlations D(t) = int f(x) g(x+t) dx whose second derivatives are used by core/onevar.py, max_{m<=2} |D*^(m) - D~^(m)| is bounded without
the itemisation of transfer_items.py (which is not imported):
  * a-priori sups of the exact functions from the differentiated equations, sups and L1 norms of the approximants by Horner evaluation on 64 sub-balls per piece;
  * the derivative of a correlation as a list of terms: integral terms and jump terms; ALL break points count, there is no activity test;
  * the bookkeeping of the terms is checked on the approximants: at random rational t the sum of the terms equals the derivative (item 2 below).
      |p'| <= (|h'| + 2|h'|_1 |p| + |p|/a)/a                       (a p' = -h' + int h'(x)p(x+t) - int p(x)h'(x+t) + p(1-t)/a)
      |p''| <= (|h''| + |h'|_1|p'| + S[p]|h'| + |p|_1|h''| + S[h']|p| + |p'|/a)/a
      |(S_h^T f)'| <= 3|f|/a ;  |(S_h^T f)''| <= 2|f||h''|_1 + h'(b+)|f| + 2|f'|/a
      (W*p)' = p*W' + w(b)[p(x-b) - p(x+b)],  (W*p)'' = p*W'' + sum_c [W']_c p(x-c) + w(b)[p'(x-b) - p'(x+b)]
      a Y = R - S^T Y on [b,1.2], R = W + W*p
Ball arithmetic.  Output: data/coreT4/second_estimate.json; log on stdout."""
import sys, json, random
sys.dont_write_bytecode = True
sys.path.insert(0, 'code/core')
from common import Core, corr, restrict_to, arb, fmpq, U, L       # the approximants under study
def A(x): return arb(x)
def up(x): return arb(x).upper()


NSUB = 64
def zrange(F, i, lo, hi):
    z0 = A(-1) if (lo is None or F.P[i] >= lo) else A((lo - F.c[i]) / F.r[i])
    z1 = A(1) if (hi is None or F.P[i + 1] <= hi) else A((hi - F.c[i]) / F.r[i])
    return z0, z1
def pieces_in(F, lo, hi):
    return [i for i in range(len(F.f)) if not ((lo is not None and F.P[i + 1] <= lo) or (hi is not None and F.P[i] >= hi))]
def sup_abs(F, lo=None, hi=None):
    m = A(0)
    for i in pieces_in(F, lo, hi):
        z0, z1 = zrange(F, i, lo, hi); q = F.f[i]
        for k in range(NSUB):
            a = z0 + (z1 - z0) * k / NSUB; b = z0 + (z1 - z0) * (k + 1) / NSUB
            ball = A((a + b) / 2).mid() + arb(0, 1) * up((b - a) / 2 * (1 + 1e-12)) + arb(0, 1) * 1e-40
            m = m.max(abs(q(ball)))
    return up(m)
def l1(F, lo=None, hi=None):
    t = A(0)
    for i in pieces_in(F, lo, hi):
        z0, z1 = zrange(F, i, lo, hi); q = F.f[i]
        for k in range(NSUB):
            a = z0 + (z1 - z0) * k / NSUB; b = z0 + (z1 - z0) * (k + 1) / NSUB
            ball = A((a + b) / 2).mid() + arb(0, 1) * up((b - a) / 2 * (1 + 1e-12)) + arb(0, 1) * 1e-40
            t += abs(q(ball)).upper() * (b - a) * A(F.r[i])
    return up(t)
def breaks(F):
    """(x, jump) at every break point, the two support ends included (F = 0 outside)"""
    out = []
    for i, x in enumerate(F.P):
        left = F.f[i - 1](A(1)) if i > 0 else A(0); right = F.f[i](A(-1)) if i < len(F.f) else A(0)
        out.append((x, right - left))
    return out

c = Core(verbose=False); r, B = c.r, c.B; a, b, one = c.a, c.b, c.one; ab = arb(b); z0 = fmpq(0); Eb = up(r.Eb); DEL = up(40 * Eb); XW = up(2 * DEL); am = L(a - r.Ea)
E = dict(Eh=up(r.Eh), Eh1=up(r.Eh1), Eh2=up(r.Eh2), Ew1=up(r.Ew1), Ew2=up(r.Ew2), EW1=up(r.EW1), EW2=up(r.EW2), Ep=up(r.Ep), EYa=up(B['EYa']))
E['EW1m'] = up(E['Ew1'].max(E['EW1'])); E['EW2m'] = up(E['Ew2'].max(E['EW2']))
h, p, Ye, We = c.h, c.p, c.Ye, c.We
tab = json.load(open('data/refaudit/table.json'))['table']
wb, hpb = A(tab['w(b+)']['hi']), A(tab["h'(b+)"]['hi'])
# ---------------------------------------------------------------- 1. a-priori sups of the exact functions
hd, hdd = h.der(), h.der().der()
S = {}
S['h0'], S['h1'], S['h2'] = sup_abs(h), sup_abs(hd), sup_abs(hdd)
S['p0'], S['p1'], S['p2'] = sup_abs(p), sup_abs(p.der()), sup_abs(p.der().der())
S['Y0'], S['Y1'], S['Y2'] = sup_abs(Ye), sup_abs(Ye.der()), sup_abs(Ye.der().der())
# W on the range needed: arguments x - y with x in (0,1.2], y in [b,1] ([-1, 1.04]) and W itself on [b, 1.2] (in R = W + W*p): use [-1.2, 1.2]
Wlo, Whi = fmpq(-6, 5), fmpq(6, 5)
S['W1'], S['W2'] = sup_abs(We.der(), Wlo, Whi), sup_abs(We.der().der(), Wlo, Whi)
pL1 = up(l1(p) + E['Ep'] * (1 - ab) + 1e-25)                         # |p*|_1 (strips: <= #breaks * XW * sup, absorbed in 1e-25)
hdL1 = up(1 / am + 1e-25)                                           # |h*'|_1 = int h*' = 1/a* (h nondecreasing; [ref2-01] 1.3: TV(h~) = 1/a~)
hddL1 = up(l1(hdd) + E['Eh2'] + 1e-25)                              # |h*''|_1 on [b,1]
# sums of jumps of the exact functions (true breaks): approximant jumps + 2(TB + XW*(next sup)) per break (generous: all breaks)
def sumjumps(F, TB, nextsup):
    return up(sum((abs(j) for _, j in breaks(F)), A(0)) + len(F.P) * 2 * (TB + XW * nextsup))
SJp0 = sumjumps(p, E['Ep'], 1e3)                                     # [p] at b and 1 (and the spurious ones)
SJh1 = sumjumps(hd, E['Eh1'], 1e3)                                   # [h'] at b
SJW1 = up(sum((abs(j) for x, j in breaks(We.der()) if Wlo - fmpq(1, 100) <= x <= Whi + fmpq(1, 100)), A(0)) + len(We.P) * 2 * (E['EW1m'] + XW * 1e3))
# strip excursion allowances: inside a strip the exact derivative of order m moves by <= width * (sup of order m+1); generous next-order sups
exc = lambda nxt: up(XW * nxt)
Ah0 = up(S['h0'] + E['Eh'] + exc(1e3)); Ah1 = up(S['h1'] + E['Eh1'] + exc(1e3)); Ah2 = up(S['h2'] + E['Eh2'] + exc(A('38.6')))
AW1 = up(S['W1'] + E['EW1m'] + exc(1e3)); AW2 = up(S['W2'] + E['EW2m'] + exc(A('59.8')))
Ap0 = up(S['p0'] + E['Ep'] + exc(1e3))
Ap1 = up((Ah1 + 2 * hdL1 * Ap0 + Ap0 / am) / am)
Ap2 = up((Ah2 + hdL1 * Ap1 + SJp0 * Ah1 + pL1 * Ah2 + SJh1 * Ap0 + Ap1 / am) / am)
AY0 = up(S['Y0'] + E['EYa'] + exc(1e4))
AR1 = up(AW1 * (1 + pL1) + 2 * wb * Ap0)                             # |R'| = |W' + (W*p)'|
AY1 = up((AR1 + 3 * AY0 / am) / am)
AWp2 = up(pL1 * AW2 + SJW1 * Ap0 + 2 * wb * Ap1)                     # |(W*p)''|
AST2 = up(2 * AY0 * hddL1 + hpb * AY0 + 2 * AY1 / am)                # |(S_h^T Y)''|
Az2 = up(AWp2 + AST2)                                                # |zeta''|
AY2 = up((AW2 + AWp2 + AST2) / am)                                   # |Y''| = |R'' - (S^T Y)''|/a
apri = dict(Ap0=Ap0, Ap1=Ap1, Ap2=Ap2, AY0=AY0, AY1=AY1, AY2=AY2, Az2=Az2, Ah1=Ah1, Ah2=Ah2, AW1=AW1, AW2=AW2, pL1=pL1, hddL1=hddL1, SJp0=SJp0, SJh1=SJh1, SJW1=SJW1)
print('1. a-priori sups of the exact functions: ' + ', '.join('%s %.5g' % (k, float(v)) for k, v in apri.items()), flush=True)

# ---------------------------------------------------------------- 2. derivatives of correlations as lists of terms
def S1(F):                                       # sup |F|: sub-ball Horner
    m = arb(0)
    for q in F.f:
        for k in range(48): m = m.max(abs(q((arb(-1) + 2 * arb(k) / 48).union(arb(-1) + 2 * arb(k + 1) / 48))))
    return U(m)
s16, s17, s11, s12 = fmpq(4, 25), fmpq(17, 100), fmpq(11, 100), fmpq(3, 25)
h, p, Ye, We, phie, sig, X, Shp, pope, zF = c.h, c.p, c.Ye, c.We, c.phie, c.sig, c.X, c.Shp, c.pope, c.zF
Fh = corr(We, h, fmpq(-1, 50), fmpq(6, 5)); Ym = Ye.reflect()
Sa, Sb = corr(h, p, z0, one), corr(p, h, z0, one); SpA, SpB = corr(Ym, p, fmpq(-1, 5), fmpq(13, 10)), corr(Ye, p, fmpq(-1, 5), fmpq(13, 10))
F = dict(Fp=(p, Fh, s17), Yphi=(phie, Ye, s17), Ysig=(sig, Ye, s17), Wp=(We, p, s17), AXY=(X, Ye, s17), Gs=(Shp, Ye, s12), PP=(pope, We, s12), Yp=(p, Ye, s17), Ypop=(pope, Ye, s12))
D = {k: corr(f, g, z0 if k == 'Ysig' else -s, s) for k, (f, g, s) in F.items()}

def terms(seq):                                  # list of (sign, kind, i, j); kind 'I': int f^(i) g^(j);  'G': sum [g^(i)]_y f^(j)(y-t);  'F': sum [f^(i)]_x g^(j)(x+t)
    T = [(1, 'I', 0, 0)]
    for ch in seq:
        N = []
        for s, k, i, j in T:
            if k == 'I' and ch == 'g': N += [(s, 'I', i, j + 1), (s, 'G', j, i)]        # d/dt int f(x) g(x+t) dx = int f g' + sum_y [g]_y f(y-t)
            elif k == 'I': N += [(-s, 'I', i + 1, j), (-s, 'F', i, j)]                  # = int f(y-t) g(y) dy : - int f' g - sum_x [f]_x g(x+t)
            elif k == 'G': N.append((-s, 'G', i, j + 1))
            else: N.append((s, 'F', i, j + 1))
        T = N
    return T
def ders(G, n):
    out = [G]
    for _ in range(n): out.append(out[-1].der())
    return out
def jumps(G):
    n = len(G.f); return [(x, (G.f[i](arb(-1)) if i < n else arb(0)) - (G.f[i - 1](arb(1)) if i > 0 else arb(0))) for i, x in enumerate(G.P)]
def val(G, x):
    if x <= G.P[0] or x >= G.P[-1]: return arb(0)
    i = G.piece(x); return G.f[i](arb((x - G.c[i]) / G.r[i]))
REP = dict(Fp='gg', Yphi='ff', Ysig='ff', Wp='ff', AXY='gf', Gs='ff', PP='gg', Yp='gf', Ypop='ff')
NEST = dict(Fh=(We, h, Fh, 'gg'), Sa=(h, p, Sa, 'ff'), Sb=(p, h, Sb, 'gg'), pop=(p, p, pope, 'gf'))
rnd = random.Random(170); C4 = {}
def check(nm, f, g, DD, rep):
    fd, gd, Dd = ders(f, 2), ders(g, 2), ders(DD, 2); jf, jg = [jumps(q) for q in fd], [jumps(q) for q in gd]; w_ = arb(0)
    for m in (1, 2):
        for _ in range(4):
            t = DD.P[0] + (DD.P[-1] - DD.P[0]) * fmpq(rnd.randrange(1, 10 ** 6), 10 ** 6 + 3); tot = arb(0)
            for s, k, i, j in terms(rep[:m]):
                if k == 'I': v = corr(fd[i], gd[j], t, t + fmpq(1, 10 ** 9)).at(t)
                elif k == 'G': v = sum((J * val(fd[j], y - t) for y, J in jg[i]), arb(0))
                else: v = sum((J * val(gd[j], x + t) for x, J in jf[i]), arb(0))
                tot += s * v
            w_ = w_.max(abs(tot - val(Dd[m], t)))
    return float(U(w_))
for nm, (f, g, _) in F.items(): C4[nm] = check(nm, f, g, D[nm], REP[nm])
for nm, (f, g, DD, rep) in NEST.items(): C4[nm] = check(nm, f, g, DD, rep)
C4w = max(C4.values()); print('2. sum of the terms = derivative on the approximants, m = 1, 2, 4 random t for each of %d correlations: largest difference %.1e' % (len(C4), C4w), flush=True); assert C4w < 1e-20

# ---------------------------------------------------------------- 3. bounds: every break point, no activity test
class N_:                                         # E[m]: |F*^(m) - F~^(m)| off strips; A[m]: sup |F*^(m)|; nb, len, SJ[m] = sum of approximant |jumps|
    def __init__(s, G, E, A_):
        s.G = G; s.nb = len(G.P); s.len = arb(G.P[-1] - G.P[0]); s.E = [arb(x) for x in E]; s.A = [arb(x) for x in A_]
        s.SJ = [U(sum((abs(J) for _, J in jumps(q)), arb(0))) for q in ders(G, len(E) - 1)]
        s.S = [S1(q) for q in ders(G, len(E))]
    def dJ(s, m): return 2 * s.nb * (s.E[m] + XW * (s.A[m + 1] + s.S[m + 1]))
def bnd(f, g, seq):
    e = arb(0); A_ = arb(0); ln = f.len.min(g.len)
    for _, k, i, j in terms(seq):
        if k == 'I':
            A_ += ln * f.A[i] * g.A[j]
            e += ln * (f.E[i] * g.A[j] + (f.A[i] + f.E[i]) * g.E[j]) + (f.nb + g.nb) * XW * 4 * (f.A[i] + f.S[i]) * (g.A[j] + g.S[j])
        else:
            ph, ps = (g, f) if k == 'G' else (f, g)
            A_ += (ph.SJ[i] + ph.dJ(i)) * ps.A[j]
            e += ph.dJ(i) * ps.A[j] + ph.SJ[i] * (ps.E[j] + DEL * (ps.A[j + 1] + ps.S[j + 1]))
    return U(e), U(A_)
E_ = {k: U(getattr(r, k)) for k in 'Ea Eh Eh1 Eh2 Ep Ep1 Ephi1 Ephi2'.split()}; EWm, EW1m, EW2m = B['EWm'], B['EW1m'], B['EW2m']; EYa, EY1 = B['EYa'], B['EY1']; ST = arb('1e-26')
f_ = lambda *k: [arb(apri[x]) for x in k]; big = arb(1 + 1e-12)
Ah0 = arb(1.6); nh = N_(h, (E_['Eh'], E_['Eh1'], E_['Eh2']), [Ah0] + f_('Ah1', 'Ah2') + [arb('38.7')])
nW = N_(We, (EWm, EW1m, EW2m), [arb(1.31)] + f_('AW1', 'AW2') + [arb('59.9')]); np_ = N_(p, (E_['Ep'], E_['Ep1']), f_('Ap0', 'Ap1', 'Ap2')); nY = N_(Ye, (EYa, EY1), f_('AY0', 'AY1', 'AY2'))
nYm = N_(Ym, (EYa, EY1), f_('AY0', 'AY1', 'AY2'))
Aphi = [bnd(nh, nh, 'gff'[:m] if m != 1 else 'g')[1] for m in range(4)]; Ephi = (2 * r.Hm * E_['Eh'] + ST, E_['Ephi1'], E_['Ephi2'])
nphi = N_(phie, Ephi, Aphi); nsig = N_(sig, Ephi, [Aphi[0] + 1] + Aphi[1:]); ahi = a + r.Ea
nX = N_(X, [E_['Eh'] + ahi * E_['Ep'] + E_['Ea'] * np_.A[0], E_['Eh1'] + ahi * E_['Ep1'] + E_['Ea'] * np_.A[1]], [nh.A[m] + ahi * np_.A[m] for m in range(3)])
def bA(f, g, seq):                                # a-priori sup of |D*^(len(seq))| by products of a-priori sups
    A_ = arb(0); ln = f.len.min(g.len)
    for _, k, i, j in terms(seq):
        if k == 'I': A_ += ln * f.A[i] * g.A[j]
        else:
            ph, ps = (g, f) if k == 'G' else (f, g); A_ += (ph.SJ[i] + ph.dJ(i)) * ps.A[j]
    return U(A_)
def nest(G, f, g, rep3):
    es = [bnd(f, g, rep3[:m]) for m in range(3)]; return N_(G, [x[0] for x in es], [x[1] for x in es] + [bA(f, g, rep3)])
nFh = nest(Fh, nW, nh, 'ggg'); nSa = nest(Sa, nh, np_, 'fff'); nSb = nest(Sb, np_, nh, 'ggg'); npop = nest(pope, np_, np_, 'gff')
nShp = N_(Shp, [x + y for x, y in zip(nSa.E, nSb.E)], [x + y for x, y in zip(nSa.A, nSb.A)])
P = dict(Fp=(np_, nFh), Yphi=(nphi, nY), Ysig=(nsig, nY), Wp=(nW, np_), AXY=(nX, nY), Gs=(nShp, nY), PP=(npop, nW), Yp=(np_, nY), Ypop=(npop, nY))
sites = {}
for k, (f, g) in P.items():
    A3 = bA(f, g, REP[k] + REP[k][-1]) + S1(ders(D[k], 3)[3]); e2 = arb(0)
    for m in range(3): e2 = e2.max(bnd(f, g, REP[k][:m])[0])
    sites[k] = U(e2 + XW * A3)                    # + transfer of the range over the strips of t
    print('3. %-5s max over m <= 2 of |D*^(m) - D~^(m)| <= %s' % (k, sites[k].str(5)), flush=True)
worst = sites['Fp']
for v in sites.values(): worst = worst.max(v)
print('largest: %s ; allowance 1e-12 ; quotient >= %s' % (worst.str(5), L(arb('1e-12') / worst).str(4))); assert bool(worst < arb('1e-12'))
json.dump(dict(README='bounds of max_{m<=2} |D*^(m) - D~^(m)|, balls as text', sites={k: v.str(12) for k, v in sites.items()}, worst=worst.str(12), term_identity=C4w), open('data/coreT4/second_estimate.json', 'w'), indent=1)
