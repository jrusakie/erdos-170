# Erdos Problem 170, certificate package.  Piece loose5: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""loose5/breaks.py -- item (2): the true break points of the exact functions h, W (w), phi, p, Y, W*p, zeta^ (and of core's derived correlations),
order by order, from the defining equations, and their exact comparison with the partitions of the stored approximants.  Note [loose5-01], part 2.

Labels.  A point is written m + k b + e (6/5) with integers (m,k,e); b* for the exact functions, the exact rational b~ for the approximants.
Rule (Lemma B1): if u = f*g then a jump of u^(j) at z needs jumps of f^(i) at x and g^(l) at y with i + l = j - 1, x + y = z, and
    [u^(j)]_z = sum_{x+y=z, i+l=j-1} [f^(i)]_x [g^(l)]_y.
The sets S_j(f) below are SUPERSETS of {x : f^(j) jumps at x} (label algebra, no numerics except the strict comparisons with the ends of the
range, decided in ball arithmetic with b* in [b~-Eb, b~+Eb]).
Checks: (i) every label of S_j(f), j <= J_f, inside the range where f is used, is EXACTLY (as a rational, b replaced by b~) a partition point of f~;
(ii) |k| Eb <= DEL = 40 Eb (coreT4), and the value of max|k|;  (iii) control: the jump formula, fed with the one-sided values at b only, reproduces
the jumps of the approximants at every label, and at every other partition point the jump of the approximant is negligible.
Writes data/loose5/breaks.json (and stdout -> breaks.log)."""
import sys, json, time
sys.dont_write_bytecode = True
ROOT = '.'
sys.path.insert(0, ROOT + '/code/ref2')
from ycert import *
OUTL = ROOT + '/data/loose5/'
B_, ONE, CUTY = (0, 1, 0), (1, 0, 0), (0, 0, 1)
def neg(x): return tuple(-c for c in x)
def plus(x, y): return tuple(c + d for c, d in zip(x, y))
def minus(x, y): return tuple(c - d for c, d in zip(x, y))
def name(x):
    m, k, e = x; s_ = ''
    if m or (k == 0 and e == 0): s_ += '%d' % m
    if k: s_ += ('%+d' % k if s_ else '%d' % k).replace('+1', '+').replace('-1', '-') + 'b' if abs(k) == 1 and s_ else (('b' if k == 1 else '-b') if abs(k) == 1 else (('%+d' % k if s_ else '%d' % k) + 'b'))
    if e: s_ += ('%+d' % e if s_ else '%d' % e) + '*1.2'
    return s_

class Alg:
    """label algebra with b* in [b~-Eb, b~+Eb]"""
    def __init__(s, bq, Eb, J): s.bq, s.Eb, s.J = bq, Eb, J; s.bs = ball(arb(bq), Eb)
    def val(s, x): return arb(x[0]) + x[1] * s.bs + arb(fmpq(6 * x[2], 5))
    def rat(s, x): return fmpq(x[0]) + x[1] * s.bq + fmpq(6 * x[2], 5)
    def lt(s, x, y):
        """x < y for the exact points; equal labels -> False; undecided -> error"""
        if x == y: return False
        d = s.val(y) - s.val(x)
        if bool(d > 0): return True
        if bool(d < 0): return False
        raise ArithmeticError('undecided comparison %s %s' % (x, y))
    def inside(s, S, lo, hi): return {x for x in S if s.lt(lo, x) and s.lt(x, hi)}

def conv(Sf, Sg, j):       # labels where (f*g)^(j) may jump
    return {plus(x, y) for i in range(j) for x in Sf[i] for y in Sg[j - 1 - i]}
def refl(S): return [{neg(x) for x in A} for A in S]
def corrS(Sf, Sg, j):      # corr(f,g)(t) = int f(x) g(x+t) dx = (f^- * g)(t)
    return conv(refl(Sf), Sg, j)

def sets(al, J, X=(2, 0, 0)):
    """S[f][j], j = 0..J.  X: right end of the W-range (W on (-X, X)); W beyond X does not matter for x < X (note, B3)."""
    z0, mX = (0, 0, 0), neg(X)
    h = [{ONE}]
    for j in range(1, J + 1): h.append({B_} | al.inside(corrS(h, h, j), B_, ONE))
    phi = [set()] + [corrS(h, h, j) for j in range(1, J + 1)]
    W = [{B_, neg(B_)}]
    for j in range(1, J + 1):
        A = al.inside(conv(h, W, j), B_, X); W.append({B_, neg(B_)} | A | {neg(x) for x in A})
    p = [{B_, ONE}]
    for j in range(1, J + 1): p.append({B_} | al.inside(h[j] | corrS(h, p, j) | corrS(p, h, j), B_, ONE))
    Wp = [set()] + [conv(W, p, j) for j in range(1, J + 1)]                       # used on [-1.2, 1.2] only
    Y = [{B_, CUTY}]
    for j in range(1, J + 1): Y.append({B_, CUTY} | al.inside(W[j] | Wp[j] | conv(h, Y, j) | corrS(Y, h, j), B_, CUTY))
    zeta = [set()] + [al.inside(Wp[j] | conv(h, Y, j) | corrS(Y, h, j), z0, CUTY) for j in range(1, J + 1)]
    return dict(h=h, phi=phi, W=W, p=p, Wp=Wp, Y=Y, zeta=zeta)

def der_k(F, k):
    for _ in range(k): F = F.der()
    return F
def jump_at(G, x):
    """jump of the PW G (0 outside its support) at the exact rational x"""
    if x not in set(G.P): return None
    i = G.P.index(x); l = G.f[i - 1](arb(1)) if i > 0 else arb(0); r = G.f[i](arb(-1)) if i < len(G.f) else arb(0)
    return r - l

def main():
    t0 = time.time(); out = {}; log = lambda *z: print(*z, flush=True)
    r = Ref(verbose=False); B = ybuild(r); bq = r.bq; Eb = U(r.R['Berr']); Ea = U(r.R['Aerr']); a = r.a; ab = arb(bq); one = fmpq(1); z0 = fmpq(0)
    J = 5; al = Alg(bq, Eb, J); S = sets(al, J)
    log('b~ = %s ; Eb = %s (|b*-b~| <= Eb, refaudit certify, exact upper end)' % (ab.str(35), Eb.str(6)))
    # ------------------------------------------------------------------ approximants
    cut = min(q for q in r.Wfull.P if q >= fmpq(13, 10)); Wc = restrict_to(r.Wfull, bq, cut); We = even(Wc); h, p, Ye = r.h, r.p, B['Ye']
    ph = corr(h, h, z0, one); phie = PW(ph.reflect().P[:-1] + ph.P, ph.reflect().f + ph.f)
    X2 = fmpq(6, 5); WpF = corr(We, p, z0, X2); Sh = add(corr(Ye.reflect(), h, z0, X2), corr(Ye, h, z0, X2), 1)
    zF = add(WpF, Sh, -1, clip(merge(WpF.P, Sh.P), z0, X2))
    log('W~ cut at %s = 1+2b~: %s' % (arb(cut).str(12), cut == one + 2 * bq))
    # range where each approximant represents the exact function (label ends), approximant, orders used by core / fix3g / fix3s / xfer4 (value, first, second
    # derivative) + the order of the a-priori Lipschitz constant (third derivative)
    cW = (1, 2, 0)
    FUN = dict(h=(h, z0, None, [B_, ONE]), phi=(phie, None, None, None), W=(We, None, None, None), p=(p, None, None, [B_, ONE]), Y=(Ye, None, None, [B_, CUTY]), zeta=(zF, None, None, None))
    rng_ = dict(h=((0, 0, 0), (2, 0, 0)), phi=(neg(ONE), ONE), W=(neg(cW), cW), p=((0, 0, 0), (2, 0, 0)), Y=((0, 0, 0), (2, 0, 0)), zeta=((0, 0, 0), CUTY))
    Jf = dict(h=5, phi=5, W=4, p=4, Y=3, zeta=3)
    res = {}
    for f, (F, *_r) in FUN.items():
        P = set(F.P); lo_, hi_ = rng_[f]; rows = []
        for j in range(Jf[f] + 1):
            T = sorted(al.inside(S[f][j], lo_, hi_), key=lambda x: float(al.val(x)))
            miss = [x for x in T if al.rat(x) not in P]
            rows.append(dict(order=j, labels=[name(x) for x in T], max_k=max([abs(x[1]) for x in T] + [0]), missing=[name(x) for x in miss]))
            log('  %-5s order %d: S_j = {%s}   max|k| = %d   all in the partition of the approximant: %s' % (f, j, ', '.join(name(x) for x in T), rows[-1]['max_k'], not miss or miss))
            if j <= 3: assert not miss, (f, j, miss)
        # partition points of the approximant are lattice points with the stated labels
        lab = {}
        for q in F.P:
            for m in range(-12, 13):
                k = (q - m) / bq
                if k.q == 1 and abs(int(k.p)) <= 80: lab[q] = (m, int(k.p)); break
        res[f] = dict(rows=rows, partition=len(F.P), nonlattice=[float(arb(q)) for q in F.P if q not in lab], max_k_partition=max(abs(v[1]) for v in lab.values()))
        log('        partition of %s~: %d points, max|k| = %d, points not of the form m+kb~: %s' % (f, len(F.P), res[f]['max_k_partition'], res[f]['nonlattice']))
        # separation of the true breaks (orders <= 3) inside the range, ends included
        T = sorted(set().union(*[al.inside(S[f][j], lo_, hi_) for j in range(4)]), key=lambda x: float(al.val(x)))
        sep = min(float(L(al.val(y) - al.val(x))) for x, y in zip(T[:-1], T[1:])); res[f]['min_separation'] = sep
        log('        true breaks of order <= 3: %s ; min separation %.6f' % (', '.join(name(x) for x in T), sep))
    kmax = max(row['max_k'] for f in res for row in res[f]['rows'] if row['order'] <= 3)
    shift = U(kmax * Eb); DEL = U(40 * Eb)
    log('orders <= 3 (value, two derivatives, Lipschitz order): max|k| = %d, hence |true break - partition point| <= %d Eb <= %s ; DEL = 40 Eb = %s' % (kmax, kmax, shift.str(4, radius=False), DEL.str(4, radius=False)))
    assert kmax * Eb <= DEL and kmax <= 8
    out['kmax_orders_le_3'] = kmax; out['shift'] = shift.str(5, radius=False); out['DEL'] = DEL.str(5, radius=False)
    # ------------------------------------------------------------------ derived correlations of core (nested): label sets and max|k| up to order 3
    pp = [set()] + [corrS(S['p'], S['p'], j) for j in range(1, 4)]
    Shp = [set()] + [corrS(S['h'], S['p'], j) | corrS(S['p'], S['h'], j) for j in range(1, 4)]
    Fh = [set()] + [conv(S['W'], S['h'], j) for j in range(1, 4)]
    X_ = [S['h'][j] | S['p'][j] for j in range(4)]
    phi3, Y3, p3, W3 = S['phi'][:4], S['Y'][:4], S['p'][:4], S['W'][:4]
    der = dict(Fh=Fh, Shp=Shp, pop=pp, Fp=[set()] + [corrS(p3, Fh, j) for j in range(1, 4)], Yphi=[set()] + [corrS(phi3, Y3, j) for j in range(1, 4)],
               Wp=S['Wp'][:4], AXY=[set()] + [corrS(X_, Y3, j) for j in range(1, 4)], Gs=[set()] + [corrS(Shp, Y3, j) for j in range(1, 4)],
               PP=[set()] + [corrS(pp, W3, j) for j in range(1, 4)], Yp=[set()] + [corrS(p3, Y3, j) for j in range(1, 4)], Ypop=[set()] + [corrS(pp, Y3, j) for j in range(1, 4)],
               SpY=[set()] + [corrS(refl(Y3), p3, j) | corrS(Y3, p3, j) for j in range(1, 4)])
    dk = {n: max([abs(x[1]) for A in s_ for x in A] + [0]) for n, s_ in der.items()}
    log('derived correlations of core, orders <= 3, max|k|: %s  (all <= 40, so within DEL)' % dk); assert max(dk.values()) <= 40
    out['derived_max_k'] = dk
    # ------------------------------------------------------------------ control: the jump formula against the approximants
    log('--- control: jumps predicted by the formula from the one-sided values at b (approximant values) versus jumps of the approximants')
    JJ = 3
    def jd(F, j, lab_): return jump_at(der_k(F, j), al.rat(lab_))
    def Jconv(Jf_, Jg, j):
        D = {}
        for i in range(j):
            for x, u in Jf_[i].items():
                for y, v in Jg[j - 1 - i].items(): z = plus(x, y); D[z] = D.get(z, arb(0)) + u * v
        return D
    def Jrefl(Jf_): return [{neg(x): -(-1) ** i * u for x, u in D.items()} for i, D in enumerate(Jf_)]
    def merge_(*Ds):
        D = {}
        for c, E_ in Ds:
            for x, v in E_.items(): D[x] = D.get(x, arb(0)) + c * v
        return D
    def keep(D, lo_, hi_): return {x: v for x, v in D.items() if al.lt(lo_, x) and al.lt(x, hi_)}
    X = (2, 0, 0)
    Jh = [{ONE: -h.at(one, -1)}]; Jphi = [{}]
    for j in range(1, JJ + 1):
        D = Jconv(Jrefl(Jh), Jh, j); Jphi.append(D); E_ = {x: -v / a for x, v in keep(D, B_, ONE).items()}; E_[B_] = jd(h, j, B_); Jh.append(E_)
    wb = r.w.at(bq); JW = [{B_: wb, neg(B_): -wb}]
    for j in range(1, JJ + 1):
        D = {x: -v / a for x, v in keep(Jconv(Jh, JW, j), B_, X).items()}; D[B_] = jd(We, j, B_)
        JW.append({**D, **{neg(x): -(-1) ** j * v for x, v in D.items()}})
    Jp = [{B_: p.at(bq), ONE: -p.at(one, -1)}]
    for j in range(1, JJ + 1):
        D = merge_((-1 / a, Jh[j]), (-1 / a, Jconv(Jrefl(Jh), Jp, j)), (-1 / a, Jconv(Jrefl(Jp), Jh, j))); D = keep(D, B_, ONE); D[B_] = jd(p, j, B_); Jp.append(D)
    JWp = [{}] + [Jconv(JW, Jp, j) for j in range(1, JJ + 1)]
    JY = [{B_: Ye.at(bq), CUTY: -Ye.at(X2, -1)}]; Jz = [{}]
    for j in range(1, JJ + 1):
        STY = merge_((1, Jconv(Jh, JY, j)), (1, Jconv(Jrefl(JY), Jh, j)))
        D = keep(merge_((1 / a, JW[j]), (1 / a, JWp[j]), (-1 / a, STY)), B_, CUTY); D[B_] = jd(Ye, j, B_); D[CUTY] = jd(Ye, j, CUTY); JY.append(D)
        Jz.append(keep(merge_((1, JWp[j]), (-1, STY)), (0, 0, 0), CUTY))
    ctl = {}
    for f, F, Jt in (('h', h, Jh), ('phi', phie, Jphi), ('W', We, JW), ('p', p, Jp), ('Y', Ye, JY), ('zeta', zF, Jz)):
        lo_, hi_ = rng_[f]
        for j in range(JJ + 1):
            G = der_k(F, j); pts = {}
            for x, v in Jt[j].items():
                if f in ('phi', 'W', 'zeta') and not (al.lt(lo_, x) and al.lt(x, hi_)): continue
                q = al.rat(x); pts[q] = pts.get(q, arb(0)) + v
            inner_ = [q for q in G.P if (f not in ('phi', 'W', 'zeta')) or (G.P[0] < q < G.P[-1])]
            dmax = max([float(abs(jump_at(G, q) - v).upper()) for q, v in pts.items()] + [0.0])
            other = max([float(abs(jump_at(G, q)).upper()) for q in inner_ if q not in pts] + [0.0])
            sig = [(name(x), float(v.mid())) for x, v in sorted(Jt[j].items(), key=lambda z: float(al.val(z[0]))) if (al.rat(x) in pts) and abs(float(v.mid())) > 1e-20]
            ctl['%s^(%d)' % (f, j)] = dict(max_diff=dmax, max_other=other, jumps=sig)
            log('  %-9s |predicted - approximant| <= %.1e ; other partition points: |jump| <= %.1e ; %s' % ('%s^(%d)' % (f, j), dmax, other, ', '.join('%s: %.6g' % z for z in sig)))
    out['functions'] = res; out['control'] = ctl; out['Eb'] = Eb.str(6, radius=False); out['time'] = time.time() - t0
    json.dump(out, open(OUTL + 'breaks.json', 'w'), indent=1); log('done %.1f s -> data/loose5/breaks.json' % (time.time() - t0))

if __name__ == '__main__':
    main()
