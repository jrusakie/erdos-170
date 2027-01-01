# Erdos Problem 170, certificate package.  Piece vcert: Section 4, data (D1)-(D10); verify.py group(s): data.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""vcert / gamma_joint.py -- independent re-derivation (exact rationals) of the joint bounds
       gamma <= .004416   and   a1 + gamma <= 81/128  (D7).
The strict comparison with .632812 detects an unsafe truncation of the upper estimate.
It does not assert a lower bound on a1 + gamma. All decisions use rationals.
from the per-box certified values of data/l1fin/table_K80.npz.  Written by vcert BEFORE reading code/iface/.

Semantics of the table (code/l1fin/verify3.py, obj()): for every box l and key k, "functional_k(mu) >= value_k[l]", read in the strong form of
local-01 2.2 (Lemma B): every break point may be taken from either side, the same side for all functionals of one deduction.
  ('mu',0,d,+1)                 mu[0,d)  >= v          (lower bounds: open at d)
  ('mu',u,v,-1)                 -mu[u,v] >= v          (upper bounds: closed)
  ('steps',((0,x,1),(0,D,-c)),s)  s*(mu[0,x] - c mu[0,D]) >= v   (any side at x and at D; c = the float stored in the key, used exactly)
  ('p2',0,d,c0,c1,c2)            int_[0,d] (c0 + c1 t + c2 t^2) dmu(t) >= v
Definitions (main-05 section 2): a1 = mu1[0,.05), eta = mu1|[0,.05)/a1, tau = mu1|[.05,1], h2 = eta o tau = law of (t - y), t ~ tau, y ~ eta.
  gamma = h2((0,b)) = E_eta tau((y, y+b)) = E_eta mu1[.05, y+b)       (t >= .05 > y, so t - y > 0 automatically)
  a1 + gamma = E_eta mu1[0, y+b).
Step bound (y < .05 so y + b < .2102 < .22):  with s1 = .18 - b, s2 = .2 - b,
  mu1[.05, y+b) <= A0 + (A1-A0) 1{y>=s1} + (A2-A1) 1{y>=s2},   A0 = mu1[.05,.18], A1 = mu1[.05,.2], A2 = mu1[.05,.22]
  => gamma      <= mu1[.05,.18] + P(y>=s1) mu1(.18,.2] + P(y>=s2) mu1(.2,.22]
  => a1 + gamma <= mu1[0,.18]   + P(y>=s1) mu1(.18,.2] + P(y>=s2) mu1(.2,.22]
"""
import sys; sys.path.insert(0, 'code/lib'); import dataio
from fractions import Fraction as Q

T = dataio.load('data/l1fin/table_K80.npz')
C, X0 = T['claims'], T['x0']
boxes = list(T['boxes'].keys())
F = lambda z: Q(z)                     # exact value of a float
B_HI = Q('0.160197160517235491630022977709941') + Q(16, 10**34)   # b* + error bound (refaudit-01)
B_LO = Q('0.160197160517235491630022977709941') - Q(16, 10**34)
A0REF = Q('0.6266007736100923862551236322077038')                   # a*, error < 8.5e-34
A0_LO = A0REF - Q(85, 10**35)
MTOT = Q('1.5610178219')                                             # |mu| <= m1 (local-01 2.1), used only for a 1e-24 correction

def val(k, l):
    return F(C[k][l])

grid_mu_low = sorted(k[2] for k in C if k[0] == 'mu' and k[1] == 0 and k[3] == 1.0)
grid_mu_up0 = sorted(k[2] for k in C if k[0] == 'mu' and k[1] == 0 and k[3] == -1.0)
wins = [(k[1], k[2]) for k in C if k[0] == 'mu' and k[3] == -1.0]

def low0(d, l):      # lower bound of mu[0,d) : max over certified d' <= d of mu[0,d') >= v   (d: a FLOAT grid point; never compare with Fractions)
    return max([val(('mu', 0, dd, 1.0), l) for dd in grid_mu_low if dd <= d] + [Q(0)])

def up0(d, l):       # upper bound of mu[0,d] : min over certified d' >= d of mu[0,d'] <= -v
    c = [-val(('mu', 0, dd, -1.0), l) for dd in grid_mu_up0 if dd >= d]
    return min(c) if c else None

def upw(u, v, l):    # upper bound of mu[u,v] : min over certified windows [u',v'] containing [u,v]
    c = [-val(('mu', uu, vv, -1.0), l) for (uu, vv) in wins if uu <= u and vv >= v]
    return min(c) if c else None

def steps_key(x, D, s):
    for k in C:
        if k[0] == 'steps' and k[2] == s and k[1][0] == (0, x, 1.0) and k[1][1][0] == 0 and k[1][1][1] == D:
            return k
    raise KeyError((x, D, s))

def close_up(x, D, l):     # mu[0,x] <= c mu[0,D] - v_-   ->  (c, -v_-)
    k = steps_key(x, D, -1.0); c = -F(k[1][1][2]); return c, -val(k, l)

def close_lo(x, D, l):     # mu[0,x] >= c mu[0,D] + v_+   ->  (c, v_+)
    k = steps_key(x, D, 1.0); c = -F(k[1][1][2]); return c, val(k, l)

def m2(d, l):
    """upper bound of int_[0,d] (t-xc)^2 dmu with xc = c1/2 of the box's own second-moment functional (exact algebra:
       -(t-xc)^2 = P(t) - (c0 + xc^2), so int (t-xc)^2 <= -v + max(0, c0 + xc^2) |mu|)."""
    x0 = X0[l]; best = None
    for k in C:
        if k[0] == 'p2' and k[1] == 0 and k[5] == -1.0 and k[2] >= d and l in C[k] and abs(k[4] - 2 * x0) < 1e-15:
            c0, c1 = F(k[3]), F(k[4]); xc = c1 / 2; corr = max(Q(0), c0 + xc * xc) * MTOT
            b = -val(k, l) + corr
            if best is None or b < best[0]: best = (b, xc, k[2])
    return best

def tails(s_lo, l, grid_u):
    """upper bounds of P_eta(y >= s) for every s >= s_lo: (i) window form, (ii) cumulative form, (iii) Markov about xc"""
    L05 = low0(0.05, l); U05 = up0(0.05, l)
    out = {}
    u = max(g for g in grid_u if Q(g) <= s_lo)
    w = upw(u, 0.16, l); out['i'] = (w / L05, u) if w is not None else (None, u)
    out["ii"] = (1 - low0(u, l) / U05, u)
    mm, xc, dd = m2(0.05, l)
    assert s_lo > xc
    out['iii'] = (mm / (L05 * (s_lo - xc) ** 2), float(xc))
    best = min(v[0] for v in out.values() if v[0] is not None)
    return best, out

def up12(q):
    n = -((-q * 10**12) // 1)
    assert Q(n-1,10**12) < q <= Q(n,10**12)
    return '%d.%012d' % divmod(n,10**12)


def check_bounds(g, h):
    assert g <= Q('.0044156486') < Q('.00441565') < Q('.004416')
    assert Q('.632812') < h <= Q('.6328124467') < Q('.63281245') < Q(81,128)
    print('Exact upper estimates for gamma and a1+gamma', g, h)
    print('Truncation test, joint estimate exceeds .632812 and is at most .6328124467')


def run():
    s1_lo = Q(18, 100) - B_HI; s2_lo = Q(20, 100) - B_HI
    grid_u = sorted(set(k[1] for k in C if k[0] == 'mu' and k[3] == -1.0 and k[2] == 0.16 and k[1] > 0))
    print('s1 >=', float(s1_lo), ' s2 >=', float(s2_lo), ' tail grid', grid_u)
    rows = []
    for l in boxes:
        name = l.split('/')[-1][:-4]
        P1, o1 = tails(s1_lo, l, grid_u)
        P2, o2 = tails(s2_lo, l, grid_u)
        # mu1(.18,.2] and mu1(.2,.22]: closeness with the SAME D in both functionals (and the same side at D), mu[0,D] <= up0(D); or the window mu1[.05,x2]
        def incr(x1, x2):
            cands = {}
            for D in (0.04, 0.16):
                ca, va = close_up(x2, D, l); cb, vb = close_lo(x1, D, l)
                assert ca - cb > 0
                cands['D=%.2f' % D] = (ca - cb) * up0(D, l) + va - vb
            w = upw(0.05, x2, l)
            if w is not None: cands['win[.05,%g]' % x2] = w
            k = min(cands, key=lambda z: cands[z]); return cands[k], k, cands
        M1, k1, c1 = incr(0.18, 0.2)
        M2, k2, c2 = incr(0.2, 0.22)
        W18 = upw(0.05, 0.18, l)
        gam = W18 + P1 * M1 + P2 * M2
        # mu1[0,.18] by closeness (either D)
        c18 = {}
        for D in (0.04, 0.16):
            ca, va = close_up(0.18, D, l); c18['D=%.2f' % D] = ca * up0(D, l) + va
        k18 = min(c18, key=lambda z: c18[z]); U18 = c18[k18]
        apg = U18 + P1 * M1 + P2 * M2
        a1lo = low0(0.05, l); a1hi = up0(0.05, l)
        rows.append((name, a1lo, a1hi, W18, P1, o1, M1, k1, c1, P2, o2, M2, k2, c2, gam, U18, k18, apg))
    for r in rows:
        (name, a1lo, a1hi, W18, P1, o1, M1, k1, c1, P2, o2, M2, k2, c2, gam, U18, k18, apg) = r
        print('%s a1 in [%.7f, %.7f]  mu[.05,.18]<=%.7f  P1<=%.6f (i %.5f ii %.5f iii %.5f)  M1<=%.7f [%s]  P2<=%.6f (i %.5f ii %.5f iii %.5f)  M2<=%.7f [%s]'
              % (name, a1lo, a1hi, W18, P1, o1['i'][0], o1['ii'][0], o1['iii'][0], M1, k1, P2, o2['i'][0], o2['ii'][0], o2['iii'][0], M2, k2))
        print('      gamma <= %.9f    mu[0,.18] <= %.9f [%s]    a1+gamma <= %.9f    alt M1 %s  alt M2 %s'
              % (gam, U18, k18, apg, {k: '%.7f' % v for k, v in c1.items()}, {k: '%.7f' % v for k, v in c2.items()}))
    gmax = max(rows, key=lambda r: r[14]); amax = max(rows, key=lambda r: r[17])
    a1min = min(r[1] for r in rows); a1max = max(r[2] for r in rows)
    print()
    print('a1 in [%.10f, %.10f]   (exact: %s , %s)' % (a1min, a1max, float(a1min), float(a1max)))
    check_bounds(gmax[14], amax[17])
    print('max gamma bound      = %s  (box %s)' % (up12(gmax[14]), gmax[0]))
    print('max a1+gamma bound   = %s  (box %s)' % (up12(amax[17]), amax[0]))
    print('alpha_prime max <= %.10f (claimed .006212: %s);  alpha_prime min >= a1min - a0 = %.10f (claimed -.004679: %s)'
          % (amax[17] - A0_LO, amax[17] - A0_LO <= Q('0.006212'), a1min - A0REF - Q(85, 10**35), a1min - A0REF - Q(85, 10**35) >= Q('-0.004679')))
    print('a1 bounds vs spec: a1min >= .621922: %s ; a1max <= .630288: %s' % (a1min >= Q('0.621922'), a1max <= Q('0.630288')))
    # does the joint bound give anything beyond gamma<=.004416 and a1<=.630288 separately?  a1max + gmax vs a1+gamma max
    print('a1max + gamma_max = %.9f  vs  max(a1+gamma) = %.9f' % (a1max + gmax[14], amax[17]))
    dataio.save({'rows': [(r[0], r[1], r[2], r[3], r[4], r[6], r[9], r[11], r[14], r[15], r[17]) for r in rows]}, 'data/vcert/gamma_joint.npz')

if __name__ == '__main__':
    run()
