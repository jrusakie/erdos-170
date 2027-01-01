# Erdos Problem 170, certificate package.  Piece fix3s: Section 9 and Appendix H; verify.py group(s): gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3s/coup.py -- the V = 0 couplings on grids, rigorous (arb).  Conventions:
  (1) the alpha'-Y term of the excess coupling.  budB (4.2) has alpha'[(M*Y)(t-s) + (M*Y)(s-t)] with the ONE-SIDED Y (Y = 0 below b);
      ident-01 (7.1) gives the same term as alpha'(KY*D~ + A[KY,D~]) from R_e = ... + A[u,e] + A[e,u] (Lemma 2), each once.  For M = delta_0 this is
      alpha' (Y(t-s) + Y(s-t)) = alpha' Yev(t-s), Yev(u) = Y(|u|): ONE copy.
  (2) the seven numbers are stored EXACTLY (svbase.ser), not as decimal strings.
Gap (x in (0,b]):  L0_x = A_x + alpha' B_x on I_.055 = [b-.055, 1.055], with (outer part)*Lam^{-1/2} + (inner part)*Lam^{1/2}:
    A_x: outer -[W_c(s-x) - W_c(s)],  inner h_c(s+x) - h_c(s);     B_x: outer Y_c(s-x) - Y_c(s),  inner p_c(s+x) - p_c(s).
Excess (t in [b,1]):  E0_t = EA_t + alpha' EB_t on I_.055:
    EA_t: outer 1/m - W(t-s),  inner h(t-s) + h(t+s);             EB_t: outer Yev(t-s) (ONE copy),  inner p(t-s) + p(t+s).
For each grid point the seven numbers <A,A>, <A,B>, <B,B> (on I_.055), <A,f1>, <B,f1>, <A,L_b>, <B,L_b> (on [b,1]) are written as exact arb balls
(one JSON line per point) to data/fix3s/coup_gap.jsonl and coup_exc.jsonl.  Resumable: points already in the file are skipped.
Usage: python3 code/fix3s/coup.py gap|exc"""
import sys, os, time, json
sys.path.insert(0, 'code/fix3s')
from svbase import *

def gap_grid(S):
    return [Q(j, 4000) for j in range(0, 641)] + [S.b]

def exc_grid(S):
    g = [S.b] + [Q(j, 2000) for j in range(321, 2001)]
    return sorted(set(g))

def seven(S, Fa, Fb):
    b, one = S.b, Q(1)
    out = dict(AA=S.ip(Fa, Fa, S.IL, S.IH), AB=S.ip(Fa, Fb, S.IL, S.IH), BB=S.ip(Fb, Fb, S.IL, S.IH),
               Af1=S.ip(Fa, S.f1, b, one), Bf1=S.ip(Fb, S.f1, b, one), ALb=S.ip(Fa, S.Lb, b, one), BLb=S.ip(Fb, S.Lb, b, one))
    return out

def gap_point(S, x):
    OA = add(shift(S.Wc, x), S.Wc, -1).scale(-1); IA = add(shift(S.hc, -x), S.hc, -1)
    OB = add(shift(S.Yc, x), S.Yc, -1); IB = add(shift(S.pc, -x), S.pc, -1)
    return seven(S, (OA, IA), (OB, IB))

def exc_point(S, t):
    one = Q(1); mI = PW([S.IL, S.IH], [arb_poly([1 / MSTAR])])
    OA = add(mI, shift(S.We, t), -1); IA = add(shift(S.hr, t), shift(S.h, -t), 1)
    OB = shift(S.Yev, t); IB = add(shift(S.pr, t), shift(S.p, -t), 1)
    return seven(S, (OA, IA), (OB, IB))

if __name__ == '__main__':
    which = sys.argv[1]; S = Base()
    fn = OUT + 'coup_%s.jsonl' % which; done = set()
    if os.path.exists(fn):
        for line in open(fn): done.add(json.loads(line)['x'])
    grid = gap_grid(S) if which == 'gap' else exc_grid(S); f = open(fn, 'a'); t0 = time.time()
    hdr = dict(N1=json_arb(S.N1), Lbphi1=json_arb(S.Lbphi1), N2=json_arb(S.N2))
    print('header', hdr, flush=True)
    json.dump(dict(N1=ser(S.N1), Lbphi1=ser(S.Lbphi1), N2=ser(S.N2), N1_str=json_arb(S.N1), Lbphi1_str=json_arb(S.Lbphi1), N2_str=json_arb(S.N2)),
              open(OUT + 'coup_%s_header.json' % which, 'w'), indent=1)
    for k, x in enumerate(grid):
        key = '%s/%s' % (x.p, x.q)
        if key in done: continue
        d = gap_point(S, x) if which == 'gap' else exc_point(S, x)
        rec = dict(x=key, **{k_: ser(v) for k_, v in d.items()}); f.write(json.dumps(rec) + '\n'); f.flush()
        if k % 100 == 0: print('%s %d/%d x=%.5f  AA=%s BB=%s  (%.0f s)' % (which, k, len(grid), float(arb(x)), d['AA'].str(6), d['BB'].str(6), time.time() - t0), flush=True)
    print('done %s: %d points, %.0f s' % (which, len(grid), time.time() - t0), flush=True)
