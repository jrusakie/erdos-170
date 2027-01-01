# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_rank2.py -- COMPUTER-CHECKED (arb): the two functions of the rank-two reinforcement of (C) and their cell integrals.
  psi1 = (W_c' + Lam h')/sqrt(Lam) = w' Lam^{-1/2} + h' Lam^{1/2}  on [b,1] (0 elsewhere),  phi1 = psi1/|psi1|
  L_b(r) = -(W_c(r-b) - W_c(r))/sqrt(Lam(r)) + sqrt(Lam(r)) (h_c(r+b) - h_c(r))  on [b,1],   W_c = W - w(b) on [b,inf) (0 below b), h_c = h on [b,1], 1/a beyond 1
  phi2 = (L_b - <L_b,phi1> phi1)/| . |            (exact L2 normalisation; main-05 section 6; main/N12.py normalises the cell projections instead)
Output data/matA/phi_N.json: p1[j], p2[j] = (1/sqrt t) int_cell_j phi_k (balls), norms.   usage: mA_rank2.py N"""
import sys, time, json, math
sys.path.insert(0, 'code/matA')
from mA_arb import *

def poly_shift(F, x1, x2, shift, outside=None):
    """polynomial in v=x-x1 of x -> F(x+shift) on [x1,x2] (must lie in one piece of F); outside: constant used if x+shift is beyond F.P[-1]"""
    mid = (x1 + x2) / 2 + shift
    if mid > F.P[-1]: return arb_poly([outside if outside is not None else 0])
    if mid < F.P[0]: return arb_poly([0])
    i = F.piece(mid); assert F.P[i] <= x1 + shift and x2 + shift <= F.P[i + 1]
    return F.f[i](arb_poly([arb((x1 + shift - F.c[i]) / F.r[i]), arb(1 / F.r[i])]))

if __name__ == '__main__':
    N = int(sys.argv[1]); t0 = time.time()
    R = Ref(); G = Grid(R, N); t, n, b = G.t, G.n, R.b; one = R.one; lam = LAM
    P = R.P; cuts = sorted(set([q for q in P] + [q + b for q in P] + [q - b for q in P] + [2 * b, 1 - b]))
    sl0 = arb(L0).sqrt(); ainv = 1 / R.a; wb = R.wb
    cells = [j for j in range(n) if G.E[j] >= b and G.E[j + 1] <= one]
    assert G.E[cells[0]] == b and G.E[cells[-1] + 1] == one and len(cells) == N
    I1, IL, I11, IL1, ILL = {}, {}, arb(0), arb(0), arb(0)
    for j in cells:
        x1c, x2c = G.E[j], G.E[j + 1]; pts = [x1c] + [q for q in cuts if x1c < q < x2c] + [x2c]
        s1 = arb(0); sL = arb(0)
        for x1, x2 in zip(pts[:-1], pts[1:]):
            d = x2 - x1
            Em = expoly(-lam / 2, x1 - b, d=d) * (1 / sl0); Ep = expoly(lam / 2, x1 - b, d=d) * sl0      # Lam^{-1/2}, Lam^{1/2} as polys in v
            wp_ = poly_shift(R.wp, x1, x2, 0); hp_ = poly_shift(R.hp, x1, x2, 0)
            psi = wp_ * Em + hp_ * Ep
            Wc = poly_shift(R.w, x1, x2, 0) - wb
            Wcb = (poly_shift(R.w, x1, x2, -b) - wb) if x1 >= 2 * b else arb_poly([0])
            hcb = poly_shift(R.h, x1, x2, b, outside=ainv); hc = poly_shift(R.h, x1, x2, 0)
            Lb = (Wc - Wcb) * Em + (hcb - hc) * Ep
            s1 += integ(psi, 0, d); sL += integ(Lb, 0, d)
            I11 += integ(psi * psi, 0, d); IL1 += integ(Lb * psi, 0, d); ILL += integ(Lb * Lb, 0, d)
        I1[j] = s1; IL[j] = sL
    n1 = I11.sqrt(); c12 = IL1 / n1; n2 = (ILL - c12**2).sqrt(); st = arb(t).sqrt()
    p1 = {j: I1[j] / n1 / st for j in cells}; p2 = {j: (IL[j] - c12 * I1[j] / n1) / n2 / st for j in cells}
    P1 = [p1.get(j, arb(0)) for j in range(n)]; P2 = [p2.get(j, arb(0)) for j in range(n)]
    s11 = sum((x * x for x in P1), arb(0)); s22 = sum((x * x for x in P2), arb(0)); s12 = sum((x * y for x, y in zip(P1, P2)), arb(0))
    out = dict(N=N, n=n, p1=[[float(x.mid()), float(x.rad())] for x in P1], p2=[[float(x.mid()), float(x.rad())] for x in P2],
               norm_psi1=n1.str(15), c12=c12.str(15), normLb=ILL.sqrt().str(15), norm_r2=n2.str(15),
               Pphi1sq=[float(s11.mid()), float(s11.rad())], Pphi2sq=[float(s22.mid()), float(s22.rad())], Pphi12=[float(s12.mid()), float(s12.rad())],
               Qphi1sq_up=float(up(1 - s11)), Qphi2sq_up=float(up(1 - s22)))
    json.dump(out, open(OUT + 'phi_%d.json' % N, 'w'))
    print('N %d (%.1fs): |psi1| %s <Lb,phi1> %s |Lb| %s |r2| %s ; |P phi1|^2 %s |P phi2|^2 %s <Pphi1,Pphi2> %s ; |Q phi1|^2<=%.3e |Q phi2|^2<=%.3e' % (
        N, time.time() - t0, n1.str(10), c12.str(10), ILL.sqrt().str(10), n2.str(10), s11.str(10), s22.str(10), s12.str(8), out['Qphi1sq_up'], out['Qphi2sq_up']), flush=True)
