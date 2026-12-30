# Erdos Problem 170, certificate package.  Piece lat5: Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""lat5/cmp_expchk.py -- conversion between lat5 instances and expchk's Inst (code/expchk/model.py, imported read only) and group-by-group comparison."""
import sys, os
sys.dont_write_bytecode = True
_here = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(os.path.dirname(_here), 'expchk'))
from groups import *
import pf as PFM
import model as EX                                       # expchk's evaluator (its groups17 is the object of the comparison)
assert os.path.dirname(os.path.abspath(EX.__file__)).endswith('code/expchk')


def to_pf(dct, scale=ONE, cR=Z0, cL=Z0):
    if not dct: return PFM.PF(0, [Z0])
    lo, hi = min(dct), max(dct)
    return PFM.PF(lo, [dct.get(x, Z0) * scale for x in range(lo, hi + 1)], cL, cR)


def to_expchk(I_):
    """expchk Inst with the same primitive data"""
    n, ib, d = I_.n, I_.ib, I_.d
    fnpf = lambda f, lo, hi, t=Z0: PFM.PF(lo, [f(x) for x in range(lo, hi + 1)], t, t)
    W = fnpf(I_.W, -2 * n - ib, 2 * n + ib); Y = fnpf(I_.Y, 0, n + I_.nc + 2 * I_.nd + 6)
    full = I_.kind == 'full'
    G = to_pf(I_.G) if full else PFM.PF(1, [Z0]); e = to_pf(I_.e) if full else PFM.PF(ib, [Z0])
    lr = fnpf(I_.lr, ib - 2 * I_.nd - 3, n + 2 * I_.nd + 3, ONE)
    E = EX.Inst(n, ib, I_.nc, I_.nd, I_.a0, I_.a1, I_.ap, G, e, to_pf(I_.Dt, 1 / d), to_pf(I_.h), to_pf(I_.p), W, Y,
                [(eta, to_pf(M, 1 / d)) for eta, M in I_.comps], to_pf(I_.k), lr, I_.m, beta0=I_.beta0)
    E.L, E.sigam = to_pf(I_.L), to_pf(I_.sa)
    E.phim = PFM.corr(E.hm, E.hm)
    E.J = (I_.mu1.total() - I_.m) if full else I_.Dt.total()
    return E


def from_expchk(E):
    """lat5 instance from an expchk Inst (its stress references: the p-equation is FALSE there)"""
    dct = lambda f: {f.o + j: v for j, v in enumerate(f.c)}
    d = E.d; meas = lambda f: Meas(dct(f))
    return I(n=E.n, ib=E.ib, nc=E.nc, nd=E.ndel, d=d, a0=E.a0, a1=E.a1, ap=E.ap, h=dct(E.hv), p=dct(E.pv), W=Fn(lambda x: E.W.at(x)), Y=Fn(lambda x: E.Y.at(x)),
             Dt=meas(E.Dtv).scale(d), comps=[(c['eta'], meas(c['Mm'])) for c in E.comps], k=meas(E.k), sa=meas(E.sigam), L=meas(E.L), lr=Fn(lambda x: E.lr.at(x)), s0=None,
             m=E.m, beta0=E.beta0, Xb=E.a0 * E.pv.at(E.ib) + E.hv.at(E.ib), G=meas(E.G), e=meas(E.e), gam=E.gam, mu1=meas(E.mu1), kind='full', seed=-1)


def compare(I_, E):
    """max number of nonzero differences over the 12 named core groups, the core part of J2, and (full instances) Gmain, GD, Gg, e, E_total"""
    T = core_groups(I_); X = EX.groups17(E); diff = {}
    for g in CORE13[:-1]: diff[g] = T[g] - X[g]
    diff['J2c'] = T['J2c'] - E.Dtm.total() ** 2 / (2 * E.m)
    if I_.kind == 'full':
        regrouped(I_); r = rest_groups(I_)
        for g in ('Gmain', 'GD', 'Gg', 'e'): diff[g] = r[g] - X[g]
        diff['J2'] = r['J'] ** 2 / (2 * I_.m) - X['J2']
        E.sigma = PFM.corr(to_pf(I_.mu1), to_pf(I_.mu1)) - E.L if not hasattr(E, 'sigma') else E.sigma
        diff['E_total'] = r['E_total'] - EX.E_total(E)
    return {g: v for g, v in diff.items()}, T, X
