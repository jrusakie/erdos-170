# Erdos Problem 170, certificate package.  Piece ident: Section 5 and Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""ident/run_ident.py -- runs the exact discrete analogue of main-05 section 3.   python3 code/ident/run_ident.py [n ...]
Part A: faithful discrete reference (all facts listed in main-05 hold exactly), several seeds and grids.
Part B: stress reference: h arbitrary (Lebesgue replaced by the even measure ell := a0 h + h o h on [b,1]), W arbitrary even (0 on (-b,b)),
        p arbitrary, Lambda arbitrary, M signed, beta0 arbitrary, Y arbitrary beyond 1 + 2 delta + c, e an arbitrary part of h2 on [b,1]
        -> F = 1 on [b,inf), sum p = -1 and the equation of p are all FALSE, and the identity must still hold (claim of ident-01, section 2).
Part C: mixtures K = sum eta_i M_i*M_i (Q -> sum eta_i Q(f_i)).
Part D: negative controls (each removes one fact that IS used; the identity must fail)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'refaudit'))
import numpy as np
import disc as Dd
import facts as RF          # only used for the starting guess of the discrete Newton iteration

np.set_printoptions(linewidth=200)


def faithful(n, ib):
    x = np.arange(ib, n + 1) / n
    return Dd.faithful_reference(n, ib, RF.a, RF.h(x))


def report(tag, S):
    L, rhs, T, sc = Dd.check(S)
    sub = Dd.subidentities(S)
    print('%-34s a1 %.4f al\' %+.4f gamma %.4f |e| %.4f J %+.5f | LHS %+.12f  LHS-RHS %+.2e  (max|group| %.2e) | (3.1) %+.1e (3.2) %.1e (3.3) %+.1e R-k*sig %.1e'
          % (tag, S['a1'], S['ap'], S['gam'], S['e'].sum(), S['J'], L, L - rhs, sc, sub['(3.1) lhs - rhs'], sub['(3.2) max|rho2 - rhs| / max|rho2|'],
             sub['(3.3) E_total - (E_W + <g,R>)'], sub['R - k*sigma']), flush=True)
    return L - rhs, T, sub


if __name__ == '__main__':
    grids = [int(a) for a in sys.argv[1:]] or [200, 400]
    worst = {}
    # ------------------------------------------------------------------ A
    print('=== Part A: faithful discrete reference ===')
    for n in grids:
        ib = int(round(.16 * n)); nc = int(round(.05 * n)); ndel = int(round(.055 * n))
        R = faithful(n, ib)
        print('n=%d  b=%.4f c=%.3f delta=%.4f (c+2delta=%.4f)  a0=%.10f m=%.10f  facts: |a0h+hoh-1|=%.1e |F-1| on [b,2]=%.1e F(0)-1=%.1e sum p+1=%.1e |p eq|=%.1e |Y eq|=%.1e'
              % (n, R['b'], nc / n, ndel / n, (nc + 2 * ndel) / n, R['a0'], R['m'], R['res_R2'], R['res_F1'], R['F0'] - 1, R['sum_p'] + 1, R['res_p'], R['res_Y']))
        print('    discrete reference vs continuum: a0-a*=%.2e  m-m*=%.2e  beta0=-zeta(b)=%.6f  Y(b)=%.4f' % (R['a0'] - RF.a, R['m'] - RF.m, -R['zeta'][R['g'].at(ib)], R['Yv'][R['g'].at(ib)]))
        for sd in range(4):
            rng = np.random.default_rng(1000 * n + sd)
            S = Dd.make_state(R, rng, nc, ndel)
            r, T, sub = report('A n=%d seed %d' % (n, sd), S)
            worst['A'] = max(worst.get('A', 0), abs(r))
        print('    groups (last seed):', {k: '%.3e' % v for k, v in T.items()})
        print('    sub-identities (last seed):', {k: '%.2e' % v for k, v in sub.items()})
    # ------------------------------------------------------------------ B
    print('=== Part B: stress reference (F=1, sum p=-1, p-equation, Lebesgue all violated) ===')
    for n in grids:
        ib = int(round(.16 * n)); nc = int(round(.05 * n)); ndel = int(round(.055 * n))
        for sd in range(4):
            rng = np.random.default_rng(7 + 100 * n + sd)
            x = np.arange(ib, n + 1) / n; N = 3 * n
            a0 = .5 + .2 * rng.random()
            hv = .3 + 1.5 * x + .4 * np.sin(11 * x + 6 * rng.random()) + .2 * rng.random(len(x))
            Wk = np.zeros(N + 1); kk = np.arange(N + 1) / n
            Wk[ib:] = .3 + np.cos(3 * kk[ib:] + 6 * rng.random()) + .1 * rng.normal(size=N + 1 - ib)
            pv = rng.normal(size=len(x)) + 2 * np.cos(5 * x)
            k0 = n + 2 * ndel + nc - 1; kY = int(round(1.2 * n))
            R = Dd.reference_from_h(n, ib, a0, hv, ell='fit', W_values=Wk, p_values=pv, Y_tail=(k0, 5 * rng.normal(size=kY - k0)))
            g = R['g']
            Lam = .03 + .1 * rng.random(g.L) * (1 + np.cos(4 * g.x))
            jj = np.arange(-ndel, ndel + 1); Mv = g.z(); half = rng.normal(size=ndel + 1) + 1.0; Mv[g.at(jj)] = half[np.abs(jj)]
            Mv /= Mv.sum() * g.d
            S = Dd.make_state(R, rng, nc, ndel, comps=[(1.0, Mv)], Lam=Lam, beta0=10 * rng.normal(), e_mode='any', gapmass=1.0, atom=.03)
            if sd == 0:
                print('n=%d  stress facts: F(0)-1=%.3f  sum p+1=%.3f  |p eq|=%.2f  max|F-1| on [b,2]=%.2f  (R2) %.1e  |Y eq on [b,1.2]|=%.2f (equation imposed only up to 1+2delta+c)'
                      % (n, R['F0'] - 1, R['sum_p'] + 1, R['res_p'], R['res_F1'], R['res_R2'], R['res_Y']))
            r, T, sub = report('B n=%d seed %d' % (n, sd), S)
            worst['B'] = max(worst.get('B', 0), abs(r))
    # ------------------------------------------------------------------ C
    print('=== Part C: mixtures K = sum eta_i M_i*M_i ===')
    for n in grids:
        ib = int(round(.16 * n)); nc = int(round(.05 * n)); ndel = int(round(.055 * n))
        R = faithful(n, ib); g = R['g']
        for sd in range(3):
            rng = np.random.default_rng(55 + n + sd); comps = []
            etas = rng.random(3); etas /= etas.sum()
            for i, et in enumerate(etas):
                nd = ndel - 3 * i; jj = np.arange(-nd, nd + 1); Mv = g.z()
                Mv[g.at(jj)] = np.maximum(0, 1 - (jj / nd) ** 2) ** (1 + i) * (1 + .4 * rng.normal() * np.cos(np.pi * jj / nd))
                Mv /= Mv.sum() * g.d; comps.append((et, Mv))
            S = Dd.make_state(R, rng, nc, ndel, comps=comps)
            r, T, sub = report('C n=%d seed %d (3 comps)' % (n, sd), S)
            worst['C'] = max(worst.get('C', 0), abs(r))
            # the single-filter formula with the TOTAL K would need K = M*M for one M: show that using a wrong f in Q breaks the identity
            fs = S['fs']; fbar = sum(et * fm for et, Mv, Mm, fm in fs); Mbar = sum(et * Mv for et, Mv, Mm, fm in fs)
            S2 = dict(S); S2['fs'] = [(1.0, Mbar, Mbar * g.d, fbar)]
            L2, rhs2, T2, sc2 = Dd.check(S2)
            print('      (control: Q,ell with the averaged filter M_bar instead of the components: LHS-RHS = %+.2e)' % (L2 - rhs2))
    # ------------------------------------------------------------------ D
    print('=== Part D: negative controls (one used fact removed each time) ===')
    n = grids[0]; ib = int(round(.16 * n)); nc = int(round(.05 * n)); ndel = int(round(.055 * n))
    R = faithful(n, ib); g = R['g']
    def rebuild(R, Yv):
        R2 = dict(R); R2['Yv'] = Yv; SY = Dd.conv(R['hm'], Yv + Dd.rev(Yv)); R2['SY'] = SY
        R2['zeta'] = np.where(g.x > 0, R['Wp'] - SY, 0.0); return R2
    rng = np.random.default_rng(3)
    S = Dd.make_state(R, rng, nc, ndel); L, rhs, T, sc = Dd.check(S); print('reference run: LHS-RHS = %+.2e' % (L - rhs))
    for kpert, lab in ((n + 3, 'Y perturbed at 1+3d (inside the range where its equation is used)'),
                       (ib + 5, 'Y perturbed at b+5d (inside)'),
                       (n + 2 * ndel + nc + 1, 'Y perturbed at 1+2delta+c+2d (outside: must NOT matter)'),
                       (int(round(1.2 * n)), 'Y perturbed at 1.2 (outside: must NOT matter)')):
        Yv = R['Yv'].copy(); Yv[g.at(kpert)] += 1.0
        S = Dd.make_state(rebuild(R, Yv), np.random.default_rng(3), nc, ndel); L, rhs, T, sc = Dd.check(S)
        print('  %-75s LHS-RHS = %+.2e' % (lab, L - rhs))
    R2 = dict(R); ell = R['ellm'].copy(); kk0 = (ib + n) // 2; ell[g.at(kk0)] += 1e-3; ell[g.at(-kk0)] += 1e-3; R2['ellm'] = ell
    S = Dd.make_state(R2, np.random.default_rng(3), nc, ndel); L, rhs, T, sc = Dd.check(S)
    print('  %-75s LHS-RHS = %+.2e' % ('(R2) violated at one lag in [b,1] (Lebesgue mass changed by 1e-3)', L - rhs))
    for nd2, lab in ((ndel + 6, 'filter too wide: delta = .085, c + 2 delta = .22 > b'), (ndel, 'filter at the limit: c + 2 delta = b (nominal supports)')):
        S = Dd.make_state(R, np.random.default_rng(3), nc, nd2); L, rhs, T, sc = Dd.check(S); sub = Dd.subidentities(S)
        print('  %-75s LHS-RHS = %+.2e   K2W(0)=%.1e' % (lab, L - rhs, sub['K2W(0)']))
    R3 = Dd.reference_from_h(n, ib, R['a0'] * 1.01, R['hv'], ell='lebesgue')
    S = Dd.make_state(R3, np.random.default_rng(3), nc, ndel); L, rhs, T, sc = Dd.check(S)
    print('  %-75s LHS-RHS = %+.2e  (residual of (R2): %.1e)' % ('a0 changed by 1% without re-solving h (R2 false, ell = Lebesgue)', L - rhs, R3['res_R2']))
    R4 = Dd.reference_from_h(n, ib, R['a0'] * 1.01, R['hv'], ell='fit')
    S = Dd.make_state(R4, np.random.default_rng(3), nc, ndel); L, rhs, T, sc = Dd.check(S)
    print('  %-75s LHS-RHS = %+.2e' % ('same, but ell refitted so that (R2) holds by definition', L - rhs))
    print('worst |LHS-RHS|:', {k: '%.1e' % v for k, v in worst.items()})
