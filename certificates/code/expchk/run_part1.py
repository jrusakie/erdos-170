# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/run_part1.py -- Part 1: budB (3.1) with (a), (b); budB (4.1)-(4.2); the 17-group split of main-06 section 10; smallv's regrouping.
Every residual below is an EXACT rational (python-flint fmpq); 'OK' means exactly 0.  Output: data/expchk/part1.txt and part1.json.
Run from the work directory:  python3 code/expchk/run_part1.py
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pf import PF, Q, Z, ONE, HALF, conv, corr, pair, cumsum_le, delta
from model import (Inst, grid_params, free_instance, full_instance, groups17, E_total, GROUPS17, CORE, GAP, EXC)

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'expchk')
os.makedirs(OUT, exist_ok=True)
LOG = []
JS = {}


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


def f(q):
    return '%.3e' % float(q) if q != 0 else '0'


def zero(q):
    return 'OK (exactly 0)' if q == 0 else 'NONZERO %s' % f(q)


def override_K(I, Knew):
    """negative control 'K != M*M': replace K by Knew in every K-built object (the couplings still use the filter M)"""
    I.K = Knew; I.K2 = conv(I.k, Knew); I.KW = conv(Knew, I.W); I.K2W = conv(I.k, I.KW); I.q = I.KW - I.K2W
    I.KY = conv(Knew, I.Y); I.g = I.gD + I.KY * I.ap; I.CS = cumsum_le(Knew); I._cache = {}


def residuals(I):
    gl = sum(I.gap_groups(), Z)
    gr, _ = I.rhs31()
    el, _ = I.lhs41()
    er, _ = I.rhs41()
    return gl, gl - gr, el, el - er


def false_facts_free(I):
    """facts NOT used by (3.1)/(4.1) that are false in a free instance"""
    ib, n, d = I.ib, I.n, I.d
    u = I.um / d
    ratios = set(I.lr.at(j + 1) / I.lr.at(j) for j in range(ib - I.ndel - 1, n + I.ndel + 1))
    refeq = max(abs((I.hm * I.a0 + corr(I.hm, I.hm)).at(t) / d - 1) for t in range(ib, n + 1))
    Yeq = max(abs((I.Y * I.a0 + conv(I.hm, I.Y + I.Y.rev()) - I.W - conv(I.pm, I.W)).at(t)) for t in range(ib, n + 1))
    return {'min k': float(min(I.k.c)), 'min G': float(min(I.G.c)), 'min e': float(min(I.e.c)), 'min K': float(min(I.K.c)),
            'min M': float(min(min(c['Mv'].c) for c in I.comps)),
            'u=h^+D~ range': (float(min(u.at(r) for r in range(ib, n + 1))), float(max(u.at(r) for r in range(ib, n + 1)))),
            '1/a1': float(ONE / I.a1),
            'Lam geometric': len(ratios) == 1, 'sum p': float(I.pm.total()), 'm-(a0+int h)': float(I.m - I.a0 - I.hm.total()),
            'max|F-1| on [b,1]': float(max(abs(I.Fref.at(t) - 1) for t in range(ib, n + 1))),
            'max|a0 h+phi-1| on [b,1]': float(refeq), 'max|Y-eq| on [b,1]': float(Yeq)}


def main():
    t0 = time.time()
    say('expchk Part 1 -- exact discrete analogue (fmpq). Residual = LHS - RHS.')
    # ------------------------------------------------------------------ A. (3.1) and (4.1) on free instances
    say('\n== A. budB (3.1) [gap] and (4.1) [excess] on FREE instances (no reference equation; G, e, D~, k signed; Lam arbitrary) ==')
    say('%-34s %4s %4s | %-11s %-16s | %-11s %-16s' % ('variant', 'n', 'seed', 'gap LHS', 'res (3.1)', 'exc LHS', 'res (4.1)'))
    variants = [('base (1 comp, Y one-sided)', {}), ('mixture 3 comps', dict(ncomp=3)), ('Y nonzero on [0,b)', dict(Ymode='pos')),
                ('k = eta o eta >= 0', dict(kmode='eta')), ('G, e >= 0', dict(Gsign=False, esign=False))]
    A = []
    nz = 0
    for name, kw in variants:
        for n in (25, 37, 40, 50):
            for seed in range(3):
                I = free_instance(n, seed, **kw)
                gl, r31, el, r41 = residuals(I)
                nz += (r31 != 0) + (r41 != 0)
                A.append(dict(variant=name, n=n, seed=seed, gapLHS=float(gl), res31=str(r31), excLHS=float(el), res41=str(r41)))
                say('%-34s %4d %4d | %-11s %-16s | %-11s %-16s' % (name, n, seed, f(gl), zero(r31)[:16], f(el), zero(r41)[:16]))
    # stress: arbitrary constants in place of w(b), Y(b), c_1 (the identity must not depend on them)
    for n in (25, 50):
        for seed in range(3):
            I = free_instance(n, seed)
            I.wb = Q(7, 3) + seed; I.Yb = Q(-5, 11); I.c1 = Q(13, 17) - seed; I._cache = {}
            gl, r31, el, r41 = residuals(I)
            nz += (r31 != 0) + (r41 != 0)
            A.append(dict(variant='arbitrary w(b), Y(b), c_1', n=n, seed=seed, gapLHS=float(gl), res31=str(r31), excLHS=float(el), res41=str(r41)))
            say('%-34s %4d %4d | %-11s %-16s | %-11s %-16s' % ('arbitrary w(b), Y(b), c_1', n, seed, f(gl), zero(r31)[:16], f(el), zero(r41)[:16]))
    say('nonzero residuals in A: %d (of %d)' % (nz, 2 * len(A)))
    JS['A'] = A
    # term sizes for one instance
    I = free_instance(50, 0)
    T = I.psi_terms(4)
    say('\nterms of Psi_x (n=50, seed 0, x = 4d):  ' + ', '.join('%s %s' % (k, f(v)) for k, v in T.items()))
    tE = I.exc_terms(13)
    say('terms of the excess integrand (t = 13d):  ' + ', '.join('%s %s' % (k, f(v)) for k, v in tE.items()))
    JS['terms'] = dict(psi={k: float(v) for k, v in T.items()}, exc={k: float(v) for k, v in tE.items()})

    # ------------------------------------------------------------------ simplifications (a), (b)
    say('\n== A2. simplifications (a) and (b) of budB 3.1 ==')
    SA = []
    for n in (25, 50):
        for seed in range(3):
            I = free_instance(n, seed)
            xs = list(range(1, I.ib))
            aux, q0, res = I.simplification_a(xs)
            rb = [I.simplification_b(x) for x in xs]
            okb = all(v == 0 for t in rb for v in t)
            say('n=%d seed=%d: (a) aux function K2*(1-F) - K*(1-F) - K*(Fh-k*Fh) - a0 q is %s; q(0) = %s; osc identity at x=1..b-1: %s;  (b) outer/inner/c_f: %s'
                % (n, seed, 'the ZERO function' if aux.is_zero() else 'NONZERO', q0, 'all 0' if all(r == 0 for r in res) else 'NONZERO',
                   'all 0' if okb else 'NONZERO'))
            SA.append(dict(n=n, seed=seed, aux_zero=aux.is_zero(), q0=str(q0), osc_all0=all(r == 0 for r in res), b_all0=okb))
    # (a) with sum k != 1: aux = (sum k - 1) int K (a constant), the osc form still holds
    I = free_instance(50, 0, ksum_shift=Q(1, 10))
    aux, q0, res = I.simplification_a(list(range(1, I.ib)))
    say('control sum k = 1 + 1/10 (n=50): aux function = constant %s on its whole range (cL = %s, cR = %s, explicit part %s), (sum k - 1) int K = %s; osc identity: %s'
        % (f(aux.cR), f(aux.cL), f(aux.cR), 'empty' if not aux.trim().c else 'nonempty', f((I.k.total() - 1) * I.K.total()),
           'all 0' if all(r == 0 for r in res) else 'NONZERO'))
    SA.append(dict(control='sum k = 1.1', aux_const=float(aux.cR), osc_all0=all(r == 0 for r in res)))
    JS['A2'] = SA

    # ------------------------------------------------------------------ B. E_t variants
    say('\n== B. (4.1) with other forms of E_t (negative controls; budB form = row 1) ==')
    B = []
    for n in (25, 50):
        for seed in range(2):
            I = free_instance(n, seed)
            el, _ = I.lhs41()
            row = {}
            for v in ('budB', 'double', 'noY', 'main05'):
                er, _ = I.rhs41(v); row[v] = el - er
            say('n=%d seed=%d: budB %s | smallv coded form 2al\'(M*Yev)(t-s): %s | without al\'Y: %s | main-05 sec.10 form (u for h^, no al\'Y): %s'
                % (n, seed, zero(row['budB']), f(row['double']), f(row['noY']), f(row['main05'])))
            B.append(dict(n=n, seed=seed, **{k: str(v) for k, v in row.items()}))
    JS['B'] = B

    # ------------------------------------------------------------------ C. negative controls (which hypotheses (3.1) / (4.1) use)
    say('\n== C. negative controls: one fact made false at a time (n = 50, seeds 0, 1 unless said) ==')
    ctrls = [('alpha\' := a1+gam-a0 + 1/100', dict(ap_shift=Q(1, 100))),
             ('gamma != G(R) (gamma + 1/100)', dict(gam_shift=Q(1, 100))),
             ('k not even (k(1) - k(0) shifted 1/50)', dict(kodd=Q(1, 50))),
             ('sum k = 1.1', dict(ksum_shift=Q(1, 10))),
             ('int M = -1 ((int M)^2 = 1)', dict(intM=-ONE)),
             ('int M = 7/3', dict(intM=Q(7, 3))),
             ('W not even', dict(Wmode='odd')),
             ('M not even (int M kept)', dict(M_odd=True)),
             ('Y two-sided', dict(Ymode='two')),
             ('Y nonzero on [0,b) (zero below 0)', dict(Ymode='pos')),
             ('alpha\' free (relation dropped)', dict(relation=False)),
             ('k = eta o eta (probability)', dict(kmode='eta'))]
    C = []
    for name, kw in ctrls:
        res = []
        for seed in (0, 1):
            I = free_instance(50, seed, **kw)
            if 'gam_shift' in kw:
                I._cache = {}
            _, r31, _, r41 = residuals(I)
            res.append((r31, r41))
        say('%-42s (3.1): %-22s %-22s | (4.1): %-22s %-22s' % (name, zero(res[0][0]), zero(res[1][0]), zero(res[0][1]), zero(res[1][1])))
        C.append(dict(control=name, res31=[str(r[0]) for r in res], res41=[str(r[1]) for r in res]))
    # all the facts not used by one expansion made false AT ONCE
    for name, kw in (('(3.1) unused all false: int M=7/3, sum k=1.1, al\' free, Y two-sided', dict(intM=Q(7, 3), ksum_shift=Q(1, 10), relation=False, Ymode='two')),
                     ('(4.1) unused all false: W not even, sum k=1.1, Y on [0,b)', dict(Wmode='odd', ksum_shift=Q(1, 10), Ymode='pos'))):
        res = []
        for seed in (0, 1):
            I = free_instance(50, seed, **kw)
            _, r31, _, r41 = residuals(I)
            res.append((r31, r41))
        say('%-42s (3.1): %-22s %-22s | (4.1): %-22s %-22s' % (name[:42], zero(res[0][0]), zero(res[1][0]), zero(res[0][1]), zero(res[1][1])))
        say('      (%s)' % name)
        C.append(dict(control=name, res31=[str(r[0]) for r in res], res41=[str(r[1]) for r in res]))
    # K != M*M
    res = []
    for seed in (0, 1):
        I = free_instance(50, seed)
        eps = Q(1, 1000)
        override_K(I, I.K + delta(-1, eps) + delta(1, eps) - delta(0, 2 * eps))
        _, r31, _, r41 = residuals(I)
        res.append((r31, r41))
    say('%-42s (3.1): %-22s %-22s | (4.1): %-22s %-22s' % ('K := M*M + even zero-mass perturbation', zero(res[0][0]), zero(res[1][0]), zero(res[0][1]), zero(res[1][1])))
    C.append(dict(control='K != M*M', res31=[str(r[0]) for r in res], res41=[str(r[1]) for r in res]))
    # filter too wide (n = 25: nc + 2 ndel = 4 = b; wide = w adds w to ndel)
    for w in (1, 2, 3):
        res = []
        for seed in (0, 1):
            I = free_instance(25, seed, wide=w)
            _, r31, _, r41 = residuals(I)
            res.append((r31, r41))
        ib, nc, ndel = grid_params(25)
        say('%-42s (3.1): %-22s %-22s | (4.1): %-22s %-22s' % ('n=25 filter ndel+%d (c+2dl = %d d, b = %d d)' % (w, nc + 2 * (ndel + w), ib),
                                                         zero(res[0][0]), zero(res[1][0]), zero(res[0][1]), zero(res[1][1])))
        C.append(dict(control='wide %d at n=25' % w, res31=[str(r[0]) for r in res], res41=[str(r[1]) for r in res]))
    JS['C'] = C
    ff = false_facts_free(free_instance(50, 0))
    say('facts not used and false in the free instance n=50 seed 0: ' + json.dumps(ff))
    JS['free_false_facts'] = ff

    # ------------------------------------------------------------------ D. the 17 groups and the split of main-06 section 10
    say('\n== D. stress reference (H1-H8 exact): 17 groups, split E_total = E_core + E_gap + E_exc0 + |e|^2/2m, and the chain to Phi ==')
    say('groups: CORE = %s (+ (int D~)^2/2m); GAP = %s; EXC = %s (+ |e| int D~/m); J2 = (int D~)^2/2m + |e| int D~/m + |e|^2/2m' % (CORE, GAP, EXC))
    D = []

    def chain(I):
        T = groups17(I)
        S17 = sum((T[g] for g in GROUPS17), Z)
        Et = E_total(I)
        intD = I.Dtm.total(); E = I.e.total(); m = I.m
        Ecore = sum((T[g] for g in CORE), Z) + intD * intD / (2 * m)
        Egap = T['Gmain'] + T['GD'] + T['Gg']
        Eexc0 = T['e'] + E * intD / m
        r31 = Egap - I.rhs31()[0]
        el, _ = I.lhs41(); er = I.rhs41()[0]
        Phi = Et + I.a1 * pair(conv(I.k, I.y()), I.e)
        return dict(ident=Et - S17, J=I.J - (intD + E), J2=I.J * I.J / (2 * m) - (intD * intD / (2 * m) + E * intD / m + E * E / (2 * m)),
                    split=Et - (Ecore + Egap + Eexc0 + E * E / (2 * m)), res31=r31, res41=el - er,
                    Phi=Phi - (Ecore + I.rhs31()[0] + er + E * E / (2 * m))), Et, T

    for n in (25, 50):
        for seed in range(3):
            I = full_instance(n, seed)
            R, Et, T = chain(I)
            say('n=%d seed=%d  E_total=%s  |e|=%s  int D~=%s : E_total-sum17 %s; J-(int D~+|e|) %s; J2 split %s; E_total-(core+gap+exc0+|e|^2/2m) %s; (3.1) %s; (4.1) %s; Phi chain %s'
                % (n, seed, f(Et), f(I.e.total()), f(I.Dtm.total()), *[('0' if R[k] == 0 else 'NONZERO ' + f(R[k])) for k in ('ident', 'J', 'J2', 'split', 'res31', 'res41', 'Phi')]))
            say('      false facts (not used): ' + ', '.join('%s %s' % (k, f(v)) for k, v in I.false_facts.items()))
            D.append(dict(n=n, seed=seed, **{k: str(v) for k, v in R.items()}, false_facts={k: float(v) for k, v in I.false_facts.items()}))
    # controls
    I = full_instance(50, 0, sum_p=Q(-1, 2))
    R, _, _ = chain(I)
    say('control sum p = -1/2 (n=50): ' + ', '.join('%s %s' % (k, '0' if v == 0 else 'NONZERO ' + f(v)) for k, v in R.items()))
    D.append(dict(control='sum p = -1/2', **{k: str(v) for k, v in R.items()}))
    ib, nc, ndel = grid_params(50)
    I = full_instance(50, 0, perturbY=ib + 2)
    R, _, _ = chain(I)
    say('control Y(b+2d) += 1/1000 (inside the range [b, 1+2dl+c) of the Y-equation): ' + ', '.join('%s %s' % (k, '0' if v == 0 else 'NONZERO ' + f(v)) for k, v in R.items()))
    D.append(dict(control='Y perturbed at b+2d', **{k: str(v) for k, v in R.items()}))
    I = full_instance(50, 0, ncomp=3)
    R, _, _ = chain(I)
    say('mixture of 3 filters (n=50): ' + ', '.join('%s %s' % (k, '0' if v == 0 else 'NONZERO ' + f(v)) for k, v in R.items()))
    D.append(dict(control='mixture 3', **{k: str(v) for k, v in R.items()}))
    JS['D'] = D

    # ------------------------------------------------------------------ E. smallv 3.1
    say('\n== E. smallv 3.1: regrouping, expectation forms, and the 2V int Q dnu representations (budB 3.3) ==')
    E_ = []
    for n in (25, 50):
        for seed in range(3):
            I = free_instance(n, seed, kmode='eta')
            xs = list(range(1, I.ib))
            rg = I.smallv_regroup(xs)
            ex = I.smallv_expectations(xs)
            nu = I.nu_representation(xs)
            ok_rg = all(v == 0 for v in rg)
            ok_ex = ex['T5'] == 0 and all(v == 0 for v in ex['T4'] + ex['T6'] + ex['Jb'])
            ok_nu = nu['sum nu - 1'] == 0 and all(a == 0 and b == 0 for a, b in nu['a1 q, a1 al KY']) and nu['-<q,h^>'] == 0 and nu['-al(k*Psi6)(0)'] == 0
            say('n=%d seed=%d: regrouping %s; T4,T5,T6,Jb as expectations %s; nu-representations %s (V = %s)'
                % (n, seed, 'all 0' if ok_rg else 'NONZERO', 'all 0' if ok_ex else 'NONZERO', 'all 0' if ok_nu else 'NONZERO', f(nu['V'])))
            E_.append(dict(n=n, seed=seed, regroup=ok_rg, expectations=ok_ex, nu=ok_nu))
    # controls for the regrouping
    for name, kw, n in (('k not even', dict(kodd=Q(1, 50), kmode='eta'), 50), ('filter too wide (KW(0) != 0), n=25 ndel+1', dict(wide=1, kmode='eta'), 25),
                        ('Y nonzero on [0,b)', dict(Ymode='pos', kmode='eta'), 50)):
        I = free_instance(n, 0, **kw)
        rg = I.smallv_regroup(list(range(1, I.ib)))
        extra = ''
        if 'wide' in kw:
            extra = '  (a0 KW(0) = %s)' % f(I.a0 * I.KW.at(0))
        say('control %-45s regrouping residuals: %s%s' % (name, ', '.join(f(v) for v in rg), extra))
        E_.append(dict(control=name, regroup=[str(v) for v in rg]))
    JS['E'] = E_
    say('\nPart 1 time %.1f s' % (time.time() - t0))
    with open(os.path.join(OUT, 'part1.txt'), 'w') as fh:
        fh.write('\n'.join(LOG) + '\n')
    with open(os.path.join(OUT, 'part1.json'), 'w') as fh:
        json.dump(JS, fh, indent=1, default=str)


if __name__ == '__main__':
    main()
