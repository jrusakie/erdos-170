# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/run_part2.py -- Part 2: the sign steps of budB-01 3.2 (Jb, J1, S13, c_f, G6, G15) and 4.2-4.3 (G-e, e-e, cubic) on exact random
instances satisfying their hypotheses (every hypothesis checked exactly), the aggregated forms (3.4) and (4.3)-(4.4), instances coming from a
feasible mu1 (a1 e <= sigma), and counterexamples when one hypothesis is dropped (random search, then hand-built instances).
Output: data/expchk/part2.txt and part2.json.   Run from the work directory:  python3 code/expchk/run_part2.py
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pf import Q, Z
from ineq import ineq_instance, hypotheses, lemmaP_checks, checks, aggregated
from feasible import feasible_instance
import targeted

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'expchk')
os.makedirs(OUT, exist_ok=True)
LOG = []
JS = {}


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


def fam(key):
    return key.split(' x=')[0].split(' t=')[0]


def f(q):
    return '%.3e' % float(q) if q != 0 else '0'


class Stats:
    def __init__(s):
        s.n_inst = 0; s.n_checks = 0; s.fail = []; s.minm = {}; s.minrel = {}; s.cnt = {}; s.agg_gap = None; s.agg_exc = None; s.agg_rel = [None, None]

    def add(s, tag, I, e0, e2, C, A):
        s.n_inst += 1
        for k, (a, b) in C.items():
            s.n_checks += 1
            F = fam(k); m = a - b
            if m < 0:
                s.fail.append((tag, k, float(m)))
            s.cnt[F] = s.cnt.get(F, 0) + 1
            if F not in s.minm or m < s.minm[F]:
                s.minm[F] = m
            den = abs(a) + abs(b)
            if den != 0:
                rel = m / den
                if F not in s.minrel or rel < s.minrel[F]:
                    s.minrel[F] = rel
        for j, key in enumerate(('gap', 'exc')):
            a, b = A[key]
            m = a - b
            if m < 0:
                s.fail.append((tag, 'aggregated ' + key, float(m)))
            cur = s.agg_gap if j == 0 else s.agg_exc
            if cur is None or m < cur:
                if j == 0:
                    s.agg_gap = m
                else:
                    s.agg_exc = m
            den = abs(a) + abs(b)
            if den != 0:
                rel = m / den
                if s.agg_rel[j] is None or rel < s.agg_rel[j]:
                    s.agg_rel[j] = rel


def main():
    t0 = time.time()
    say('expchk Part 2 -- sign steps of budB 3.2 and 4.2-4.3 on exact discrete instances (fmpq). margin = lhs - rhs, must be >= 0.')
    # ------------------------------------------------------------------ A. random valid instances
    say('\n== A. random instances, every hypothesis of ineq.hypotheses true (checked exactly), Lemma P(i) checked exactly ==')
    st = Stats()
    plan = [(25, 200), (40, 60), (50, 60), (100, 6)]
    variants = [('M>=0', dict()), ('M signed (K, K_lam >= 0)', dict(Msigned=True)), ('mixture of 3 filters', dict(ncomp=3))]
    badH = []; badL = []
    for n, N in plan:
        for vname, kw in variants:
            if n == 100 and vname != 'M>=0':
                continue
            for seed in range(N):
                I, e0, e2 = ineq_instance(n, seed, **kw)
                H = hypotheses(I, e0, e2)
                if not all(H.values()):
                    badH.append((n, vname, seed, [k for k, v in H.items() if not v]))
                    continue
                L = lemmaP_checks(I)
                if any(v != 0 for v in L.values()):
                    badL.append((n, vname, seed, {k: str(v) for k, v in L.items()}))
                C = checks(I, e0, e2)
                A = aggregated(I, e0, e2)
                st.add((n, vname, seed), I, e0, e2, C, A)
        say('  n=%d done (%d instances so far, %.1f s)' % (n, st.n_inst, time.time() - t0))
    say('instances: %d; individual checks: %d; hypotheses not all true (skipped): %d; Lemma P(i) nonzero: %d; FAILURES: %d'
        % (st.n_inst, st.n_checks, len(badH), len(badL), len(st.fail)))
    for x in st.fail[:20]:
        say('  FAILURE', x)
    say('%-34s %8s %12s %12s' % ('family', '#checks', 'min margin', 'min rel.'))
    for F in sorted(st.cnt):
        say('%-34s %8d %12s %12s' % (F, st.cnt[F], f(st.minm[F]), f(st.minrel.get(F, Z))))
    say('aggregated gap form (3.4): min margin %s (rel %s);  aggregated excess form (4.3)-(4.4): min margin %s (rel %s)'
        % (f(st.agg_gap), f(st.agg_rel[0]), f(st.agg_exc), f(st.agg_rel[1])))
    JS['A'] = dict(instances=st.n_inst, checks=st.n_checks, failures=st.fail, skipped=badH, lemmaP_nonzero=badL,
                   min_margin={F: float(v) for F, v in st.minm.items()}, min_rel={F: float(v) for F, v in st.minrel.items()},
                   agg_gap=float(st.agg_gap), agg_exc=float(st.agg_exc))

    # ------------------------------------------------------------------ B. feasible mu1
    say('\n== B. instances from a feasible mu1 (canonical split; a1 e <= sigma, e0 = sigma([b,1])/a1, e2 = sigma([2b-2dl,1])/a1) ==')
    st2 = Stats(); FB = []
    for n, N in ((25, 40), (50, 20)):
        for seed in range(N):
            I, e0, e2, fa = feasible_instance(n, seed, ncomp=1 + seed % 2)
            H = hypotheses(I, e0, e2)
            C = checks(I, e0, e2); A = aggregated(I, e0, e2)
            st2.add((n, seed), I, e0, e2, C, A)
            FB.append(dict(n=n, seed=seed, all_hyp=all(H.values()), false=[k for k, v in H.items() if not v], min_sigma=float(fa['min_sigma']),
                           a1e_le_sigma=fa['a1e_le_sigma'], e_ge_0=fa['e_ge_0'], u_below_1_over_a1=fa['u_lt_max'], gamma=float(fa['gamma']),
                           abs_e=float(fa['abs_e']), e0=float(fa['e0']), e2=float(fa['e2'])))
    nall = sum(1 for x in FB if x['all_hyp'] and x['a1e_le_sigma'] and x['min_sigma'] >= 0)
    say('instances %d, all hypotheses true and a1 e <= sigma exactly in %d; points with u < 1/a1: %d in total; checks %d, FAILURES %d'
        % (len(FB), nall, sum(x['u_below_1_over_a1'] for x in FB), st2.n_checks, len(st2.fail)))
    say('min sigma over all lags and instances: %s;  |e| in [%s, %s],  e0/|e| in [%s, %s]'
        % (f(min(x['min_sigma'] for x in FB)), f(min(x['abs_e'] for x in FB)), f(max(x['abs_e'] for x in FB)),
           f(min(x['e0'] / x['abs_e'] for x in FB)), f(max(x['e0'] / x['abs_e'] for x in FB))))
    say('aggregated gap min margin %s, excess min margin %s' % (f(st2.agg_gap), f(st2.agg_exc)))
    JS['B'] = dict(instances=FB, failures=st2.fail, checks=st2.n_checks)

    # ------------------------------------------------------------------ C. counterexamples
    say('\n== C. one hypothesis dropped: first violation found (random search over seeds; n = 25, then n = 50) ==')
    search = [('Jb', ['u_neg', 'K_neg', 'coef_neg']), ('J1', ['u_big', 'Kt_neg', 'c1_neg']), ('S13', ['u_neg', 'Kt_neg', 'k_neg']),
              ('c_f: int c_f dG >= -gam|F|^2', ['G_signed', 'Lam_dec', 'Lam_rand']), ('|c_f(x)|<=s0^-x|F|^2', ['Lam_dec', 'Lam_rand']),
              ('G6', ['W_nonmono', 'K_neg', 'G_signed']), ('G15', ['u_neg', 'g_at0', 'G_signed', 'Kt_neg']),
              ('G-e KW', ['G_signed', 'e_signed']), ('G-e g', ['u_neg', 'G_signed', 'e_signed', 'Kt_neg']),
              ('e-e KW', ['e_signed', 'e0_small']), ('e-e g', ['e_signed', 'e2_small', 'u_neg', 'g_at0']),
              ('|refl(t)|<=ch|F|^2', ['Lam_rand', 'Lam_dec']), ('|c_f(t)|<=s0^-t|F|^2', ['Lam_dec', 'Lam_rand']), ('|c_f(t)|<=s0^-b|F|^2', ['Lam_dec']),
              ('cubic', ['e_signed', 'Lam_dec', 'Lam_rand']), ('cubic with e0,e2', ['e0_small', 'e2_small'])]
    CE = []
    say('%-24s %-10s -> %s' % ('step', 'dropped', 'first violation (n, seed, check, lhs-rhs, hypotheses false in that instance)'))
    for step, drops in search:
        for dr in drops:
            found = None
            for n, N in ((25, 200), (50, 60)):
                for seed in range(N):
                    try:
                        I, e0, e2 = ineq_instance(n, seed, drop=(dr,))
                    except RuntimeError:
                        continue
                    C = checks(I, e0, e2)
                    v = [(k, a - b) for k, (a, b) in C.items() if fam(k) == step and a < b]
                    if v:
                        k, m = min(v, key=lambda z: z[1])
                        H = hypotheses(I, e0, e2)
                        found = dict(n=n, seed=seed, check=k, violation=float(m), false=[h for h, x in H.items() if not x])
                        break
                if found:
                    break
            CE.append(dict(step=step, drop=dr, how='random', result=found))
            say('%-24s %-10s -> %s' % (step, dr, 'none found' if found is None else '(n=%d, seed %d, %s, %s, %s)' % (
                found['n'], found['seed'], found['check'], f(Q(0)) if found['violation'] == 0 else '%.3e' % found['violation'], found['false'])))
    say('\n== C2. hand-built instances (targeted.py) ==')
    for step, hyp, desc, builder in targeted.cases():
        I, e0, e2 = builder()
        C = checks(I, e0, e2)
        H = hypotheses(I, e0, e2)
        v = [(k, a - b, a, b) for k, (a, b) in C.items() if k.startswith(step) and a < b]
        false = [h for h, x in H.items() if not x]
        if v:
            k, m, a, b = min(v, key=lambda z: z[1])
            res = dict(check=k, violation=float(m), lhs=float(a), rhs=float(b))
        else:
            res = None
        CE.append(dict(step=step, drop=hyp, how='targeted', desc=desc, result=res, false=false))
        say('%-26s without %-26s: %s | false: %s\n      %s' % (step, hyp, 'NO VIOLATION' if res is None else '%s: lhs %s < rhs %s (diff %s)' % (
            res['check'], f(Q(0)) if a == 0 else '%.4e' % float(a), '%.4e' % float(b) if b != 0 else '0', '%.3e' % float(m)), false, desc))
    JS['C'] = CE
    say('\nPart 2 time %.1f s' % (time.time() - t0))
    with open(os.path.join(OUT, 'part2.txt'), 'w') as fh:
        fh.write('\n'.join(LOG) + '\n')
    with open(os.path.join(OUT, 'part2.json'), 'w') as fh:
        json.dump(JS, fh, indent=1, default=str)


if __name__ == '__main__':
    main()
