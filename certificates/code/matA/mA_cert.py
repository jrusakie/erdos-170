# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_cert.py -- the certificate of inequality (C) (main-05 section 6) at the four corners.   usage: mA_cert.py N [R1 mu1 mu2]
Inputs (all produced by matA scripts): gal_N.json (Galerkin data, arb), phi_N.json (rank-two vectors, arb), hs_N.json (HS bound, jumps), Y.json.
Theorem used ([matA-01] section 3): with S = cell functions, P its projection, Q = 1-P on L2(I'),
   A = P T P (matrix),  B = Q T P,  D = Q T Q >= gamma Q,   |B u|^2 <= <u, [X_K/p1 + beta^2/p2 + M_R/p3] u>,
   if gamma > eps and A - eps - [X_K/p1 + beta^2/p2 + M_R/p3]/(gamma-eps) >= 0 then T >= eps on L2(I').
Positivity of the final matrix: float64 Cholesky of (M - s I) and the a-priori bound |L L^T - (M - sI)| <= |D| + u|D| + gamma_n |L||L|^T + u|diag|."""
import sys, json, math, time
sys.path.insert(0, 'code/matA')
import numpy as np
from fractions import Fraction
import mA_load
from mA_mm import mm, SUFFIX
U = 2.0**-53
OUT = 'data/matA/'

def rowsum_norm(E):
    """larger one of the maximal row sum and the maximal column sum: bounds the operator norm also if E is not symmetric"""
    E = np.abs(E); return float(max(np.max(np.sum(E, 1)), np.max(np.sum(E, 0))))

def verified_psd(M, EM, s=None):
    """True if every symmetric matrix within operator-norm distance EM of the float matrix M is >= 0. Returns (ok, slack)"""
    n = M.shape[0]
    if s is None: s = 2 * EM + 64 * n * U * float(np.max(np.abs(np.diag(M))))
    Ms = M.copy(); Ms[np.diag_indices(n)] -= s
    try: L = np.linalg.cholesky(Ms)
    except np.linalg.LinAlgError: return False, -1.
    LLt = mm(L, L.T); Dd = LLt - Ms; La = np.abs(L); LL = mm(La, La.T)
    gn = (n + 2) * U / (1 - (n + 2) * U)
    Ebound = np.abs(Dd) * (1 + U) + gn * LL * (1 + 2 * gn) + U * np.diag(np.abs(np.diag(Ms)))
    nD = rowsum_norm(Ebound) * (1 + 4 * n * U)
    slack = s - nD - EM
    return slack > 0, slack

def main(N, R1=0.041, mu=(1.0, 0.25), verbose=True):
    T0 = time.time(); L = mA_load.load(N); n, t = L['n'], L['t']
    phi = json.load(open(OUT + 'phi_%d.json' % N)); HS = json.load(open(OUT + 'hs_%d.json' % N)); Yj = json.load(open(OUT + 'Y.json'))
    p1 = np.array(phi['p1']); p2 = np.array(phi['p2']); p1m, p1r = p1[:, 0], p1[:, 1] + U * np.abs(p1[:, 0]); p2m, p2r = p2[:, 0], p2[:, 1] + U * np.abs(p2[:, 0])
    s11 = phi['Pphi1sq']; s22 = phi['Pphi2sq']; s12 = phi['Pphi12']
    # radii + conversion of the arb midpoints to double (u/2 |mid|); 1 - s11[0] is exact (Sterbenz), the -8U in gamma covers the rest
    s11 = [s11[0], s11[1] + U * abs(s11[0])]; s22 = [s22[0], s22[1] + U * abs(s22[0])]; s12 = [s12[0], s12[1] + U * abs(s12[0])]
    q11u = 1 - (s11[0] - s11[1]); q22u = 1 - (s22[0] - s22[1]); q12m = -s12[0]; q12r = s12[1]
    q11m, q22m = 1 - s11[0], 1 - s22[0]
    ke_m, ke_r = L['ke']; tpi = t / math.pi * (1 + 4 * U)
    # ---- res: verified upper bound of the top eigenvalue of the B operator on L2(I')
    Bm, Be = L['B']; evB = np.linalg.eigvalsh(Bm); rhoG = evB[-1] + 1e-9
    ok, sl = verified_psd(rhoG * np.eye(n) - Bm, rowsum_norm(Be) + 2 * U * rhoG)
    assert ok, 'res verification failed'
    betaB = tpi * (HS['B']['HS'] + 2 * HS['B']['jump'])
    res_up = (rhoG + betaB**2 / (rhoG - betaB)) * (1 + 8 * U)
    if verbose: print('N %d n %d t %.4e: res: lambda_max(PBP) %.7f (verified <= %.7f), beta_B %.2e => res <= %.7f   [%.0fs]' % (N, n, t, evB[-1], rhoG, betaB, res_up, time.time() - T0), flush=True)
    # ---- K_s coupling matrix  X = Gram - Ks Ks  (|Q K_s u|^2 = <u, X u>)
    import mA_Ks
    Ks, Kse = L['Ks']; X, EX = mA_Ks.gram_minus_Ks2(N, Ks, Kse, verbose=verbose)
    V, Ve = L['V']; Ym, Yme = L['Y']; H, He = L['H']; Pm, Pe = L['P']
    dY = Yj['dY']; Ex2 = math.exp(4 * 0.0551) / 4 * 1.001                 # |E|^2 = int_{I'} e^{-lam(x-b)} dx <= e^{lam Jt}/lam
    results = {}
    for (a1s, als) in [('0.6219', '-0.0048'), ('0.6219', '0.0071'), ('0.6303', '-0.0048'), ('0.6303', '0.0071')]:
        a1, al = float(Fraction(a1s)), float(Fraction(als)); key = '%s,%s' % (a1s, als); hs = HS['corners'][key]
        betaC = tpi * (hs['HS_upper'] + hs['Jsum']) * (1 + 8 * U)
        scal = a1 * ke_m - res_up / (2 * a1) - R1
        scal_err = a1 * ke_r + 8 * U * (abs(a1 * ke_m) + res_up / (2 * a1) + R1)
        gamma = scal - scal_err - betaC - (mu[0] * q11u + mu[1] * q22u) - 8 * U
        A = V + a1 * Ks + H + al * Pm + Bm / (2 * a1) + al * Ym - mu[0] * np.outer(p1m, p1m) - mu[1] * np.outer(p2m, p2m)
        A[np.diag_indices(n)] += scal
        EA = (Ve + a1 * Kse + He + abs(al) * Pe + Be / (2 * a1) + abs(al) * Yme
              + mu[0] * (np.outer(np.abs(p1m), p1r) + np.outer(p1r, np.abs(p1m)) + np.outer(p1r, p1r))
              + mu[1] * (np.outer(np.abs(p2m), p2r) + np.outer(p2r, np.abs(p2m)) + np.outer(p2r, p2r))
              + 16 * U * (np.abs(V) + a1 * np.abs(Ks) + np.abs(H) + abs(al) * np.abs(Pm) + np.abs(Bm) / (2 * a1) + abs(al) * np.abs(Ym)
                          + mu[0] * np.outer(np.abs(p1m), np.abs(p1m)) + mu[1] * np.outer(np.abs(p2m), np.abs(p2m))))
        EAn = rowsum_norm(EA) + scal_err
        XK = (a1 * a1) * X; EXK = a1 * a1 * EX + 4 * U * rowsum_norm(XK)
        Wm = np.stack([mu[0] * p1m, mu[1] * p2m], 1); Gq = np.array([[q11m, q12m], [q12m, q22m]])
        MR = mm(mm(Wm, Gq), Wm.T)
        # error of MR: |q|-radii and p-radii (tiny); bound crudely by the rowsum of an entrywise bound
        Wr = np.stack([mu[0] * p1r, mu[1] * p2r], 1); Gr = np.array([[s11[1], q12r], [q12r, s22[1]]])
        EMR = rowsum_norm(mm(mm(np.abs(Wm), Gr), np.abs(Wm).T) + 2 * mm(mm(np.abs(Wr), np.abs(Gq)), (np.abs(Wm) + np.abs(Wr)).T)) + 8 * U * rowsum_norm(MR) + 1e-30
        lamA = np.linalg.eigvalsh(A)[0]
        pert = abs(al) / (2 * 0.055) * dY * Ex2 + 1e-13           # ||T - T~||: Y~ vs Y, approximants vs exact functions ([matA-01] section 5)
        def build(eps, pw):
            Mx = A - (XK / pw[0] + MR / pw[2]) / (gamma - eps); Mx[np.diag_indices(n)] -= eps + betaC**2 / pw[1] / (gamma - eps)
            EM = EAn + (EXK / pw[0] + EMR / pw[2]) / (gamma - eps) + 16 * U * (rowsum_norm(Mx) + 1)
            return Mx, EM
        def chol_ok(Mx):
            try: np.linalg.cholesky(Mx); return True
            except np.linalg.LinAlgError: return False
        best = (-1., None)
        for pw in [(x, 0.97 - x, 0.03) for x in (0.15, 0.2, 0.25, 0.3, 0.35)]:
            lo, hi = 0., min(lamA, gamma)
            Mx, EM = build(lo, pw)
            if not chol_ok(Mx): continue
            for it in range(18):
                e = (lo + hi) / 2; Mx, EM = build(e, pw)
                if chol_ok(Mx): lo = e
                else: hi = e
            if lo > best[0]: best = (lo, pw)
        # rigorous verification at a slightly smaller eps
        eps_c = None; pw = best[1]; slack_c = EM_c = None
        if pw is not None:
            for shrink in (0.999, 0.99, 0.97, 0.9, 0.8, 0.6):
                e = best[0] * shrink - 2e-6
                Mx, EM = build(e, pw); ok, slack = verified_psd(Mx, EM)
                if ok: eps_c = e; slack_c = slack; EM_c = EM; break
        results[key] = dict(eps_Ttilde=eps_c, eps_T=(eps_c - pert) if eps_c is not None else None, pert=pert, lambda_min_A=lamA, gamma=gamma, betaC=betaC,
                            HS=hs['HS_upper'], Jsum=hs['Jsum'], pw=pw, res_up=res_up, EA=EAn, EX=EXK, EM=EM_c, chol_slack=slack_c)
        if verbose:
            print('  a1 %s al %+.4f: lambda_min(A) %.5f gamma %.5f beta_C %.5f (HS %.3f + J %.3f) |X_K| %.2e ; eps (float search) %.5f ; CERTIFIED T >= %s (pert %.1e) p=%s  [%.0fs]' % (
                a1s, al, lamA, gamma, betaC, hs['HS_upper'], hs['Jsum'], np.linalg.eigvalsh(XK)[-1], best[0],
                ('%.5f' % (eps_c - pert)) if eps_c is not None else 'FAILED', pert, pw, time.time() - T0), flush=True)
    return results

if __name__ == '__main__':
    N = int(sys.argv[1]); R1, m1, m2 = (map(float, sys.argv[2:5]) if len(sys.argv) > 4 else (0.041, 1.0, 0.25))
    res = main(N, R1, (m1, m2))
    json.dump(dict(N=N, R1=R1, mu=[m1, m2], corners=res), open(OUT + 'cert_%d_R%.4f_m%.3f_%.3f%s.json' % (N, R1, m1, m2, SUFFIX), 'w'), indent=1)
