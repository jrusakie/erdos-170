# Erdos Problem 170, certificate package.  Piece matB: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matB/assemble.py -- the certificate of (C) at the four corners (matB-01 sections 3-4).  COMPUTER-CHECKED:
  * all scalars in arb (ball arithmetic), all Galerkin integrals from galrig.py / galphi.py (arb balls, radii <= 1e-31);
  * float64 assembly of the n x n matrices with an a-priori ENTRYWISE rounding bound  |M_exact - M~| <= gamma_K * |M|_abs + r_E  (standard model,
    K = 60 operations per entry is a generous count), hence  ||M_exact - M~||_2 <= max row sum of the bound;
  * positive semidefiniteness by an own unblocked Cholesky (numba, no fastmath) with Demmel's backward error bound:
    if fl-Cholesky of H runs to completion then  lambda_min(H) >= -gamma_{n+1}/(1-gamma_{n+1}) tr(H);
  * matrix products (K1^T K1) by an own triple loop (error <= gamma_n |K1|^T |K1|).
numpy.linalg.eigvalsh is used ONLY to choose the parameters (m, s1, s2, s3); it is not part of the proof."""
import sys, json, math, time
import numpy as np, numba
sys.path.insert(0, 'code/refaudit')
from data import *
OUT = 'data/matB/'
ctx.prec = 200
uu = 2.0 ** -53
def gam(k): return k * uu / (1 - k * uu)
def U(x): y = float(arb(x).upper()); return y + 4 * uu * abs(y) + 1e-300          # float >= x
def Lo(x): return float(arb(x).lower()) * (1 - 4 * uu * np.sign(float(arb(x).lower()))) - 1e-300
MSTAR = arb('1.561017821103299203438135867850355403581919') + arb(0, arb('1e-40'))
CORNERS = [(fmpq(6219, 10000), fmpq(-48, 10000)), (fmpq(6219, 10000), fmpq(71, 10000)), (fmpq(6303, 10000), fmpq(-48, 10000)), (fmpq(6303, 10000), fmpq(71, 10000))]

@numba.njit(cache=True)
def chol_ok(H):
    """unblocked Cholesky H = L L^T in float64; returns -1 on success, else the failing pivot"""
    n = H.shape[0]; Lm = np.zeros((n, n))
    for j in range(n):
        s = H[j, j]
        for k in range(j): s -= Lm[j, k] * Lm[j, k]
        if not (s > 0.0): return j
        d = np.sqrt(s); Lm[j, j] = d
        for i in range(j + 1, n):
            s2 = H[i, j]
            for k in range(j): s2 -= Lm[i, k] * Lm[j, k]
            Lm[i, j] = s2 / d
    return -1

@numba.njit(cache=True)
def gram(K):
    """K^T K by plain loops"""
    n = K.shape[0]; G = np.zeros((n, n)); KT = K.T.copy()
    for i in range(n):
        for j in range(i, n):
            s = 0.0
            for k in range(n): s += KT[i, k] * KT[j, k]
            G[i, j] = s; G[j, i] = s
    return G

def rowsum_bound(X):                                       # >= max_i sum_j |X_ij| (computed sums rounded up)
    return float(np.max(np.sum(np.abs(X), axis=1))) * (1 + gam(X.shape[0] + 2))

BUDGET = []                                                # one entry per positivity test
def psd_certify(Mt, Radn):
    """Mt: float symmetric matrix (the computed one), Radn >= ||M_exact - Mt||_2.  Returns (ok, sigma): if ok then M_exact >= 0."""
    n = Mt.shape[0]; tr = float(np.sum(np.abs(np.diag(Mt)))) * (1 + gam(n + 2))
    dchol = gam(n + 1) / (1 - gam(n + 1)) * (tr + n * 1.0)                    # tr(H) <= tr|Mt| + n*sigma (sigma << 1)
    dg = uu * (float(np.max(np.abs(np.diag(Mt)))) + 1.0)                     # rounding of the diagonal shift
    sigma = (Radn + dchol + dg) * 1.001
    H = Mt - sigma * np.eye(n)
    # the budget of (eq:coercivity-shift): required shift sigma_* = matrix error + trace term + rounding of the diagonal shift
    trs = float(np.trace(Mt)); need = (Radn + gam(n + 1) / (1 - gam(n + 1)) * trs + uu * float(np.max(np.diag(Mt)))) * (1 + 1e-12)
    ok = chol_ok(H) == -1
    BUDGET.append(dict(completed=ok, shift=sigma, required=need, trace=trs, matrix_error=Radn))
    return ok, sigma

if __name__ == '__main__':
    N = int(sys.argv[1]); SEL = [int(x) for x in sys.argv[2].split(',')]
    R1 = fmpq(41, 1000); MU1 = fmpq(1); MU2 = fmpq(1, 4)
    if len(sys.argv) > 5: R1, MU1, MU2 = fmpq(*map(int, sys.argv[3].split('/'))), fmpq(*map(int, sys.argv[4].split('/'))), fmpq(*map(int, sys.argv[5].split('/')))
    t0 = time.time(); D = load(); bq = D.b; t = (1 - bq) / N; k1 = int(math.ceil(float(fmpq(55, 1000) / t) - 1e-12)); L = bq - k1 * t; nc = N + 2 * k1; n = 2 * nc
    G = np.load(OUT + 'gal_N%d_all.npz' % N); PH = np.load(OUT + 'phi_N%d.npz' % N); PJ = json.load(open(OUT + 'phi_N%d.json' % N)); CR = json.load(open(OUT + 'crude_N%d.json' % N))
    lam = arb(4); l0 = arb(fmpq(55, 1000)); m_ = MSTAR; c1 = 1 / (2 * m_ * l0); eb = (lam * bq).exp(); pi = arb.pi(); tp = arb(t) / (2 * pi)
    ke = arb(fmpq(95, 100)).sqrt().cos() ** 2
    cen = [L + (p * 2 + 1) * t / 2 for p in range(nc)]
    ew = np.repeat([float((-lam * arb(c) / 2).exp()) for c in cen], 2)      # e^{-lam c_p/2} per basis index (rel. error <= u)
    eh = np.array([float((lam * arb(c) / 2).exp()) for c in cen])            # e^{+lam c_p/2} per cell
    P_, Q_ = np.indices((nc, nc)); Dd = P_ - Q_; AD = np.abs(Dd); low = (Dd >= 0)[..., None, None]
    def blk(B): return B.transpose(0, 2, 1, 3).reshape(n, n)
    def toep_sym(E): return blk(np.where(low, E[AD], E[AD].transpose(0, 1, 3, 2)))
    def toep_full(E): return blk(E[Dd + nc - 1])
    Sg = np.array([[1., -1.], [-1., 1.]])
    def toep_odd(E): return blk(np.where(low, E[AD], -Sg * E[AD]))
    def hankX(E): return blk(E[P_ + Q_] * (eh[P_] / eh[Q_])[..., None, None])
    WW = np.outer(ew, ew)
    rE = max(float(np.max(G[k])) for k in G.files if k.endswith('_rad'))      # max radius of all E entries
    # ---------------- the fixed matrices
    cV = float(c1 * eb); cY = float(eb / (2 * l0))
    Mv = cV * WW * toep_sym(G['V_mid']); My = cY * WW * toep_sym(G['Y_mid']); Mb = toep_sym(G['B_mid']); Mk = toep_sym(G['K_mid']); M3 = toep_sym(G['K3_mid'])
    Xh = hankX(G['Hh_mid']); Mh = .5 * (Xh + Xh.T); Xp = hankX(G['Hp_mid']); Mp = .5 * (Xp + Xp.T)
    a1v = PH['a1_mid']; a2v = PH['a2_mid']
    print('N %d n %d t %.6f  assembled (%.1f s); max E radius %.1e' % (N, n, float(t), time.time() - t0, rE), flush=True)
    # radius of the E data, scaled by the largest weight (cV, cY <= 20, e^{lam(c_p-c_q)/2} <= e^2, ...): spectral bound n * max entry
    wmax = max(cV, cY) * float(np.max(WW)) + float(np.max(eh) / np.min(eh)) + 1.
    rEspec = n * rE * wmax * 10 + n * float(max(np.max(PH['a1_rad']), np.max(PH['a2_rad']))) * 4
    # ---------------- res+ : upper bound of lambda_max(B on L^2(I'))
    lS = float(np.linalg.eigvalsh(Mb)[-1]); lt = lS + 1e-9
    RadB = rowsum_bound(gam(60) * np.abs(Mb)) + rEspec
    ok, sg = psd_certify(lt * np.eye(n) - Mb, RadB + uu * lt)
    assert ok, 'res certification failed'
    budget_res = BUDGET.pop()
    tauB = arb(CR['tauB']); lta = arb(lt)
    resp = (lta + tauB) / 2 + (((lta - tauB) / 2) ** 2 + tauB ** 2).sqrt()       # lambda_max of [[lt, tauB],[tauB, tauB]]
    print('lambda_max(Gal B) <= %.9f (certified) ; tau_B <= %.3e ; res+ = %.9f' % (lt, CR['tauB'], U(resp)), flush=True)
    perp = [arb(PJ['perp1_upper']) * (1 + 1e-12), arb(PJ['perp2_upper']) * (1 + 1e-12)]
    results = {}
    for ci in SEL:
        a1q, alq = CORNERS[ci]; tc = time.time(); a1 = arb(a1q); al = arb(alq); key = '%s,%s' % (float(a1q), float(alq)); fa1, fal = float(a1q), float(alq)
        mu = [arb(MU1), arb(MU2)]; fmu = [float(MU1), float(MU2)]
        # ---- K1 = regular part of d/dx C_r, Galerkin matrix and its norm
        XHd = hankX(G['Hh1_mid']); XPd = hankX(G['Hp1_mid'])
        K1 = cV * WW * toep_full(G['V1_mid']) + fal * cY * WW * toep_full(G['Y1_mid']) + toep_odd(G['B1_mid']) / (2 * fa1) \
             + (Xh - Xh.T) + .5 * (XHd + XHd.T) + fal * ((Xp - Xp.T) + .5 * (XPd + XPd.T))          # (lam/2)*(1/2)(X - X^T) = X - X^T for lam = 4
        K1a = cV * WW * np.abs(toep_full(G['V1_mid'])) + abs(fal) * cY * WW * np.abs(toep_full(G['Y1_mid'])) + np.abs(toep_odd(G['B1_mid'])) / (2 * fa1) \
              + np.abs(Xh) + np.abs(Xh.T) + .5 * (np.abs(XHd) + np.abs(XHd.T)) + abs(fal) * (np.abs(Xp) + np.abs(Xp.T) + .5 * (np.abs(XPd) + np.abs(XPd.T)))
        RK = gam(60) * K1a; RKn = math.sqrt(rowsum_bound(RK) * rowsum_bound(RK.T)) + rEspec
        Gm = gram(K1); dG = gam(n) * float(np.sum(K1a * K1a)) * (1 + gam(n + 2))        # || |K1|^T |K1| ||_2 <= ||K1a||_F^2
        s2n = float(np.linalg.eigvalsh(Gm)[-1]); s2 = s2n * (1 + 1e-9) + 1e-12
        ok, _ = psd_certify(s2 * np.eye(n) - Gm, dG + uu * s2)
        assert ok, 'K1 norm certification failed'
        budget_K1 = BUDGET.pop()
        K1n = arb(s2).sqrt() + arb(RKn) + arb(CR['corners'][key]['crude_K1'])
        Jn = arb(CR['corners'][key]['J'])
        tau = tp * (K1n + Jn)
        # ---- the operator pieces at this corner
        c0 = a1 * ke - resp / (2 * a1) - arb(R1)
        A = fa1 * Mk + Mv + fal * My + Mh + fal * Mp + Mb / (2 * fa1) - fmu[0] * np.outer(a1v, a1v) - fmu[1] * np.outer(a2v, a2v)
        Aabs = fa1 * np.abs(Mk) + np.abs(Mv) + abs(fal) * np.abs(My) + np.abs(Mh) + abs(fal) * np.abs(Mp) + np.abs(Mb) / (2 * fa1) \
               + fmu[0] * np.abs(np.outer(a1v, a1v)) + fmu[1] * np.abs(np.outer(a2v, a2v))
        Gp = (float(tp) ** 2 * fa1 ** 2) * M3; Gpa = np.abs(Gp)
        lamT = float(np.linalg.eigvalsh(A)[0]) + float(c0.mid())
        fc0 = float(c0.mid()); ftau = float(tau.mid()); fp = [float(perp[0].mid()), float(perp[1].mid())]
        def build(i1, i2, i3):                                  # i = 1/s ; returns the matrix part without c0 - m
            return A - Gp / i1 - (ftau ** 2 / i2) * np.eye(n) - sum(fmu[k] ** 2 * fp[k] / i3[k] * np.outer(v, v) for k, v in enumerate((a1v, a2v)))
        def scal(i1, i2, i3): return fc0 - ftau - i1 - i2 - sum(fmu[k] * fp[k] + i3[k] for k in range(2))
        best = None
        for i1 in (.003, .005, .007, .009):
            for i2 in (.008, .011, .014, .018):
                for i3 in ((2e-4, 2e-4), (5e-4, 5e-4), (1e-3, 1e-3)):
                    em = float(np.linalg.eigvalsh(build(i1, i2, i3))[0]) + fc0; es = scal(i1, i2, i3); v = min(em, es)
                    if best is None or v > best[0]: best = (v, i1, i2, i3, em, es)
        # local refinement (coordinate search)
        v0, i1, i2, i3, em, es = best; step = [.0015, .002]
        for it in range(10):
            improved = False
            for d1, d2 in ((step[0], 0), (-step[0], 0), (0, step[1]), (0, -step[1])):
                j1, j2 = i1 + d1, i2 + d2
                if j1 <= 0 or j2 <= 0: continue
                em2 = float(np.linalg.eigvalsh(build(j1, j2, i3))[0]) + fc0; es2 = scal(j1, j2, i3); v2 = min(em2, es2)
                if v2 > v0: v0, i1, i2, em, es, improved = v2, j1, j2, em2, es2, True
            if not improved: step = [step[0] / 2, step[1] / 2]
        # ---- certification at the chosen parameters (exact rationals for 1/s)
        q1, q2 = fmpq(round(i1 * 1e6), 10 ** 6), fmpq(round(i2 * 1e6), 10 ** 6); q3 = [fmpq(round(x * 1e7), 10 ** 7) for x in i3]
        f1, f2, f3 = float(q1), float(q2), [float(x) for x in q3]
        tauU = arb(U(tau))                                       # the tau actually used (>= the bound); same value in matrix and scalar parts
        msc = c0 - tauU - arb(q1) - arb(q2) - sum((mu[k] * perp[k] + arb(q3[k]) for k in range(2)), arb(0))       # scalar condition (arb)
        Mm = build(f1, f2, f3)                                   # matrix part (float)
        Mabs = Aabs + Gpa / f1 + (U(tau) ** 2 / f2) * np.eye(n) + sum(fmu[k] ** 2 * U(perp[k]) / f3[k] * np.abs(np.outer(v, v)) for k, v in enumerate((a1v, a2v)))
        # the float parameters (ftau, fp, fc0) differ from the arb values: the matrix uses ftau^2/i2 and fp[k]; the exact condition needs
        # tau^2/i2 and perp_k: account for the difference in the radius (|ftau^2 - tau^2| etc.)
        dpar = abs(U(tau) ** 2 - ftau ** 2) / f2 + sum(fmu[k] ** 2 * abs(U(perp[k]) - fp[k]) / f3[k] * float(np.dot(v, v)) for k, v in enumerate((a1v, a2v)))
        Radn = rowsum_bound(gam(60) * Mabs) + rEspec + dpar * 1.01 + 2 * abs(U(tau) ** 2 - Lo(tau) ** 2) / f2
        lm = float(np.linalg.eigvalsh(Mm)[0])                    # matrix part: lambda_min(Mm) + c0 is the matrix margin
        mmat = lm - 2e-7                                          # certify  Mm - mmat I >= 0  (then matrix condition holds with m = c0 + mmat)
        ok, sg = psd_certify(Mm - mmat * np.eye(n), Radn + uu * abs(mmat))
        mcert_mat = c0 + arb(mmat) if ok else None
        mcert = None
        if ok:
            lowm = arb(Lo(mcert_mat)).min(arb(Lo(msc))) if True else None
            mcert = lowm - arb(CR['eps_model'])
        results[key] = dict(a1=fa1, alpha=fal, lam_min_T_numerical=lamT, c0=[Lo(c0), U(c0)], tau=U(tau), K1norm=U(K1n), Jnorm=U(Jn), sigma_K1_gal=math.sqrt(s2),
                            inv_s1=f1, inv_s2=f2, inv_s3=f3, matrix_margin=Lo(mcert_mat) if ok else None, scalar_margin=Lo(msc), certified=ok,
                            certified_margin=Lo(mcert) if ok else None, chol_shift=sg, radius_bound=Radn, K1_matrix_error=RKn, test_matrix=BUDGET.pop(), test_K1=budget_K1)
        print('a1 %.4f al %+.4f: lam_min(T) %.5f (numerical) | c0 %.5f tau %.5f (|K1| %.3f |J| %.3f) | 1/s1 %.4f 1/s2 %.4f 1/s3 %s | matrix %.5f scalar %.5f -> %s margin %.5f  (%.0f s)'
              % (fa1, fal, lamT, float(c0.mid()), U(tau), U(K1n), U(Jn), f1, f2, f3, Lo(mcert_mat) if ok else float('nan'), Lo(msc),
                 'CERTIFIED' if ok else 'FAILED', Lo(mcert) if ok else float('nan'), time.time() - tc), flush=True)
    tag = '' if len(sys.argv) <= 5 else '_' + '_'.join(a.replace('/', 'o') for a in sys.argv[3:6])
    fn = OUT + 'cert_N%d%s.json' % (N, tag)
    try: old = json.load(open(fn))
    except Exception: old = dict(corners={})
    old.update(dict(N=N, n=n, R1=float(R1), mu1=float(MU1), mu2=float(MU2), res_plus=U(resp), lamS=lt, tauB=CR['tauB'], eps_model=CR['eps_model'], test_res=budget_res))
    old['corners'].update(results); json.dump(old, open(fn, 'w'), indent=1)
    print('total %.0f s' % (time.time() - t0))
