# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/s/final_x.py -- final combination of the gap and excess budgets for small variance, V in [0, V_s], in ball arithmetic; e([.2,1]) <= e2 = 24125/10^8;
note [fix3s-01].  The extreme values are stored as decimals and, under "exact", as exact dyadic balls.  FIX3S_YFAC=2 doubles the Y terms of eps_E and lipE.
  * the joint bound is the exact rational A1G = 6328125/10^7, and the a1-interval of a cell is widened by 1e-30 (the decimal a0q differs from a*);
  * transfer to the exact functions: per-quantity bounds of transfer.py (TR_n, TR_C pointwise; TR_L, TR_E in L2; the factor (1 + eps_rel) on Q* for
    phi1*, phi2* versus phi1~, phi2~); the jump cost Jcost and the J1 smooth term use constants of the exact functions (window constants of the
    approximants on windows enlarged by .01, plus DEL1; w(b), Y(b+) as balls); the last gap cell is [.16, b~ + EBQ], the first excess cell is
    [b~ - EBQ, .1605], and the jump-cost distance is xi = max(0, b~ - EBQ - x_hi), so x in (b~, b*) is covered;
  * all inputs are read as exact balls (svbase.des); N1, <L_b,phi1>, N2 come from the coupling header (exact), not from decimals.
Inputs (all rigorous): data/fix3s/coup_gap.jsonl, coup_exc.jsonl (coup.py), funcs.json (funcs.py), filt.json (filt.py),
transfer.json (transfer.py).
For every x-cell of [0,b) (width 1/4000), every t-cell of [b,1] (width 1/2000) and every parameter cell of the budget box B
(alpha' cells of width 1e-4, gamma cells of width 2e-4; a1 = a0 + alpha' - gamma):
   n(x;nu)   >= n_low  := [A + alpha'B + alpha'^2 C]_cell + min_cell J1_0 - Jcost(b - x_hi) - eps_n,
   Q*(L_x)   <= Qg_up  := ( sqrt(Q*(L0_{x_e})) + (Lip_L d + Hol_L sqrt(d) + eps_L)/(2 sqrt r) )^2   (x_e = nearest grid point, d = half cell),
   C_e(t)    >= Ce_low := [Ca + alpha'Cb + alpha'^2 Cc]_cell - eps_C - costs,
   Q*_e(E_t) <= Qe_up  := ( sqrt(Q*_e(E0_{t_e})) + (Lip_E d + Hol_E sqrt(d) + eps_E)/(2 sqrt r_e) )^2,
uniformly in V in [0,V_s], in the cluster law (budB Lemma 2.1 setting) and in the filter (hypotheses (S),(F1),(P),(H1)-(H3) of the note).
Output: data/e2run/fix3s_finalx.json (_sens with FIX3S_H="h1,h2,h3"; _yfac2 with FIX3S_YFAC=2) and stdout."""
import sys, os, json, time
from flint import arb, fmpq, ctx
ctx.prec = 128
D = 'data/fix3s/'                 # e2run: fix3s's inputs, read only
DO = 'data/e2run/'                # e2run: outputs
sys.path.insert(0, 'code/fix3s')
from svbase import des, EBQ, ser                                    # e2run final_x: ser for exact storage
Q = fmpq
def ratq(s):
    neg = s.startswith('-'); s = s.lstrip('-'); i, _, f = s.partition('.'); q = fmpq(int(i + (f or '0')), 10 ** len(f or '0')); return -q if neg else q
def U(x): return arb(x).upper()
def Lo(x): return arb(x).lower()
def fq(s):
    n, d = s.split('/'); return fmpq(int(n), int(d))
Fj = json.load(open(D + 'funcs.json')); FL = json.load(open(D + 'filt.json')); TRJ = json.load(open(D + 'transfer.json'))['res']
from functools import lru_cache
def desI(v): return arb(des(v).str(17, radius=True)) if os.environ.get('FIX3S_INFLATE') == '1' else des(v)
@lru_cache(maxsize=None)
def F(k): return desI(Fj[k])
def TJ(k): return des(TRJ[k])
# ---------------- data (round2-spec 1-3) and reference constants
a0 = arb('0.62660077361009238625512363220770') + arb(0, 1) * arb('1e-31')
bq = None                                                       # exact b~ is read from the coupling files (last gap point)
b = arb('0.16019716051723549163') + arb(0, 1) * arb('1e-19')
LAM, L0, TH, KAP, CUT, DEL = arb(4), arb('0.055'), arb('0.95'), arb('1.3'), arb('0.05'), arb('0.055')
A1LO, A1HI, GMAX, A1G = ratq('.621922'), ratq('.630288'), ratq('.004416'), Q(6328125, 10 ** 7)     # fix3s (b): exact joint bound
E2MODE = os.environ.get('E2RUN_E2', 'new'); assert E2MODE in ('new', 'old')                       # e2run
E0, E2 = arb('5.9053e-4'), (arb(fmpq(24125, 10 ** 8)) if E2MODE == 'new' else arb('2.4124e-4'))   # e2run: corrected e2 = 24125/10^8 (fix3s: arb('2.4124e-4'))
RG, M1G, M2G = arb('0.010'), arb('0.5'), arb('0.2'); RE, M1E, M2E = arb('0.00894'), arb('0.3'), arb('0.05')
P2 = arb('11.6'); VS = TH * (L0 / 358) ** 2
MST = arb('1.561017821103299203438135867850355403582') + arb(0, 1) * arb('1e-38')
import os
H1F, H2F, H3F = arb(FL['H1']), arb(FL['H2']), arb(FL['H3'])     # filter hypotheses (H1)-(H3)
SENS = os.environ.get('FIX3S_H')                                  # sensitivity run: FIX3S_H="h1,h2,h3" (output final_sens.json)
if SENS: H1F, H2F, H3F = [arb(v) for v in SENS.split(',')]
INFL = os.environ.get('FIX3S_INFLATE') == '1'                     # attribution only: re-read every stored ball through smallv's 17-digit decimal printing
YFAC = int(os.environ.get('FIX3S_YFAC', '1'))                     # fix3s (a): 1 = exact count of the Yev term; 2 = smallv's conservative factor
assert YFAC in (1, 2)
# fix3s (c): per-quantity transfer bounds (transfer.py; valid for |alpha'| <= 1/100 and for both hypothesis lists)
TRn, TRC, TRL, TRE = TJ('TR_n'), TJ('TR_C'), TJ('TR_L') + arb('1e-29'), TJ('TR_E') + arb('1e-29')   # + 1e-29: b~-weights in eps_L, eps_E, Lip, Hol
ERG, ERE = TJ('eps_rel gap'), TJ('eps_rel excess'); THH, TWB, TYB, DEL1 = TJ('T_Hhat'), TJ('T w(b)'), TJ('T Y(b+)'), TJ('DEL1 (sup transfer of every window constant)')
SQG, SQE = (1 + ERG).sqrt(), (1 + ERE).sqrt()
def Lam(x): return L0 * (LAM * (arb(x) - b)).exp()
wb, Yb, pb = F('w(b)'), F('Y(b+)'), F('p(b+)')                   # approximant values (used where the delta trick keeps the approximant bound)
wbX = wb + arb(0, 1) * TWB; YbX = Yb + arb(0, 1) * TYB           # balls containing w*(b*), Y*(b*+)
PM = F('max p [b,b+.17]') + DEL1                                  # >= max p* on [b*, b*+.16]   (replaces p(b+) in S13, G15)
YM = -F('min Y [b,b+.12]') + DEL1                                 # >= max |Y*| on [b*, b*+.11] (replaces |Y(b+)| in G15)
# ---------------- moments of S ~ K, Z ~ k, T = S + Z (worst case V = V_s)
V = VS; s2 = P2 * V / TH; sS = s2.sqrt(); sT2 = s2 + 2 * V; sT = sT2.sqrt()
def Pt(sig2, xi):   # sup P(X >= xi) over symmetric X with E X^2 <= sig2
    return arb('0.5') if xi == 0 else (sig2 / (2 * xi * xi)).min(arb('0.5'))
def Et(sig2, xi):   # sup E(X - xi)_+
    return sig2.sqrt() / 2 if xi == 0 else (sig2 / (8 * xi)).min(sig2.sqrt() / 2)
# ---------------- filter-dependent coupling factors (per component; (H1)-(H3))
A1h, A2h, B3h = H1F, H2F, H3F
eLd = (LAM * DEL).exp()
EJ = (A1h * (A2h / 2 + eLd * B3h)).sqrt()          # |e_M(.-y0) w|_2 <= w(y0) EJ   (jump, weight variation included)
EK = (A2h * B3h * eLd).sqrt()                      # kink
EJ0 = (A1h * A2h / 2).sqrt(); EK0 = (A2h * B3h).sqrt()   # without weight variation (used with max weights)
Ae = A1h + 2 * (2 * DEL).exp() * A2h               # int |M| e^{lam|u|/2}
def E1bound(V):
    """E1^2 >= sup_k int e^{lam|y|} e_k(y)^2 dy (k symmetric on (-c,c), E Z^2 = 2V): duality  <= 2 (mu V + int_0^c (e^{lam y}/4 - mu y)_+ dy)"""
    mu = 1 / (32 * V).sqrt(); g = lambda y: (LAM * y).exp() / 4 - mu * y
    assert bool(g(CUT) < 0)
    yl, yr = arb(0), arb('0.01')                   # root y1 of g in (0, .01): g decreasing there
    for _ in range(200):
        m = (yl + yr) / 2
        if bool(g(m) > 0): yl = m
        elif bool(g(m) < 0): yr = m
        else: break
    yl, yr = arb(yl.mid()), arb(yr.mid())
    while not bool(g(yl) > 0): yl = yl * (1 - arb('1e-30'))
    while not bool(g(yr) < 0): yr = yr * (1 + arb('1e-30'))
    I = ((LAM * yl).exp() - 1) / (4 * LAM) - mu * yl ** 2 / 2 + (yr - yl) * g(yl)
    # the second positive region (y2, inf) of g lies beyond c (g(c) < 0, g convex), so it is not reached (k is supported in (-c,c))
    return (2 * (mu * V + I)).sqrt()
E1 = E1bound(V)
EKk = ((LAM * CUT).exp() * V * (2 * V).sqrt() / 2).sqrt()     # |e^{lam|y|/2} eps_k|_2,  eps_k(y) = E(Z-|y|)_+
# weights
wo_b, wi_b, wi_1 = 1 / L0.sqrt(), L0.sqrt(), Lam(1).sqrt()
def l2w(lo, hi):   # (|Lam^{-1/2}|_{L2(b-lo, 1+hi)}, |Lam^{1/2}|_{...})
    o = ((LAM * lo).exp() - (-LAM * (1 - b + hi)).exp()) / (LAM * L0); i = L0 * ((LAM * (1 - b + hi)).exp() - (-LAM * lo).exp()) / LAM
    return o.sqrt(), i.sqrt()
no_I, ni_I = l2w(DEL, DEL); no_Id, ni_Id = l2w(2 * DEL, 2 * DEL)
wo_I, wi_I = 1 / Lam(b - DEL).sqrt(), Lam(1 + DEL).sqrt()           # max weights on I_.055
wo_Id, wi_Id = 1 / Lam(b - DEL - DEL - CUT).sqrt(), Lam(1 + 2 * DEL + CUT).sqrt()
# ---------------- side conditions used by the sign steps (note 3.2): checked here on the certified enclosures
# fix3s (c): checked for the EXACT functions on [b*, b* + d] (contained in [b~ - EBQ, b~ + d + .01]): approximant range on the enlarged window -+ DEL1
cond = {
  "min w'* on [b*,b*+.11] > 0 (KW nondecreasing on [0,b), G6)": bool(F("min w' [b,b+.12]") - DEL1 > 0),
  "min p* on [b*,b*+.16] > 0 (h^_+ <= alpha'_+ PM + H1 (r-b))": bool(F('min p [b,b+.17]') - DEL1 > 0),
  'max Y* on [b*,b*+.11] < 0 (G15; |Y*| <= YM there)': bool(F('max Y [b,b+.12]') + DEL1 < 0),
  'W* > 0 on [b*,1.11] (excess costs)': bool(F('min W [b,1.11]') - DEL1 > 0),
}
assert all(cond.values()), cond
LW = F("max w' [b,b+.12]") + DEL1; H1c = (F("max h' [b,b+.17]") + DEL1).max(arb(0))      # exact-function window constants
# ---------------- n: smooth errors (generic perturbation lemma: E phi(x+X)-phi(x) <= S2 s^2/2 + sumK s/2 + sumJ/2)
def gen(key, sig2a, sig2b):   # two expectations (variances sig2a, sig2b)
    return F(key + ' S2') * (sig2a + sig2b) / 2 + F(key + ' sumK') * (sig2a.sqrt() + sig2b.sqrt()) / 2 + F(key + ' sumJ')
def eps_n(ap, a1, ga, d1, c1):
    aap = abs(ap)
    e = gen('Fh[-.11,b+.11]', s2, s2)                                                     # T1
    e += aap * gen('Wp[-.11,b+.11]', s2, s2)                                               # T4
    e += gen('P5h[-.16,.16]', sT2, s2) + aap * gen('P5p[-.16,.16]', sT2, s2)               # T5
    e += aap * (gen('P6h[-.16,b+.11]', s2, sT2) + aap * gen('P6p[-.16,b+.11]', s2, sT2))   # T6
    UbX = abs(wbX - ap * YbX)                                                               # |U_b*| (ball containing the exact value)
    e += UbX * ((F("sup|h'| [b,b+.27]") + aap * F("sup|p'| [b,b+.27]")) * s2 + (F('h sumJ (b,b+.27]') + aap * F('p sumJ [b,b+.27]')) * sS + 2 * THH)   # Jb (delta trick)
    # J1:  int rho Xi <= Xi(0)(1 + 2cosh(lam dl) s2) + (kappa/2) Xi_s'' s2 + (Lam(1) d1/2) kappa sS
    phim = abs(1 / a1 - 1 / a0) + (1 / a0 - F('min h [.72,1]') + DEL1).max(F('max h [.72,1]') + DEL1 - 1 / a0) + aap * (F('sup|p| [.72,1]') + DEL1)
    L1 = Lam(1); Xm = b * L1 * phim; X1 = 2 * L1 * phim; X2 = 2 * L1 * (LAM * phim + F("sup|h'| [.72,1]") + DEL1 + aap * (F("sup|p'| [.72,1]") + DEL1))
    Xs2 = eLd * (LAM ** 2 / 4 * Xm + LAM * X1 + X2)
    Xi0 = d1 * L0 / LAM * ((LAM * (1 - b)).exp() - (LAM * (1 - 2 * b)).exp())
    e += c1 * (Xi0 * 2 * (LAM * DEL).cosh() * s2 + KAP / 2 * Xs2 * s2 + L1 * d1 / 2 * KAP * sS)
    return e + TRn
def Jcost(xi, ap, a1, ga):
    app = ap.max(arb(0)); Ub = abs(wbX - ap * YbX); LU = (F("max w' [b,b+.17]") + DEL1 + abs(ap) * (F("sup|Y'| [b,b+.17]") + DEL1)).max(arb(0))   # fix3s (c)
    PT, ET, PS, ES = Pt(sT2, xi), Et(sT2, xi), Pt(s2, xi), Et(s2, xi)
    c = a1 * (Ub * PT + LU * ET)                                                        # T2 = -a1 E U(x+T)
    c += a1 * KAP * Lam(b) * (LAM * CUT).exp() * (app * PM * PT + H1c * ET)              # S13
    c += ga * (abs(wbX) * PS + LW * ES)                                                 # G6
    c += ga * ((KAP * Lam(b) * app * PM + app * YM) * PS + KAP * Lam(b) * H1c * ES)      # G15
    return c
# ---------------- coupling perturbations
def eps_L(ap):
    aap = abs(ap); c1 = 1 / a0 - ap / a0 ** 2; Ub = wb - ap * Yb
    D1 = EJ * (wo_b * (F('cp Wc sumJ') + aap * F('cp Yc sumJ')) + wi_Id * (F('cp hc sumJ') + aap * F('cp pc sumJ'))) \
       + EK * (wo_b * (F('cp Wc sumK') + aap * F('cp Yc sumK')) + wi_Id * (F('cp hc sumK') + aap * F('cp pc sumK'))) \
       + B3h / 2 * ((F('cp Wc S2') + aap * F('cp Yc S2')) * no_I + (F('cp hc S2') + aap * F('cp pc S2')) * ni_I)
    D1 = 2 * D1                                                                          # shifted and unshifted terms
    main = E1 * ((Ub * wo_b + aap * pb * wi_b) ** 2 + (c1 * wi_1) ** 2).sqrt()
    art = E1 * (wo_Id * ((F('cp W[b-.16,1.16] sumJ') - wb).max(arb(0)) + aap * (F('cp Y[b-.16,1.16] sumJ') - abs(Yb)).max(arb(0)))
               + wi_Id * ((F('cp h sumJ') - 1 / a0).max(arb(0)) + aap * (F('cp p sumJ') - pb - 1 / a0 ** 2).max(arb(0))))
    kin = EKk * (wo_Id * (F('cp W[b-.16,1.16] sumK') + aap * F('cp Y[b-.16,1.16] sumK')) + wi_Id * (F('cp h sumK') + aap * F('cp p sumK')))
    smo = V * ((F('cp W[b-.16,1.16] S2') + aap * F('cp Y[b-.16,1.16] S2')) * no_Id + (F('cp h S2') + aap * F('cp p S2')) * ni_Id)
    Dl = Ae * (main + art + kin + smo)
    return D1 + Dl + TRL, D1, Dl
def lipL(ap):
    aap = abs(ap)
    lip = (F("sup|W'| [b,1.11]") + aap * F("sup|Y'| [b,1.2]")) * no_I + (F("sup|h'| [b,1]") + aap * F("sup|p'| [b,1]")) * ni_I
    hol = aap * pb * wi_b + wo_b * (F('cp Wc sumJ') + aap * F('cp Yc sumJ')) + wi_Id * (F('cp hc sumJ') + aap * (F('cp pc sumJ') - pb).max(arb(0)))
    return lip, hol
def eps_E(ap):
    aap = abs(ap)
    yf = YFAC * aap                                                                       # fix3s (a): alpha' Yev(t-s) appears once (YFAC = 1)
    e = EJ0 * (wo_I * (F('cp We sumJ') + yf * F('cp Yev sumJ')) + 2 * wi_I * (F('cp h sumJ') + aap * F('cp p sumJ'))) \
      + EK0 * (wo_I * (F('cp We sumK') + yf * F('cp Yev sumK')) + 2 * wi_I * (F('cp h sumK') + aap * F('cp p sumK'))) \
      + B3h / 2 * ((F('cp We S2') + yf * F('cp Yev S2')) * no_I + 2 * (F('cp h S2') + aap * F('cp p S2')) * ni_I)
    return e + TRE
def lipE(ap):
    aap = abs(ap)
    yf = YFAC * aap
    lip = (F("sup|W'| [b,1.11]") + yf * F("sup|Y'| [b,1.2]")) * no_I + 2 * (F("sup|h'| [b,1]") + aap * F("sup|p'| [b,1]")) * ni_I
    hol = wo_I * (F('cp We sumJ') + yf * F('cp Yev sumJ')) + 2 * wi_I * (F('cp h sumJ') + aap * F('cp p sumJ'))
    return lip, hol
def eps_C(ap):
    aap = abs(ap); e = arb(0)
    for k, cf in (('Fh[b-.11,1.11]', arb(1)), ('zeta[b-.11,1.11]', aap), ('SpY[b-.11,1.11]', aap * aap)):
        e += cf * (F(k + ' S2') * s2 / 2 + F(k + ' sumK') * sS / 2 + F(k + ' sumJ') / 2)
    return e + TRC
# ---------------- Q* from the seven numbers
def load_coup(fn):
    out = []
    for line in open(D + fn):
        r = json.loads(line); out.append((fq(r['x']), {k: desI(v) for k, v in r.items() if k != 'x'}))
    out.sort(key=lambda z: z[0]); return out
HG, HE = json.load(open(D + 'coup_gap_header.json')), json.load(open(D + 'coup_exc_header.json'))
assert all(HG[k] == HE[k] for k in ('N1', 'Lbphi1', 'N2'))
N1, LB1, N2 = des(HG['N1']), des(HG['Lbphi1']), des(HG['N2'])        # fix3s (d): exact balls from coup.py
def Qstar(d, ap, r, m1, m2):
    c1 = (d['Af1'] + ap * d['Bf1']) / N1; c2 = (d['ALb'] + ap * d['BLb'] - LB1 * c1) / N2
    NN = d['AA'] + 2 * ap * d['AB'] + ap * ap * d['BB']
    w1 = 1 / (4 * r) - 1 / (4 * (r + m1)); w2 = 1 / (4 * r) - 1 / (4 * (r + m2))
    return (NN / (4 * r) - w1 * c1 * c1 - w2 * c2 * c2).max(arb(0)), c1, c2, NN
# ---------------- parameter cells
def param_cells(da=Q(1, 10000), dg=Q(2, 10000)):
    a0q = ratq('0.62660077361009238625512363220770')        # exact enough for cell bookkeeping; a0 enters as a ball below
    lo = A1LO - a0q - Q(1, 10 ** 12); hi = A1G - a0q + Q(1, 10 ** 12)
    cells = []; p = lo
    while p < hi:
        p1 = min(p + da, hi); g = Q(0)
        while g < GMAX:
            g1 = min(g + dg, GMAX)
            a1lo = max(a0q + p - g1 - Q(1, 10 ** 30), A1LO); a1hi = min(a0q + p1 - g + Q(1, 10 ** 30), A1HI)     # fix3s (b): |a0q - a*| < 1e-31
            if a1lo <= a1hi + Q(1, 10 ** 12): cells.append((p, p1, g, g1, a1lo, a1hi))
            g = g1
        p = p1
    return cells
def iv(lo, hi): return (arb(lo) + arb(hi)) / 2 + arb(0, 1) * (arb(hi) - arb(lo)) / 2
def run():
    t0 = time.time(); res = {'conditions': cond}
    pc = param_cells(); print('parameter cells: %d' % len(pc), flush=True)
    G = load_coup('coup_gap.jsonl'); X = [g[0] for g in G]; bq = X[-1]
    E = load_coup('coup_exc.jsonl'); T = [e[0] for e in E]
    assert len(X) == 642 and len(T) == 1681, (len(X), len(T))
    cA, cB, cC = [[desI(s) for s in Fj['cells'][k]] for k in 'ABC']
    eA, eB, eC = [[desI(s) for s in Fj['cells'][k]] for k in ('Ca', 'Cb', 'Cc')]
    RW, RH, RY = [[desI(s) + DEL1 for s in Fj['runmax'][k]] for k in ('W', 'h', 'Y')]       # fix3s (c): exact running maxima <= approximant + DEL1
    # fix3s (c): the cells of funcs.py are the grid cells, except [.16, b~+EBQ] (last gap cell) and [b~-EBQ, .1605] (first excess cell)
    GL = [fq(z) for z in Fj['gap_cells_lr']]; TL = [fq(z) for z in Fj['exc_cells_lr']]
    assert GL[:-1] == X[:-1] and GL[-1] == bq + EBQ and len(cA) == len(X) - 1, 'gap cells'
    assert TL[1:] == T[1:] and TL[0] == bq - EBQ and T[0] == bq and len(eA) == len(T) - 1, 'excess cells'
    assert all(bool(X[j + 1] - X[j] >= 2 * EBQ) for j in range(len(X) - 1)) and bool(T[1] - T[0] >= 2 * EBQ)   # half cell >= EBQ
    # alpha' values at cell ends -> Q* bounds at every grid point (convex in alpha': max over the two ends)
    aps = sorted(set([c[0] for c in pc] + [c[1] for c in pc]))
    epsL = {p: eps_L(arb(p)) for p in aps}; LL = {p: lipL(arb(p)) for p in aps}
    epsE = {p: eps_E(arb(p)) for p in aps}; LE = {p: lipE(arb(p)) for p in aps}
    p_ = aps[-1]; print('eps_L(alpha\'=%.6f) = %s (M-smoothing %s, Delta %s); E1 = %s; eps_E = %s' % (float(p_), epsL[p_][0].str(5), epsL[p_][1].str(5), epsL[p_][2].str(5), E1.str(6), epsE[p_].str(5)), flush=True)
    sqG = {}; sqE = {}
    for j, (x, d) in enumerate(G):
        for p in aps: sqG[(j, p)] = Qstar(d, arb(p), RG, M1G, M2G)[0].sqrt()
    for j, (t, d) in enumerate(E):
        for p in aps: sqE[(j, p)] = Qstar(d, arb(p), RE, M1E, M2E)[0].sqrt()
    print('Q* tables %.0f s' % (time.time() - t0), flush=True)
    sr, sre = 2 * RG.sqrt(), 2 * RE.sqrt()
    def Qg(j, p):     # bound of Q*(L_x) for x in cell j (between X[j], X[j+1]) at alpha' = p
        dd = arb(X[j + 1] - X[j]) / 2; lip, hol = LL[p]; pert = lip * dd + hol * dd.sqrt() + epsL[p][0]
        return max(U((SQG * sqG[(j, p)] + pert / sr) ** 2), U((SQG * sqG[(j + 1, p)] + pert / sr) ** 2))     # fix3s (c): phi*-factor
    def Qe(j, p):
        dd = arb(T[j + 1] - T[j]) / 2; lip, hol = LE[p]; pert = lip * dd + hol * dd.sqrt() + epsE[p]
        return max(U((SQE * sqE[(j, p)] + pert / sre) ** 2), U((SQE * sqE[(j + 1, p)] + pert / sre) ** 2))
    PC = []
    for (p0, p1, g0, g1, a1lo, a1hi) in pc:
        ap = iv(p0, p1); ga = iv(g0, g1); a1 = iv(a1lo, a1hi); al = a1 - a0
        c1 = 1 / a0 - ap / a0 ** 2; d1 = (ga + al * al / a1) / a0 ** 2
        PC.append((ap, ga, a1, c1, d1, eps_n(ap, a1, ga, d1, c1)))
    k_ = max(range(len(PC)), key=lambda k: float(U(PC[k][5]))); print('max eps_n = %s (cell %s)' % (PC[k_][5].str(5), pc[k_][:4]), flush=True)
    res['eps_n_max'] = PC[k_][5].str(6)
    ECs = [eps_C(PC[k][0]) for k in range(len(PC))]
    # ---------------- gap and C0
    worst = dict(ratio=arb(0)); minn = None; C0 = arb(0); C0at = None; nlb = None
    regions = [Q(0), Q(1, 50), Q(1, 20), Q(1, 10), Q(3, 20), Q(159, 1000), bq]; reg = {}
    for j in range(len(X) - 1):
        xa, xb = X[j], (X[j + 1] if j < len(X) - 2 else bq + EBQ)                       # fix3s (c): last cell extended to b~ + EBQ
        xiq = bq - EBQ - xb; xi = arb(xiq) if xiq > 0 else 0                              # b* - x >= b~ - EBQ - x_hi
        ex = (L0 / LAM) * ((LAM * (1 - b)).exp() - (LAM * (1 - arb(xb) - b)).exp())     # J1_0 = -c1 d1 ex(x), ex increasing in x
        for k, (p0, p1, g0, g1, a1lo, a1hi) in enumerate(pc):
            ap, ga, a1, c1, d1, en = PC[k]
            n0 = cA[j] + ap * cB[j] + ap * ap * cC[j] - c1 * d1 * ex
            nl = Lo(n0 - Jcost(xi, ap, a1, ga) - en)
            Qb = max(Qg(j, p0), Qg(j, p1)); gQ = U(arb(g1) * Qb)
            if xb <= Q(1, 50):                                             # x < .02: C0
                v = U(gQ - nl)
                if bool(v > C0): C0 = v; C0at = (float(xa), float(p0), float(g1))
            else:
                if not bool(nl > 0): raise SystemExit('n_low <= 0 at x-cell %d %s, cell %s' % (j, nl, (p0, p1, g0, g1)))
                rt = U(gQ / nl)
                if minn is None or bool(nl < minn[0]): minn = (nl, float(xa), float(p0), float(g1))
                if bool(rt > worst['ratio']): worst = dict(ratio=rt, x=float(xa), ap=(float(p0), float(p1)), gamma=float(g1), n_low=nl, Q_up=Qb)
                ri = max(i for i in range(len(regions) - 1) if regions[i] <= xa); o = reg.setdefault(ri, [arb(0), None])
                if bool(rt > o[0]): o[0] = rt
                if o[1] is None or bool(nl < o[1]): o[1] = nl
        if j in (80, 81, 82, 83, 120, 400, 639, 640):
            k = len(pc) - 1; print('  diag cell %d [%.5f,%.5f]: n0 range %s, Jcost %s, eps_n %s' % (j, float(xa), float(xb), (cA[j] + PC[k][0] * cB[j] + PC[k][0] ** 2 * cC[j] - PC[k][3] * PC[k][4] * ex).str(6), Jcost(xi, PC[k][0], PC[k][2], PC[k][1]).str(5), PC[k][5].str(3)), flush=True)
        if j % 80 == 0: print('gap cell %d/%d  worst ratio %s  min n %s  C0 %s  (%.0f s)' % (j, len(X) - 1, worst['ratio'].str(5), minn[0].str(5) if minn else '-', C0.str(4), time.time() - t0), flush=True)
    res['gap_regions'] = {'[%.4f,%.4f)' % (float(regions[i]), float(regions[i + 1])): dict(max_ratio=v[0].str(6, radius=False), min_n_low=v[1].str(6, radius=False)) for i, v in sorted(reg.items())}
    EX = lambda v: dict(ser=ser(v), str25=arb(v).str(25, radius=True))                          # e2run final_x
    res['exact'] = dict(gap_max_ratio=EX(worst['ratio']), gap_n_low_there=EX(worst['n_low']), gap_Qstar_up_there=EX(worst['Q_up']), gap_min_n_low=EX(minn[0]), C0_upper=EX(C0),
                        gap_regions={'[%.4f,%.4f)' % (float(regions[i]), float(regions[i + 1])): dict(max_ratio=EX(v[0]), min_n_low=EX(v[1])) for i, v in sorted(reg.items())})
    print('gap by region:', res['gap_regions'], flush=True)
    res['gap'] = dict(max_ratio=worst['ratio'].str(8, radius=False), at=dict(x_cell_left=worst['x'], alpha_cell=worst['ap'], gamma_hi=worst['gamma']),
                      n_low_there=worst['n_low'].str(8, radius=False), Qstar_up_there=worst['Q_up'].str(8, radius=False),
                      min_n_low=minn[0].str(8, radius=False), min_n_at=minn[1:], C0_upper=C0.str(8, radius=False), C0_at=C0at)
    print('GAP: max ratio <= %s at %s ; min n_low = %s at %s ; C0 <= %s at %s' % (res['gap']['max_ratio'], res['gap']['at'], res['gap']['min_n_low'], minn[1:], res['gap']['C0_upper'], C0at), flush=True)
    # ---------------- excess
    worst = dict(ratio=arb(0)); minc = None; tre = [bq, Q(1, 5), Q(3, 10), Q(1, 2), Q(4, 5), Q(1)]; regE = {}; Smax = None   # e2run
    supW, suph, supY, supp = [v + DEL1 for v in (F('sup W [b,1.11]'), F('sup h [b,1]'), F('sup|Y| [b,1.2]'), F('max p [b,1]').max(-F('min p [b,1]')))]
    for j in range(len(T) - 1):
        ta, tb = T[j], T[j + 1]
        for k, (p0, p1, g0, g1, a1lo, a1hi) in enumerate(pc):
            ap, ga = PC[k][0], PC[k][1]; aap = abs(ap)
            C0v = eA[j] + ap * eB[j] + ap * ap * eC[j]
            cost = ga * RW[j] + ga * (KAP * Lam(tb) * (RH[j] + aap * supp) + aap * RY[j]) + E0 / 2 * supW + E2 * (KAP * Lam(1) * (suph + aap * supp) + aap * supY)
            SE2 = KAP * Lam(1) * (suph + aap * supp) + aap * supY                               # e2run (record only): the multiplier of E2 above
            if Smax is None or bool(U(SE2) > Smax): Smax = U(SE2)
            cl = Lo(C0v - ECs[k] - cost)
            if not bool(cl > 0): raise SystemExit('C_e_low <= 0 at t-cell %d' % j)
            Qb = max(Qe(j, p0), Qe(j, p1)); rt = U(E0 * Qb / cl)
            if minc is None or bool(cl < minc[0]): minc = (cl, float(ta), float(p0), float(g1))
            if bool(rt > worst['ratio']): worst = dict(ratio=rt, t=float(ta), ap=(float(p0), float(p1)), gamma=float(g1), C_low=cl, Q_up=Qb)
            ri = max(i for i in range(len(tre) - 1) if tre[i] <= ta); o = regE.setdefault(ri, [arb(0), None])
            if bool(rt > o[0]): o[0] = rt
            if o[1] is None or bool(cl < o[1]): o[1] = cl
        if j % 200 == 0: print('exc cell %d/%d  worst ratio %s  min C_e %s  (%.0f s)' % (j, len(T) - 1, worst['ratio'].str(5), minc[0].str(5), time.time() - t0), flush=True)
    res['exc_regions'] = {'[%.4f,%.4f]' % (float(tre[i]), float(tre[i + 1])): dict(max_ratio=v[0].str(6, radius=False), min_C_e_low=v[1].str(6, radius=False)) for i, v in sorted(regE.items())}
    res['exact'].update(exc_max_ratio=EX(worst['ratio']), exc_C_low_there=EX(worst['C_low']), exc_Qstar_e_up_there=EX(worst['Q_up']), exc_min_C_e_low=EX(minc[0]),
                        exc_regions={'[%.4f,%.4f]' % (float(tre[i]), float(tre[i + 1])): dict(max_ratio=EX(v[0]), min_C_e_low=EX(v[1])) for i, v in sorted(regE.items())},
                        S_max_up=EX(Smax))                                                       # e2run final_x
    print('excess by region:', res['exc_regions'], flush=True)
    res['excess'] = dict(max_ratio=worst['ratio'].str(8, radius=False), at=dict(t_cell_left=worst['t'], alpha_cell=worst['ap'], gamma_hi=worst['gamma']),
                         C_low_there=worst['C_low'].str(8, radius=False), Qstar_e_up_there=worst['Q_up'].str(8, radius=False), min_C_e_low=minc[0].str(8, radius=False), min_C_at=minc[1:])
    print('EXCESS: max ratio <= %s at %s ; min C_e_low = %s at %s' % (res['excess']['max_ratio'], res['excess']['at'], res['excess']['min_C_e_low'], minc[1:]), flush=True)
    res['constants'] = dict(V_s=VS.str(8), s2=s2.str(6), sigma_S=sS.str(6), sigma_T=sT.str(6), E1=E1.str(6), Ae=Ae.str(6), EJ=EJ.str(6), EK=EK.str(6),
                            eps_L_max=max((epsL[p][0] for p in aps), key=lambda v: float(U(v))).str(6), Delta_max=max((epsL[p][2] for p in aps), key=lambda v: float(U(v))).str(6), eps_E_max=max((epsE[p] for p in aps), key=lambda v: float(U(v))).str(6),
                            cells=len(pc), gap_cells=len(X) - 1, exc_cells=len(T) - 1)
    res['hypotheses_used'] = dict(H1=H1F.str(6), H2=H2F.str(6), H3=H3F.str(6), p2=P2.str(6), V_s=VS.str(8))
    res['fix3s'] = dict(YFAC=YFAC, A1G='6328125/10^7', a1_widening='1e-30', TR_n=TRn.str(4), TR_C=TRC.str(4), TR_L=TRL.str(4), TR_E=TRE.str(4),
                        eps_rel_gap=ERG.str(4), eps_rel_exc=ERE.str(4), DEL1=DEL1.str(3), T_Hhat=THH.str(4), T_wb=TWB.str(4), T_Yb=TYB.str(4),
                        last_gap_cell=[float(X[-2]), str(bq + EBQ)], first_exc_cell=[str(bq - EBQ), float(T[1])])
    fn = 'fix3s_finalx' + ('_sens' if SENS else '') + ('_yfac2' if YFAC == 2 else '') + ('_inflate' if INFL else '') + ('_olde2' if E2MODE == 'old' else '') + '.json'   # e2run
    res['fix3s']['INFLATE'] = INFL
    res['e2run'] = dict(e2_mode=E2MODE, E2=E2.str(30, radius=True), S_max_up=Smax.str(12, radius=False), E2_S_max_up=U(E2 * Smax).str(12, radius=False), inputs=D)   # e2run
    print('E2RUN', json.dumps(res['e2run']), flush=True)
    json.dump(res, open(DO + fn, 'w'), indent=1, default=str); print('written', DO + fn)   # e2run: output directory
    print('done %.0f s' % (time.time() - t0), flush=True)
if __name__ == '__main__':
    run()
