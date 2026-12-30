# Erdos Problem 170, certificate package.  Piece e2run: Section 4 (data) and Appendix H; verify.py group(s): data, gap-excess-large, gap-excess-small.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""e2run/g/assemble.py -- final combination of the gap and excess budgets for large variance, in ball arithmetic; e([.2,1]) <= e2 = 24125/10^8.
Reads data/fix3g/pd_<shape>_*.json (rungrid.py), writes data/e2run/assembly_<shape>.json.

Combines the per-delta data of two consecutive grid values delta_j < delta_{j+1} into rigorous bounds valid for every delta in [delta_j, delta_{j+1}]
(every V of the corresponding range), every (a1, gamma) in the budget box B (a1 + gamma <= .6328125) and every admissible cluster law:
 gap (x-cell X, rectangle R):  n(x;nu) >= nlo := min_j n0lo + 2 V_hi min(0, min_j Nlo) - (h^2/8) D2 - gamma_hi S15 - slack,
                                Q*(L_x(nu)) <= Qup := max over the 2 x-nodes and the 2 end values of alpha' of
                                              ( sqrt(Q*(L0_node(delta_{j+1}))) + (Lip_x h_x/2 + Lip_d h_d + |Delta|)/(2 sqrt r) )^2,
                                ratio <= gamma_hi Qup / nlo  (nlo > 0 required);  C0 part: [gamma_hi Qup - nlo]_+ on x < .02;
 excess (t-cell T, alpha'-interval): C_e >= Celo := min_j Clo - (h^2/8) D2_C - gamma_hi (KWwin + Phiwin) - (e0/2) Wmax - e2 See - slack,
                                Q*_e(E_t) <= Qup (same corner construction, no Delta), ratio <= e0 Qup / Celo.
Arithmetic: every quantity is an arb ball (the per-delta data are read back from their rigorous decimal ball strings; the a-priori bounds come from
bounds.py, also arb); lower bounds are the exact lower ends of the balls, upper bounds the exact upper ends.  The stored floats are rounded outward
(fdn / fup), so every number in data/e2run/assembly_<shape>.json is a rigorous bound.  Usage:  assemble.py <shape>"""
import sys, os, json, glob
sys.path.insert(0, 'code/e2run/g')
from bounds import *
from couplings import Qstar
import perdelta as PD
from perdelta import rectangles, xcells, tcells, apints, A1LO, A1HI, GMAX
E2MODE = os.environ.get('E2RUN_E2', 'new'); assert E2MODE in ('new', 'old')                     # e2run
E0 = fmpq(59053, 10 ** 8); E2 = fmpq(24125, 10 ** 8) if E2MODE == 'new' else fmpq(24124, 10 ** 8)   # e2run: corrected e2 = 24125/10^8 (fix3g: 24124/10^8)
SRC = 'data/fix3g/'                                  # e2run: fix3g's per-delta files (read only)
RG, M1G, M2G = fmpq(1, 100), fmpq(1, 2), fmpq(1, 5); RE, M1E, M2E = fmpq(894, 10 ** 5), fmpq(3, 10), fmpq(1, 20)
SLACK = arb(fmpq(1, 10 ** 12))                         # slack lemma ([fix3g-01] 2.5): total transfer effect < 1e-14
X02 = fmpq(1, 50)                                      # x = .02
def P(s): return fmpq(*map(int, s.split('/')))

def delta_grid(S, rho=fmpq(105, 100)):
    """rational grid (denominator 10^6) covering [delta(Vlo), delta(Vhi)] with ratio <= rho  (identical to gapL)"""
    lo_ = (arb(S.c) * (arb(S.Vlo) / arb(THETA)).sqrt()).lower(); hi_ = (arb(S.c) * (arb(S.Vhi) / arb(THETA)).sqrt()).upper()
    d = fmpq(int((lo_ * 10 ** 6).floor().unique_fmpz()), 10 ** 6); end = fmpq(int((hi_ * 10 ** 6).ceil().unique_fmpz()), 10 ** 6); G = [d]
    while G[-1] < end:
        nx = fmpq(int((G[-1] * rho * 10 ** 6).floor()), 10 ** 6); G.append(nx if nx < end else end)            # exact rational floor
    return G

class PDFile:
    """one per-delta file parsed once into arb data; checks that it was computed with the rectangles, alpha'-intervals and cells used here"""
    def __init__(s, d, R, RS, AI):
        s.dl = P(d['dl']); s.version = d.get('version')
        assert d['RS'] == [[q2s(q) for q in r_] for r_ in RS], 'per-delta file computed with other rectangles (box)'
        assert d['AI'] == [[q2s(p), q2s(q)] for p, q in AI], "per-delta file computed with other alpha'-intervals (box)"
        assert d['XC'] == [q2s(q) for q in xcells(R.b)] and d['TC'] == [q2s(q) for q in tcells(R.b)], 'cells differ'
        s.n0lo = [[alo(arb(v)) for v in row] for row in d['n0lo']]
        s.Nlo = [[alo(arb(v)) for v in row] for row in d['Nlo']]
        s.Clo = [[alo(arb(v)) for v in row] for row in d['Clo']]
        s.gramx = [None if G is None else {k: arb(v) for k, v in G.items()} for G in d['gramx']]
        s.gramt = [{k: arb(v) for k, v in G.items()} for G in d['gramt']]
        s.qc = {}
    def qup(s, kind, node, ap):
        """exact upper bound of Q*(A + ap B) at a node (kind 'x': gap shares, Gram data of L0_x; 't': excess shares, E_t); ap exact rational"""
        key = (kind, node, ap)
        if key not in s.qc:
            G = (s.gramx if kind == 'x' else s.gramt)[node]
            if G is None: s.qc[key] = ZERO                                       # x = 0: L0_0 = 0
            else:
                r, m1, m2 = (RG, M1G, M2G) if kind == 'x' else (RE, M1E, M2E)
                Q = aup(Qstar(G, ap, arb(r), arb(m1), arb(m2))[0])
                s.qc[key] = aup((Q if Q > 0 else ZERO) * SAFE12)
        return s.qc[key]

class Assembler:
    def __init__(s, R, S, rb=None, kc=None):
        s.R, s.S = R, S; s.rb = rb or RefBounds(R, verbose=False); s.kc = kc or KConsts(S); s.b = R.b
        s.RS = rectangles(); s.XC = xcells(R.b); s.TC = tcells(R.b); s.AI = apints(R.aq)
        pd = s.rb.pd; s.pd = pd; s.cache = {}; s.See_max = ZERO                                # e2run: largest See (the multiplier of e2)
        # crude delta-uniform data (dmax = .055): sup |W| on [0, 1.12] (W even, so this is also the sup on [-1.12, 1.12])
        s.Wmax = pd['We'].window(fmpq(0), fmpq(112, 100))[0]

    def kv(s, fam, nm, a, b_, d1):
        key = (fam, nm, a, b_, d1)
        if key not in s.cache: s.cache[key] = D2(s.kc.Gk if fam == 'k' else s.kc.Gt, s.pd[nm].window(a, b_), d1)
        return s.cache[key]

    def D2gap(s, x1, x2, d1, d2, a1m, apm, c1m, whm):
        """bound of |d^2/d delta^2| of n0(x) + 2V int N_x dnu (V and nu fixed) for x in [x1,x2], delta in [d1,d2], (a1, gamma) in the rectangle.
        n0 terms once, on their own windows [y1 - 2D, y2 + 2D]; every term of the law part twice, on [y1 - c - 2D, y2 + c + 2D]
        (|d^2/d delta^2 Q^T_y(z)| <= 2 sup|d^2 T/d delta^2| / z^2 and 2V int z^-2 dnu <= 1).  Exact rational windows, arb values."""
        c = CUT; D = d2; b = s.b; z0 = fmpq(0); one = fmpq(1)
        k0 = lambda nm, y1, y2: s.kv('k', nm, y1 - 2 * D, y2 + 2 * D, d1)
        kL = lambda nm, y1, y2: s.kv('k', nm, y1 - 2 * D - c, y2 + 2 * D + c, d1)
        t0 = lambda nm, y1, y2: s.kv('t', nm, y1 - 2 * D, y2 + 2 * D, d1)
        tL = lambda nm, y1, y2: s.kv('t', nm, y1 - 2 * D - c, y2 + 2 * D + c, d1)
        apm = arb(apm); ap2m = apm * apm; wbYm = s.rb.wb + apm * s.rb.Ybabs
        IL = arb(L0Q) * ((arb(LAM) * (1 - arb(b))).exp() - (arb(LAM) * (1 - arb(x2) - arb(b))).exp()) / arb(LAM) * SAFE12   # int_{1-x2}^1 Lam
        LamX = Lam(s.R, x2 + c)
        v = k0('omF', x1, x2) + k0('omF', z0, z0)                                          # Tg
        v += apm * k0('We', x1, x2) + 2 * a1m * kL('We', x1, x2)                           # -ap KW (n0), -a1 Q^KW_x (law)
        v += apm * (k0('Wp', x1, x2) + k0('Wp', z0, z0))                                   # -ap KWp
        v += apm * (k0('Yh', x1, x2) + k0('Yh', z0, z0) + 2 * kL('Yh', z0, z0))            # ap P6h (n0), -ap Q^Psi6h_0 (law)
        v += ap2m * (k0('Yp', x1, x2) + k0('Yp', z0, z0) + 2 * kL('Yp', z0, z0))           # ap^2 P6p, -ap^2 Q^Psi6p_0
        v += 2 * kL('hW', z0, z0) + 2 * apm * kL('pW', z0, z0)                             # Q^Psi5_0 (law)
        v += a1m * apm * (k0('Ye', x1, x2) + 2 * kL('Ye', x1, x2))                         # a1 ap KY (n0), a1 ap Q^KY_x (law)
        v += wbYm * (k0('Hbar', b, b) + k0('Hbar', b + x1, b + x2)) + wbYm * apm * (k0('Pbar', b, b) + k0('Pbar', b + x1, b + x2))   # J terms
        v += c1m * IL * (whm * t0('one01', one - x2, one) + t0('dh', one - x2, one) + apm * t0('dp', one - x2, one))   # c_1 Phi_g terms
        v += a1m * LamX * (t0('h', x1, x2) + apm * t0('p', x1, x2) + 2 * (tL('h', x1, x2) + apm * tL('p', x1, x2)))   # -a1 Phi_- (n0), -a1 Q^Phi-_x
        return aup(v)

    def S15(s, x2, d2, apm):
        D = d2; b = s.b; pd = s.pd; apa = arb(apm)
        hs = pd['h'].window(b, x2 + 2 * D)[0]; ps = pd['p'].window(b, x2 + 2 * D)[0]; Ys = pd['Ye'].window(b, x2 + 2 * D)[0]
        return aup(Lam(s.R, x2 + D) * s.kc.mKl * (hs + apa * ps) + apa * Ys)

    def gap(s, pa, pb):
        """bounds for delta in [pa.dl, pb.dl]; returns per (rectangle, x-cell) records (floats rounded outward)"""
        d1, d2 = pa.dl, pb.dl; assert d1 < d2; S = s.S
        V2 = aup(arb(S.V_of(d2)) * SAFE12); hd = arb(d2 - d1); out = []
        f2 = 1 / (2 * arb(RG).sqrt())
        for iR, (u, v, gl, gh) in enumerate(s.RS):
            a1m = arb(v); aplo = u + gl - s.R.aq; aphi = v + gh - s.R.aq; apm = max(abs(aplo), abs(aphi))      # exact rationals
            gam = arb(gh)
            c1m = aup(1 / s.R.a0 + arb(max(-aplo, fmpq(0))) / s.R.a0 ** 2)
            whm = aup(arb(gh) / s.R.a0 ** 2 + amax_up(*[((arb(z) - s.R.a0) ** 2 / (s.R.a0 ** 2 * arb(z))) for z in (u, v)]))
            Dl, _ = delta_bound(s.R, s.rb, s.kc, d1, d2, V2, apm); Lx, Ld = lip_gap(s.R, s.rb, s.kc, d1, d2, apm)
            for i, (x1, x2) in enumerate(zip(s.XC[:-1], s.XC[1:])):
                n0 = amin_lo(pa.n0lo[iR][i], pb.n0lo[iR][i])
                Nl = amin_lo(pa.Nlo[iR][i], pb.Nlo[iR][i])
                d2b = s.D2gap(x1, x2, d1, d2, a1m, apm, c1m, whm)
                g15 = aup(gam * s.S15(x2, d2, apm)) if x2 > s.b - 2 * d2 else ZERO
                law = alo(2 * V2 * (Nl if Nl < 0 else ZERO))
                d2t = aup(hd ** 2 / 8 * d2b)
                nlo = alo(n0 + law - d2t - g15 - SLACK)
                # corners at delta_{j+1} only (Domain lemma): Q*_{I(delta)}(L0_x(delta)) <= Q*_{I(delta_{j+1})}(natural extension); x: nearest node (h_x/2)
                inc = aup((Lx * arb(x2 - x1) / 2 + Ld * hd + Dl) * f2 + ADD12)
                Q = ZERO
                for node in (i, i + 1):
                    for ap in (aplo, aphi):
                        Q = amax_up(Q, (pb.qup('x', node, ap).sqrt() + inc) ** 2)
                Q = aup(Q * SAFE12)
                ratio = fup(gam * Q / nlo) if nlo > 0 else float('inf')
                defic = aup(gam * Q - nlo); defic = defic if defic > 0 else ZERO
                out.append(dict(R=iR, i=i, x1=float(x1), x2=float(x2), nlo=fdn(nlo), n0=fdn(n0), law=fdn(law), d2=fup(d2t), g15=fup(g15), Qup=fup(Q), gam=fup(gam),
                                ratio=ratio, defic=fup(defic), Delta=fup(Dl), Lx=fup(Lx), Ld=fup(Ld)))
        return out

    def D2exc(s, t1, t2, d1, d2, apm):
        D = d2; apa = arb(apm)
        k = lambda nm: s.kv('k', nm, t1 - 2 * D, t2 + 2 * D, d1)
        return aup(k('Fh') + apa * k('zeta') + apa * apa * k('SpY'))

    def exc(s, pa, pb):
        d1, d2 = pa.dl, pb.dl; hd = arb(d2 - d1); out = []; b = s.b; D = d2; pd = s.pd; one = fmpq(1)
        f2 = 1 / (2 * arb(RE).sqrt()); e0 = arb(E0); e2 = arb(E2)
        for k_, (p1, p2) in enumerate(s.AI):
            aplo, aphi = p1, p2; apm = max(abs(p1), abs(p2)); apa = arb(apm)                 # exact rationals
            gam = arb(max(fmpq(0), min(GMAX, p2 - (A1LO - s.R.aq))))                         # gamma = alpha' - alpha <= p2 - (a1min - a0)
            hsb = pd['h'].window(b, one)[0]; psb = pd['p'].window(b, one)[0]; Ysb = pd['Ye'].window(b, one + 2 * D)[0]
            See = Lam(s.R, one + D) * s.kc.mKl * (hsb + apa * psb) + apa * Ysb
            ee = e0 / 2 * s.Wmax + e2 * See
            s.See_max = amax_up(s.See_max, See)                                                   # e2run (record only)
            for j, (t1, t2) in enumerate(zip(s.TC[:-1], s.TC[1:])):
                C = amin_lo(pa.Clo[k_][j], pb.Clo[k_][j])
                d2c = s.D2exc(t1, t2, d1, d2, apm)
                KWw = pd['We'].window(t1 - b - 2 * D, t2 + 2 * D)[0]
                lo_, hi_ = max(t1 - b - 2 * D, b), min(t2 + 2 * D, one)
                Phw = Lam(s.R, t2 + D) * s.kc.mKl * (pd['h'].window(lo_, hi_)[0] + apa * pd['p'].window(lo_, hi_)[0]) + apa * pd['Ye'].window(max(t1 - b - 2 * D, b), t2 + 2 * D)[0]
                crude = aup(gam * (KWw + Phw) + ee)
                d2t = aup(hd ** 2 / 8 * d2c)
                Ce = alo(C - d2t - crude - SLACK)
                Lt, Ld = lip_exc(s.R, s.rb, s.kc, d1, d2, apm, t1, t2); inc = aup((Lt * arb(t2 - t1) / 2 + Ld * hd) * f2 + ADD12)
                Q = ZERO
                for node in (j, j + 1):
                    for ap in (aplo, aphi):
                        Q = amax_up(Q, (pb.qup('t', node, ap).sqrt() + inc) ** 2)
                Q = aup(Q * SAFE12)
                out.append(dict(k=k_, j=j, t1=float(t1), t2=float(t2), Ce=fdn(Ce), C=fdn(C), crude=fup(crude), d2=fup(d2t), Qup=fup(Q),
                                ratio=(fup(e0 * Q / Ce) if Ce > 0 else float('inf')), Lt=fup(Lt), Ld=fup(Ld)))
        return out

def summarize(S, XC, gaprecs, excrecs, dl1, dl2):
    """per delta-cell extremes; the records' floats are already rounded outward, so max / min of them are rigorous"""
    g = [r_ for r_ in gaprecs if XC[r_['i']] >= X02]; c0 = [r_ for r_ in gaprecs if XC[r_['i'] + 1] <= X02]
    wg = max(g, key=lambda r_: r_['ratio']); wn = min(g, key=lambda r_: r_['nlo']); wc0 = max(c0, key=lambda r_: r_['defic'])
    we = max(excrecs, key=lambda r_: r_['ratio']); wce = min(excrecs, key=lambda r_: r_['Ce'])
    return dict(shape=S.name, dl1=float(dl1), dl2=float(dl2), V1=fdn(arb(S.V_of(dl1))), V2=fup(arb(S.V_of(dl2))),
                gap_ratio=wg['ratio'], gap_at=(wg['x1'], wg['x2'], wg['R']), gap_nlo_min=wn['nlo'], gap_nlo_at=(wn['x1'], wn['R']), C0=wc0['defic'], C0_at=(wc0['x1'], wc0['R']),
                exc_ratio=we['ratio'], exc_at=(we['t1'], we['k']), Ce_min=wce['Ce'], Ce_at=(wce['t1'], wce['k']), Delta=wg['Delta'],
                n_bad=sum(1 for r_ in g if not r_['nlo'] > 0), Ce_bad=sum(1 for r_ in excrecs if not r_['Ce'] > 0), nrec_gap=len(gaprecs), nrec_exc=len(excrecs))

if __name__ == '__main__':
    nm = sys.argv[1]; oldbox = '--gapL-oldbox' in sys.argv[2:]
    assert not oldbox, 'e2run: the --gapL-oldbox validation is fix3g\'s, not offered here'
    src = SRC; ver = 3; outname = DAT + ('assembly_%s.json' if E2MODE == 'new' else 'assembly_olde2_%s.json') % nm      # e2run
    R = RefObjects(verbose=False); S = Shape(nm, verbose=False); t0 = time.time(); As = Assembler(R, S); t_init = time.time() - t0
    files = sorted(glob.glob(src + 'pd_%s_*.json' % nm), key=lambda f: int(f.split('_')[-1].split('.')[0]))
    raw = [json.load(open(f)) for f in files]; keep = [(f, d) for f, d in zip(files, raw) if d.get('version') == ver and 'gramx' in d]
    files = [f for f, _ in keep]; pds = [PDFile(d, R, As.RS, As.AI) for _, d in keep]; del raw, keep
    G = delta_grid(S); have = [p.dl for p in pds]
    assert have == G, ('the available grid values are not the full delta grid', [float(x) for x in have])
    # coverage: the cells [delta_j, delta_{j+1}] between consecutive grid values must cover [delta(V_lo), delta(V_hi)]
    dlo = arb(S.c) * (arb(S.Vlo) / arb(THETA)).sqrt(); dhi = arb(S.c) * (arb(S.Vhi) / arb(THETA)).sqrt()
    assert arb(have[0]) < dlo and arb(have[-1]) > dhi, ('grid does not cover', float(have[0]), float(have[-1]), float(dlo), float(dhi))
    assert all(have[i] < have[i + 1] for i in range(len(have) - 1))
    rows = []; worst = {}
    for pa, pb in zip(pds[:-1], pds[1:]):
        gr = As.gap(pa, pb); er = As.exc(pa, pb); sm = summarize(S, As.XC, gr, er, pa.dl, pb.dl); rows.append(sm)
        print(json.dumps({k: (round(v, 7) if isinstance(v, float) else v) for k, v in sm.items()}), flush=True)
        g = [r_ for r_ in gr if As.XC[r_['i']] >= X02]
        worst.setdefault('gap', []).append(max(g, key=lambda r_: r_['ratio'])); worst.setdefault('exc', []).append(max(er, key=lambda r_: r_['ratio']))
        worst.setdefault('C0', []).append(max([r_ for r_ in gr if As.XC[r_['i'] + 1] <= X02], key=lambda r_: r_['defic']))
        worst.setdefault('gap_near_b', []).append(max([r_ for r_ in gr if As.XC[r_['i']] >= fmpq(16, 100)], key=lambda r_: r_['ratio']))
    tot = dict(shape=nm, box=('a1+gamma<=.632812 (gapL, old)' if oldbox else 'a1+gamma<=.6328125'), cells=len(rows),
               dl_range=(float(have[0]), float(have[-1])), V_range=(fdn(arb(S.V_of(have[0]))), fup(arb(S.V_of(have[-1])))),
               gap_ratio_max=max(r_['gap_ratio'] for r_ in rows), gap_nlo_min=min(r_['gap_nlo_min'] for r_ in rows), C0=max(r_['C0'] for r_ in rows),
               exc_ratio_max=max(r_['exc_ratio'] for r_ in rows), Ce_min=min(r_['Ce_min'] for r_ in rows),
               n_bad=sum(r_['n_bad'] for r_ in rows), Ce_bad=sum(r_['Ce_bad'] for r_ in rows),
               nrec_gap=sum(r_['nrec_gap'] for r_ in rows), nrec_exc=sum(r_['nrec_exc'] for r_ in rows), time=time.time() - t0, time_init=t_init)
    print('TOTAL', json.dumps(tot), flush=True)
    rbv = {k: fup(getattr(As.rb, k)) for k in ('NW2', 'NY2', 'Nh2', 'Np2', 'sW1', 'sY1', 'sh1', 'sp1', 'wb', 'Ybabs', 'pb', 'c1max')}
    e2info = dict(e2=q2s(E2), e2_mode=E2MODE, e0=q2s(E0), See_max_up=fup(As.See_max), e2_See_max_up=fup(arb(E2) * As.See_max), src=src)   # e2run
    print('E2RUN', json.dumps(e2info), flush=True)
    json.dump(dict(total=tot, rows=rows, worst=worst, kconsts=As.kc.report(), Gt_sharp={k: fup(v) for k, v in As.kc.Gt.items()}, refbounds=rbv,
                   files=[os.path.basename(f) for f in files], rectangles=[[q2s(q) for q in r_] for r_ in As.RS], apints=[[q2s(p), q2s(q)] for p, q in As.AI],
                   e2run=e2info),
              open(outname, 'w'), indent=1)
