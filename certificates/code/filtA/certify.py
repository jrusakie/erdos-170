# Erdos Problem 170, certificate package.  Piece filtA: Section 6 and Appendix E; verify.py group(s): kernels-legendre.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""filtA/certify.py -- certificate of Lemma F (main-05 section 5) for one Legendre shape on one V-interval.

usage: python3 code/filtA/certify.py NAME FILE c Vlo Vhi [nbeta] [nV]
  (F1) exact rational arithmetic (exact.py): K>0, K_beta>0, e^{beta u/2}K_beta < 13/10 K on [0,2) for every beta in [beta_a,beta_b]
       containing lambda*c*sqrt(V/theta), V in [Vlo,Vhi]  (Bernstein in beta, Bernstein subdivision in u).
  (F2),(F3) exact rationals.   (F4) arb/acb ball arithmetic (leak.py).
writes data/filtA/cert_NAME.json
"""
import sys, os, json, time
sys.path.insert(0, 'code/filtA')
import numpy as np
from exact import *
from leak import LeakCert, cover
from flint import fmpq, arb, ctx

TH = fmpq(95, 100); LAM = 4; KAP = fmpq(13, 10); A1 = 0.6303; I2 = 0.8829; DMAX = fmpq(55, 1000)

def rat_floor(x, q=10000): return fmpq(int(np.floor(x * q)), q)
def rat_ceil(x, q=10000): return fmpq(int(np.ceil(x * q)), q)

def beta_of(c, V): return LAM * float(c) * np.sqrt(V / float(TH))

def main(name, fn, c, Vlo, Vhi, nbeta=2, nV=None, log=None):
    out = {'name': name, 'file': fn, 'c': str(c), 'Vlo': Vlo, 'Vhi': Vhi}
    P = lambda *a: (print(*a, flush=True), log.write(' '.join(str(x) for x in a) + '\n') if log else None)
    t0 = time.time(); mq = load_m(fn); S = Shape(mq, J=7, nmax=13); P('%s: %s  c=%s  N=%d  deg M=%d  build %.1fs' % (name, fn, c, len(mq), S.d, time.time() - t0))
    # delta <= .055 on the interval:  c^2 Vhi/theta <= .055^2  (exact, Vhi as the rational of its decimal string)
    Vh = fmpq(*float(Vhi).as_integer_ratio()); Vl = fmpq(*float(Vlo).as_integer_ratio())
    out['delta_ok'] = bool(c * c * Vh / TH <= DMAX * DMAX); P('  delta(Vhi)=%.6f <= .055: %s' % (float(c) * np.sqrt(Vhi / .95), out['delta_ok']))
    # beta range
    ba = rat_floor(beta_of(c, Vlo) * (1 - 1e-12)); bb = min(rat_ceil(beta_of(c, Vhi) * (1 + 1e-12)), LAM * DMAX)
    assert out['delta_ok']      # then beta(Vhi) <= 4*.055 = bb if bb was capped
    out['beta'] = [str(ba), str(bb)]
    # ---- (F1)
    t0 = time.time(); ok = False
    for nb in (nbeta, 2 * nbeta, 4 * nbeta, 8 * nbeta):
        bets = [ba + (bb - ba) * fmpq(i, nb) for i in range(nb + 1)]
        try:
            nodes = certify_F1(S, bets, KAP, log=P); ok = True; break
        except ArithmeticError as e:
            P('  F1 with %d beta-subintervals failed: %s' % (nb, e))
    out['F1'] = ok; out['F1_nodes'] = nodes if ok else None; P('  (F1) %s  [beta in [%.4f,%.4f]]  %.1fs' % ('CERTIFIED' if ok else 'FAILED', float(ba), float(bb), time.time() - t0))
    # ---- (F2),(F3)
    x = fmpq_poly([0, 1]); I = lambda p: (lambda q: q(fmpq(1)) - q(fmpq(-1)))(p.integral())
    mu0 = I(S.M); mu2 = I(x * x * S.M); mu4 = I(x**4 * S.M); assert mu0 == 1
    p2 = 2 * c * c * mu2; s4 = c**4 * (2 * mu4 + 6 * mu2 * mu2) / TH**2
    out['p2'] = float(p2); out['p2_exact'] = str(p2); out['ES4_over_V2'] = float(s4)
    Kint = S.K.integral(); tails = {}
    for t in (fmpq(602, 10000), fmpq(6019, 100000)):
        lo = t / DMAX
        tails[str(t)] = float(Kint(fmpq(2)) - Kint(lo)) if lo < 2 else 0.
    # P(S>=t) is decreasing in t/delta (K>=0), delta<=.055 on the interval
    out['P_tail'] = tails
    P('  (F2) p2 = 2c^2 int x^2 M = %.6f (exact rational)   (F3) E S^4/V^2 = %.2f <= 750: %s ; P(S>=.0602) <= %.3e, P(S>=.06019) <= %.3e (<=3e-4: %s)' % (
        float(p2), float(s4), s4 <= 750, tails['301/5000'], tails['6019/100000'], max(tails.values()) <= 3e-4))
    # ---- (F4)
    t0 = time.time(); LC = LeakCert(S.M, c, prec=max(200, 2 * S.d + 100))
    nV = nV or max(1, int(np.ceil(np.log(Vhi / Vlo) / np.log(1.25))))
    Vs = list(np.geomspace(Vlo, Vhi, nV + 1)); leaks = []
    # tail cut ZT: smallest power of 2 times 100 with tail <= 1e-3 * target
    for V1, V2 in zip(Vs[:-1], Vs[1:]):
        y1 = beta_of(c, V1) / 2 * (1 - 1e-12); y2 = beta_of(c, V2) / 2 * (1 + 1e-12)
        target = .1 * V1 / (A1 * I2)
        ZT = 100.
        while LC.tail(ZT, y2) > 1e-3 * target: ZT *= 2
        # numerical estimate of the sup to set the covering threshold
        # (the estimate only sets the covering threshold; it is computed on [c, min(ZT,4000)] where 6000 Gauss nodes resolve the
        #  oscillation -- beyond that the double-precision quadrature aliases; the covering itself always runs on [c, ZT])
        zz = np.concatenate([np.linspace(float(c), float(c) + 60, 6001), np.linspace(float(c) + 60, min(ZT, 4000.), 8000)])
        est = numsup(S, c, zz, (y1, y2))
        thr = 1.03 * est
        while True:
            try:
                w, n = cover(LC, y1, y2, ZT, thr); break
            except ArithmeticError as e:
                thr *= 1.03; P('   raise threshold:', e)
        Lc = max(w, LC.tail(ZT, y2))
        lv = A1 * I2 * Lc / V1
        leaks.append({'V1': V1, 'V2': V2, 'y': [y1, y2], 'ZT': ZT, 'sup_cert': Lc, 'sup_num': est, 'cells': n, 'leak_over_V_at_V1': lv})
        P('  (F4) V in [%.4e,%.4e]: beta/2 in [%.5f,%.5f]  certified sup D|M^|^2 <= %.4e (numerical %.4e, %d cells, ZT %g)  ->  a1 I2 sup / V <= %.4f  (<= .1: %s)' % (
            V1, V2, y1, y2, Lc, est, n, ZT, lv, lv <= .1))
    out['leak'] = leaks; out['F4'] = all(l['leak_over_V_at_V1'] <= .1 for l in leaks); P('  (F4) %s  %.1fs' % ('CERTIFIED' if out['F4'] else 'FAILED (leak > .1V somewhere)', time.time() - t0))
    return out, S

def numsup(S, c, zz, ys):
    """double precision estimate of sup D(z)|M^(z+iy)|^2 over the grid, for the y values given"""
    from numpy.polynomial import legendre as Lg
    cs = [float(v) for v in S.mq]; cc = np.zeros(2 * len(cs) - 1); cc[::2] = cs
    n = int(max(200, 0.6 * zz.max() + S.d + 50)); n = min(n, 6000); xg, wg = np.polynomial.legendre.leggauss(n); dv = Lg.legval(xg, cc)
    ke = np.cos(np.sqrt(.95))**2; best = 0.
    for y in ys:
        for i in range(0, len(zz), 1000):
            z = zz[i:i + 1000]; re = (np.cos(np.outer(z, xg)) * np.cosh(y * xg)) @ (wg * dv); im = (np.sin(np.outer(z, xg)) * np.sinh(y * xg)) @ (wg * dv)
            ph = np.sqrt(.95) * z / float(c); D = ke - np.where(ph < np.pi / 2, np.cos(np.minimum(ph, np.pi / 2))**2, 0)
            best = max(best, (D * (re * re + im * im)).max())
    return best

if __name__ == '__main__':
    a = sys.argv; name, fn = a[1], a[2]; c = fmpq(*[int(x) for x in a[3].split('/')]) if '/' in a[3] else fmpq(int(round(float(a[3]) * 100)), 100)
    Vlo, Vhi = float(a[4]), float(a[5]); nb = int(a[6]) if len(a) > 6 else 2
    os.makedirs('data/filtA', exist_ok=True); log = open('data/filtA/cert_%s.log' % name, 'w')
    out, S = main(name, fn, c, Vlo, Vhi, nb, log=log)
    json.dump(out, open('data/filtA/cert_%s.json' % name, 'w'), indent=1, default=str); log.close()
