"""coef_table.py -- the printed tables of the Legendre kernels (Appendix E: tab:kernels-coef1, tab:kernels-coef2, tab:kernels-checksums) against the data files.

  python3 certificates/tools/coef_table.py paper/sections/E-kernels.tex               the decimals read from the source of the paper equal the binary64 data bit by bit,
                                                                                      and their exact sums are the printed check sums (needs numpy)
  python3 certificates/tools/coef_table.py paper/sections/E-kernels.tex positivity    also runs the exact certificate of (K1) on the printed coefficients (needs python-flint)

It is not a step of verify.py, because verify.py does not read the paper.  Exit status 0 = everything agrees."""
import os, re, sys, time
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; TEX = os.path.abspath(sys.argv[1]); os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); sys.path.insert(0, 'code/filtA')
import numpy as np
getcontext().prec = 60
FILES = {'A': 'data/main/f9_t0.95_c13.27_e0.0024.npy', 'B': 'data/main/f9_t0.95_c16_e0.0016.npy', 'C': 'data/main/f9_t0.95_c21_e0.0009.npy',
         'G43': 'data/filtA/design/s435_e2.5e-4.npy', 'G80c': 'data/filtA/design/s80_e4e-5_k5e-5.npy'}
def printed(path):
    T = open(path).read(); out = {k: {} for k in FILES}
    def block(label): e = T.index(r'\label{%s}' % label); return T[T.rindex(r'\begin{table}', 0, e):e]
    def rows(t):
        for l in t.split('\n'):
            if r'\texttt{' in l: yield [re.sub(r'\\texttt\{(.*?)\}', r'\1', c).strip() for c in l.replace('\\\\', '').split('&')]
    for r in rows(block('tab:kernels-coef1')):
        for k, c in zip('ABC', r[1:]):
            if c: out[k][int(r[0])] = c
    for r in rows(block('tab:kernels-coef2')):
        for k, a, b in (('G43', 0, 1), ('G80c', 2, 3), ('G80c', 4, 5)):
            if r[a]: out[k][int(r[a])] = r[b]
    return {k: [v[j] for j in range(len(v))] for k, v in out.items()}
P = printed(TEX); ok = True; FLAT = re.sub(r'[\s,{}$]|\\\\,', '', open(TEX).read())
for k, s in P.items():
    m = np.load(FILES[k]); same = len(m) == len(s) and all(float(a) == float(b) for a, b in zip(s, m)); ok &= same
    d = [Decimal(x) for x in s]; cs = all(str(z).rstrip('0') in FLAT for z in (sum(d), sum(j * x for j, x in enumerate(d)))); ok &= cs
    print(k, 'N', len(s), 'equal to the data file, bit by bit:', same, '; sum m_j =', sum(d), '; sum j m_j =', sum(j * x for j, x in enumerate(d)), '; check sums printed:', cs, flush=True)
print('ALL EQUAL' if ok else 'DIFFERENCE', flush=True)
if len(sys.argv) > 2:
    from exact import *
    D = {'A': (fmpq(1327, 100), '1.122e-5', '1.63e-5'), 'B': (fmpq(16), '6.51e-6', '1.1225e-5'), 'C': (fmpq(21), '1.5e-6', '6.5164e-6'),
         'G43': (fmpq(87, 2), '1.15e-7', '1.5186e-6'), 'G80c': (fmpq(80), '2.9e-9', '4.49e-7')}
    for k, s in P.items():
        t = time.time(); c, a, b = D[k]; mq = [fq(float(x)) for x in s]; mq = [v / (2 * mq[0]) for v in mq]; S = Shape(mq, J=7, nmax=13)
        bt = lambda V: 4 * float(c) * np.sqrt(float(V) / 0.95)
        lo = fmpq(int(np.floor(bt(a) * (1 - 1e-12) * 10000)), 10000); hi = min(fmpq(int(np.ceil(bt(b) * (1 + 1e-12) * 10000)), 10000), fmpq(11, 50))
        n = certify_F1(S, [lo, (lo + hi) / 2, hi], fmpq(13, 10), log=lambda *a: None)
        x = fmpq_poly([0, 1]); I = lambda p: (lambda q: q(fmpq(1)) - q(fmpq(-1)))(p.integral())
        K = S.K.integral(); t0 = fmpq(602, 550)
        bm = lambda r: 2 * (K(fmpq(2)) - K(r / fmpq(55, 1000)))
        f = lambda q: float(Fr(int(q.p), int(q.q)))
        print(k, 'intervals', n, 'p2', 2 * c * c * I(x * x * S.M), 'P(|S|>=0.0602) %.6e  P(|S|>=0.0601971605) %.6e' % (f(bm(fmpq(602, 10000))), f(bm(fmpq(601971605, 10**10)))), 'time %.1f' % (time.time() - t), flush=True)
sys.exit(0 if ok else 1)
