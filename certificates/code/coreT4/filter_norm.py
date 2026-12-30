# Erdos Problem 170, certificate package.  Piece coreT4: Section 10 and Appendix I; verify.py group(s): assembly, transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""coreT4/filter_norm.py -- (B) normalisation int M_i = +1, evenness and support of every filter of main-06 section 5.

Own code; reads only data files (filtA .npy shapes, certificate json/jsonl files of filtA/filtB/asym/core) and writes data/coreT4/filter_norm.json.

filtA shapes A, B, C, G43, G80c (single component, K = M*M).  M_x(v) = sum_j m_j P_2j(v) on [-1,1] (units of delta), m_j = float64 data read as
  exact dyadic rationals.  Checked EXACTLY (fmpq_poly): sha256 prefix of the file (filtA-01 section 11), raw int M_x = 2 m_0, renormalised
  M = M_x/(2 m_0) has int M = 1 (sign +), M is a polynomial in v^2 (even), support [-1,1] by definition; p2 = 2 c^2 int v^2 M equals the certificate's
  p2_exact (data/filtA/cert_*.json) and core's filters.json; for G43 the raw (unrenormalised) p2 differs, so the certificates use the renormalised M.
  delta = c sqrt(V/theta) <= .055 on the chain V-range and on the certified V-range (exact: c^2 Vhi/theta <= .055^2).
filtB mixtures c = 358..34168 (26 shapes).  M1 = A1/Z1, A1 = M1inf(x) (1 - x^2/c1^2)^3_+, c1 = c/2, M1inf = G_f = (1/pi) int_0^1 f(s) cos(sx) ds,
  f = (1-s)^3 q(s);  M2 = A2/Z2, A2 = Fej(x) (1 - x^2/c^2)^2_+, Fej = (1 - cos x)/(pi x^2).  Z_i := int A_i.  Rigorous enclosures (arb):
    Z1 = (c1/pi) int_0^1 f(s) w3^(c1 s) ds,  w3^(sig) = int_{-1}^{1} (1-t^2)^3 cos(sig t) dt = 96 j_3(sig)/sig^3    (Parseval; acb.integral)
    int x^2 A1 = (c1^3/pi) int_0^1 f(s) nu(c1 s) ds,  nu = w3^ - w4^,  w4^(sig) = int (1-t^2)^4 cos(sig t) dt = 768 j_4(sig)/sig^4
    Z2 = (1/pi)[I0 - 2 I1/c^2 + I2/c^4],  int x^2 A2 = (1/pi)[I1 - 2 I2/c^2 + I4/c^4]   (closed forms with Si(c); below)
  so int M_i = 1 exactly for the exact Z_i > 0; compared with the Z_i, p21 = 2 int x^2 A1/Z1, p22 = 2 int x^2 A2/Z2 stored by filtB (cert_all.jsonl),
  asym (shapes.json) and the lower bounds of Z1 used by core (filters.py) and fix3s/smallv (filt.py).
Theorem A family (every real c >= 20000): |1 - Z1| <= (2 m0abs X^3 + 6 T4/X)/c1^2 for every X > 0, with m0abs = (1/pi) int_0^1 |f| >= sup|M1inf|
  and T4 = (|f'''(0)| + |f'''(1)| + int_0^1 |f''''|)/pi >= sup x^4 |M1inf(x)| (four integrations by parts; f(1) = f'(1) = f''(1) = f'(0) = 0 checked
  exactly); 0 <= 1 - Z2 <= 8/(pi c) + 4/(pi c^2).  Both are decreasing in c, so the values at c = 20000 give Z1, Z2 > 0 for every c >= 20000.
Usage: python3 code/coreT4/filter_norm.py"""
import sys, os, json, time, hashlib, math
sys.dont_write_bytecode = True
import numpy as np
from flint import arb, acb, acb_poly, fmpq, fmpq_poly, ctx
ROOT = './'
OUTD = ROOT + 'data/coreT4/'
TH = fmpq(19, 20)
D55 = fmpq(55, 1000)

def Qd(s):
    """exact rational of a decimal string such as '1.1225e-05'"""
    s = str(s).strip().lower(); e = 0
    if 'e' in s: s, ex = s.split('e'); e = int(ex)
    neg = s.startswith('-'); s = s.lstrip('-+'); i, _, f = s.partition('.')
    q = fmpq(int(i + f) if (i + f) else 0, 10 ** len(f)) * (fmpq(10) ** e if e >= 0 else fmpq(1, 10 ** (-e)))
    return -q if neg else q

def fq(x):
    n, d = float(x).as_integer_ratio(); return fmpq(n, d)

def U(x): return arb(x).upper()
def L(x): return arb(x).lower()

def cert_meets(mine, upr):
    """filtB stores [up, rad] with up = float(mid) + float(rad) (upper end of its ball, float64-rounded): does my ball meet [up - 2 rad, up]
    (each end widened by 2 ulp of up for the float64 additions)?"""
    up, rd = arb(upr[0]), arb(upr[1]); ulp = arb(2.0 ** (math.frexp(abs(upr[0]))[1] - 52)) * 2
    lo_c, hi_c = up - 2 * rd - ulp, up + ulp
    return bool(U(mine) >= L(lo_c) and L(mine) <= U(hi_c))

# ===================================================================================================== filtA
FILTA = {  # name: file, c, chain V-range (main-06 section 5 / round2-spec section 4), sha256 prefix (filtA-01 section 11)
    'A': ('data/main/f9_t0.95_c13.27_e0.0024.npy', fmpq(1327, 100), (Qd('1.122e-5'), Qd('1.63e-5')), '87ba054c78f42e0c'),
    'B': ('data/main/f9_t0.95_c16_e0.0016.npy', fmpq(16), (Qd('6.51e-6'), Qd('1.122e-5')), 'c03d1780f5faffdd'),
    'C': ('data/main/f9_t0.95_c21_e0.0009.npy', fmpq(21), (Qd('1.5e-6'), Qd('6.51e-6')), '9ba5d8b3e2477fcd'),
    'G43': ('data/filtA/design/s435_e2.5e-4.npy', fmpq(87, 2), (Qd('4.49e-7'), Qd('1.5e-6')), '36a6acfcdca5e22a'),
    'G80c': ('data/filtA/design/s80_e4e-5_k5e-5.npy', fmpq(80), (TH * (D55 / 358) ** 2, Qd('4.49e-7')), 'cc0a999807e1bd62')}

def legendre_M(mq):
    M = fmpq_poly([0])
    for j, v in enumerate(mq):
        if v != 0: M += v * fmpq_poly.legendre_p(2 * j)
    return M

def Iint(p):                                     # int_{-1}^{1} p exactly
    P = p.integral(); return P(fmpq(1)) - P(fmpq(-1))

def check_filtA(pr):
    out = {}; core_f = json.load(open(ROOT + 'data/core/filters.json'))
    x = fmpq_poly([0, 1])
    for nm, (fn, c, (Vlo, Vhi), sha) in FILTA.items():
        raw = open(ROOT + fn, 'rb').read(); h = hashlib.sha256(raw).hexdigest()[:16]
        m = np.load(ROOT + fn); mq = [fq(v) for v in m]
        Mraw = legendre_M(mq); I_raw = Iint(Mraw)
        s = 2 * mq[0]; M = Mraw * (1 / s) if mq[0] != fmpq(1, 2) else Mraw
        I_M = Iint(M); even = all(M[k] == 0 for k in range(1, M.degree() + 1, 2))
        p2 = 2 * c * c * Iint(x * x * M); p2raw = 2 * c * c * Iint(x * x * Mraw)
        cert = json.load(open(ROOT + 'data/filtA/cert_%s.json' % nm))
        cVlo, cVhi = Qd(repr(cert['Vlo'])), Qd(repr(cert['Vhi']))
        d2_chain = c * c * Vhi / TH; d2_cert = c * c * cVhi / TH                     # delta^2 at the top of the ranges
        core_p2 = core_f['legendre'][nm]['p2_exact']
        r = dict(file=fn, sha256_16=h, sha_ok=(h == sha), m0_raw=str(mq[0]), m0_raw_float=float(m[0]), int_Mraw=str(I_raw), int_Mraw_equals_2m0=(I_raw == 2 * mq[0]),
                 int_M=str(I_M), int_M_is_plus_1=(I_M == 1), even=even, degree=M.degree(), support='[-1,1] (units of delta), by definition',
                 p2_exact=str(p2), p2_float=float(p2), p2_matches_cert=(str(p2) == cert['p2_exact']), cert_p2_exact=cert['p2_exact'],
                 p2_raw=float(p2raw), p2_raw_matches_cert=(str(p2raw) == cert['p2_exact']), p2_raw_minus_p2=float(p2raw - p2),
                 chain_V=[float(Vlo), float(Vhi)], cert_V=[float(cVlo), float(cVhi)], cert_covers_chain=bool(cVlo <= Vlo and cVhi >= Vhi),
                 delta_top_chain=float(arb(d2_chain).sqrt()), delta_top_cert=float(arb(d2_cert).sqrt()),
                 delta_ok_chain=bool(d2_chain <= D55 ** 2), delta_ok_cert=bool(d2_cert <= D55 ** 2), cert_delta_ok=cert['delta_ok'], core_p2_exact=core_p2, p2_matches_core=(str(p2) == core_p2))
        out[nm] = r
        pr('filtA %-4s sha %s %s | m0_raw = %s (%.16g) | int M_raw = 2 m0: %s | int M = %s | even %s | p2 = %.12f = cert p2_exact: %s | raw p2 = cert: %s (raw-ren %.2e) | '
           'delta_top %.6f (chain) %.6f (cert) <= .055: %s %s | cert V covers chain: %s | = core p2: %s' % (
               nm, h, 'OK' if r['sha_ok'] else 'MISMATCH', mq[0] if mq[0].q < 10 ** 6 else '%d/%d' % (mq[0].p, mq[0].q), float(m[0]), r['int_Mraw_equals_2m0'], I_M, even, float(p2),
               r['p2_matches_cert'], r['p2_raw_matches_cert'], r['p2_raw_minus_p2'], r['delta_top_chain'], r['delta_top_cert'], r['delta_ok_chain'], r['delta_ok_cert'], r['cert_covers_chain'], r['p2_matches_core']))
    return out

# ===================================================================================================== filtB / Theorem A
QA = [fmpq(1), fmpq(3), fmpq(312, 100), fmpq(244, 100), fmpq(16598, 1000), fmpq(-31837, 1000), fmpq(27276, 1000), fmpq(1953, 100)]
FQ = fmpq_poly([1, -1]) ** 3 * fmpq_poly(QA)                          # f(s) = (1-s)^3 q(s)
NT = 70
def mom3(k): return 2 * (fmpq(1, 2 * k + 1) - 3 * fmpq(1, 2 * k + 3) + 3 * fmpq(1, 2 * k + 5) - fmpq(1, 2 * k + 7))                     # int (1-t^2)^3 t^2k
def mom4(k): return 2 * (fmpq(1, 2 * k + 1) - 4 * fmpq(1, 2 * k + 3) + 6 * fmpq(1, 2 * k + 5) - 4 * fmpq(1, 2 * k + 7) + fmpq(1, 2 * k + 9))
TAY3 = [(-1) ** k * mom3(k) / math.factorial(2 * k) for k in range(NT)]
TAYN = [(-1) ** k * (mom3(k) - mom4(k)) / math.factorial(2 * k) for k in range(NT)]
RT = 12

def series(coef, sig):
    """sum coef[k] sig^(2k) + rigorous tail (|coef[k]| <= mom(0)/(2k)!), valid for |sig| <= RT"""
    s2 = sig * sig; acc = acb(0)
    for cf in reversed(coef): acc = acc * s2 + acb(arb(cf))
    r = abs(sig).upper(); tail = arb(2) * arb(fmpq(32, 35)) * r ** (2 * NT) / arb.fac_ui(2 * NT)
    return acc + acb(arb(0, tail.upper()), arb(0, tail.upper()))

def w3(sig):
    if abs(sig).upper() <= RT: return series(TAY3, sig)
    s, c = sig.sin(), sig.cos()
    return 96 * ((15 / sig ** 7 - 6 / sig ** 5) * s - (15 / sig ** 6 - 1 / sig ** 4) * c)

def nu(sig):                                          # int (1-t^2)^3 t^2 cos(sig t) dt = w3^ - w4^
    if abs(sig).upper() <= RT: return series(TAYN, sig)
    s, c = sig.sin(), sig.cos()
    w4 = 768 * ((105 / sig ** 9 - 45 / sig ** 7 + 1 / sig ** 5) * s - (105 / sig ** 8 - 10 / sig ** 6) * c)
    return w3(sig) - w4

FA = acb_poly([acb(arb(cf)) for cf in [FQ[k] for k in range(FQ.degree() + 1)]])

def integral(fun, rel=1e-30):
    return acb.integral(lambda z, a: fun(z), 0, 1, rel_tol=arb(rel), abs_tol=arb(rel), eval_limit=10 ** 7, depth_limit=10 ** 6)

def Z1_enc(c1):
    v = integral(lambda z: FA(z) * w3(z * c1)); return (v.real * arb(c1) / arb.pi()), v.imag

def X2A1_enc(c1):
    v = integral(lambda z: FA(z) * nu(z * c1)); return (v.real * arb(c1) ** 3 / arb.pi()), v.imag

def Z2_closed(c):
    c = arb(c); s, co = c.sin(), c.cos()
    I0 = 2 * (c.si() - (1 - co) / c); I1 = 2 * (c - s); I2 = 2 * (c ** 3 / 3 - (c ** 2 * s + 2 * c * co - 2 * s))
    I4 = 2 * (c ** 5 / 5 - (c ** 4 * s + 4 * c ** 3 * co - 12 * c ** 2 * s - 24 * c * co + 24 * s))
    pi = arb.pi()
    return (I0 - 2 * I1 / c ** 2 + I2 / c ** 4) / pi, (I1 - 2 * I2 / c ** 2 + I4 / c ** 4) / pi

def abs_int01(p, N=4000):
    """rigorous upper bound of int_0^1 |p| (p exact fmpq_poly): exact |G(v)-G(u)| on cells where p has no sign change, width x sup elsewhere"""
    G = p.integral(); Pa = acb_poly([acb(arb(p[k])) for k in range(p.degree() + 1)]); tot = arb(0); nmix = 0
    for i in range(N):
        u, v = fmpq(i, N), fmpq(i + 1, N); m = arb((u + v) / 2); rad = arb((v - u) / 2)
        e = Pa(acb(arb(m.mid(), rad.mid() * (1 + 1e-12) + 1e-40))).real
        if e > 0 or e < 0: tot += abs(arb(G(v) - G(u)))
        else: tot += arb(v - u) * abs(e).upper(); nmix += 1
    return U(tot), nmix

def check_filtB(pr):
    t0 = time.time(); pi = arb.pi()
    # exact facts on f
    f1, f2, f3, f4 = FQ.derivative(), FQ.derivative().derivative(), FQ.derivative().derivative().derivative(), FQ.derivative().derivative().derivative().derivative()
    facts = dict(f0=str(FQ(0)), f1_0=str(f1(0)), f_1=str(FQ(1)), f1_1=str(f1(1)), f2_1=str(f2(1)), f3_0=str(f3(0)), f3_1=str(f3(1)))
    assert FQ(0) == 1 and f1(0) == 0 and FQ(1) == 0 and f1(1) == 0 and f2(1) == 0
    If_abs, nm1 = abs_int01(FQ); If4_abs, nm4 = abs_int01(f4)
    Gint = FQ.integral(); If = Gint(fmpq(1)) - Gint(fmpq(0))
    m0abs = U(arb(If_abs) / pi); m0 = arb(If) / pi
    T4 = U((abs(arb(f3(0))) + abs(arb(f3(1))) + arb(If4_abs)) / pi)
    Xopt = (arb(T4) / arb(m0abs)) ** (arb(1) / 4)
    Kz1 = U(2 * arb(m0abs) * Xopt ** 3 + 6 * arb(T4) / Xopt)                  # |1 - Z1| <= Kz1 / c1^2
    pr('f(s) = (1-s)^3 q(s): f(0) = %s, f\'(0) = %s, f(1) = f\'(1) = f\'\'(1) = 0: True; f\'\'\'(0) = %s, f\'\'\'(1) = %s' % (facts['f0'], facts['f1_0'], facts['f3_0'], facts['f3_1']))
    pr('int_0^1 f = %s (= M1inf(0) pi); int_0^1 |f| <= %.10f (cells with sign change: %d); int_0^1 |f\'\'\'\'| <= %.6f; m0abs = %.8f, T4 = %.6f; |1-Z1| <= %.4f/c1^2 (X = %.4f)' % (
        If, float(If_abs), nm1, float(If4_abs), float(m0abs), float(T4), float(Kz1), float(Xopt)))
    # self-test of the closed forms against direct integration
    for sg in (arb('0.7'), arb('3.7'), arb('13.1'), arb('57.3')):
        d3 = acb.integral(lambda t, a: (1 - t * t) ** 3 * (t * sg).cos(), -1, 1); dn = acb.integral(lambda t, a: (1 - t * t) ** 3 * t * t * (t * sg).cos(), -1, 1)
        e3 = w3(acb(sg)); en = nu(acb(sg))
        assert abs(e3.real - d3.real) < arb('1e-25') and abs(en.real - dn.real) < arb('1e-25'), (sg, e3, d3, en, dn)
    pr('closed forms of w3^, nu checked against direct integration at sigma = .7, 3.7, 13.1, 57.3 (|diff| < 1e-25)')
    CA = [json.loads(l) for l in open(ROOT + 'data/filtB/cert_all.jsonl')]
    AS = {int(e['c']): e for e in json.load(open(ROOT + 'data/asym/shapes.json'))['shapes']}
    FS = {int(e['c']): e for e in json.load(open(ROOT + 'data/fix3s/filt.json'))['shapes']} if os.path.exists(ROOT + 'data/fix3s/filt.json') else {}
    rows = []
    for e in CA:
        c = int(round(e['c']))
        if c < 358: continue
        c1 = fmpq(c, 2); t1 = time.time()
        Z1, Z1im = Z1_enc(c1); X1, X1im = X2A1_enc(c1); Z2, X2 = Z2_closed(c)
        p21 = 2 * X1 / Z1; p22 = 2 * X2 / Z2
        eta = 5 * arb(c) ** arb(-1.5)
        Z1lo_core = arb(1 - fmpq(4926, 100) / c1 ** 2 - fmpq(671, 10) / c1 ** 3)
        Z1lo_crude = 1 - arb(Kz1) / arb(c1) ** 2; Z2lo_crude = 1 - 8 / (pi * c) - 4 / (pi * c ** 2)
        asy = AS.get(c, {}); fs = FS.get(c, {})
        r = dict(c=c, c_next=e.get('c_next'), eta=e['eta'], eta_formula_ok=abs(e['eta'] - 5 * c ** -1.5) <= 1e-15 * e['eta'], eta_in_01=bool(0 < e['eta'] < 1),
                 lam_hi=e['lam_hi'], lam_hi_is_22_over_c=abs(e['lam_hi'] - .22 / c) < 1e-15,
                 Z1=Z1.str(20), Z1_lo=float(L(Z1)), Z1_hi=float(U(Z1)), Z2=Z2.str(20), Z2_lo=float(L(Z2)), Z2_hi=float(U(Z2)),
                 Z1_pos=bool(Z1 > 0), Z2_pos=bool(Z2 > 0), p21=p21.str(16), p22=p22.str(16),
                 Z1_cert=e['Z1'], Z2_cert=e['Z2'], dZ1_cert=float(abs(arb(e['Z1']) - Z1).upper()), dZ2_cert=float(abs(arb(e['Z2']) - Z2).upper()),
                 # filtB stores p2i = [up, rad] with up = float(mid) + float(rad) = UPPER end of its ball (code/filtB/cert.py:304,307): ball [up - 2 rad, up]
                 p21_cert_up=e['p21'][0], p21_cert_rad=e['p21'][1], p22_cert_up=e['p22'][0], p22_cert_rad=e['p22'][1],
                 dp21_cert_mid=float((p21 - (arb(e['p21'][0]) - arb(e['p21'][1]))).mid()), dp22_cert_mid=float((p22 - (arb(e['p22'][0]) - arb(e['p22'][1]))).mid()),
                 p21_meets_cert=bool(cert_meets(p21, e['p21'])), p22_meets_cert=bool(cert_meets(p22, e['p22'])),
                 Z1_asym=asy.get('Z1'), Z2_asym=asy.get('Z2'),
                 Z1_in_asym=bool(asy and arb(asy['Z1'][0]) - arb('1e-15') <= Z1 and Z1 <= arb(asy['Z1'][1]) + arb('1e-15')),
                 Z2_in_asym=bool(asy and arb(asy['Z2'][0]) - arb('1e-15') <= Z2 and Z2 <= arb(asy['Z2'][1]) + arb('1e-15')),
                 Z1lo_core=float(Z1lo_core), core_Z1lo_valid=bool(Z1lo_core <= Z1), Z1lo_fix3s=fs.get('Z1_lo'), fix3s_Z1lo_valid=bool(fs and arb(Qd(fs['Z1_lo'])) <= Z1),
                 Z2lo_fix3s=fs.get('Z2_lo'), fix3s_Z2lo_valid=bool(fs and arb(Qd(fs['Z2_lo'])) <= Z2),
                 Z1lo_crude=float(L(Z1lo_crude)), crude_consistent=bool(Z1lo_crude <= Z1 and Z1 <= 2 - Z1lo_crude), Z2lo_crude=float(L(Z2lo_crude)), Z2_le_1=bool(Z2 <= 1),
                 support_M1='[-c/2, c/2] = [-delta/2, delta/2] physical', support_M2='[-c, c] = [-delta, delta] physical', secs=time.time() - t1)
        rows.append(r)
        pr('filtB c=%5d eta %.4e | Z1 = %s  Z2 = %s | cert Z1-Z1 %.1e Z2 %.1e | p21 %s (mine - cert mid %+.1e, cert rad %.1e, balls meet %s) p22 %s (mine - cert mid %+.1e, cert rad %.1e, balls meet %s) | asym Z in: %s %s | core Z1lo %.10f ok %s | fix3s Z1lo ok %s Z2lo ok %s | %.1fs' % (
            c, e['eta'], Z1.str(20), Z2.str(20), r['dZ1_cert'], r['dZ2_cert'], p21.str(14), r['dp21_cert_mid'], e['p21'][1], r['p21_meets_cert'], p22.str(14), r['dp22_cert_mid'], e['p22'][1], r['p22_meets_cert'],
            r['Z1_in_asym'], r['Z2_in_asym'], r['Z1lo_core'], r['core_Z1lo_valid'], r['fix3s_Z1lo_valid'], r['fix3s_Z2lo_valid'], r['secs']))
    # Theorem A: every real c >= 20000
    c0 = 20000; c10 = arb(c0) / 2
    Z1lo_A = 1 - arb(Kz1) / c10 ** 2; Z1hi_A = 1 + arb(Kz1) / c10 ** 2
    Z2lo_A = 1 - 8 / (pi * c0) - 4 / (pi * arb(c0) ** 2); eta_A = 5 * arb(c0) ** arb(-1.5)
    thA = dict(c0=c0, Z1_lower=float(L(Z1lo_A)), Z1_upper=float(U(Z1hi_A)), Z2_lower=float(L(Z2lo_A)), Z2_upper=1.0, eta_upper=float(U(eta_A)),
               Z1_pos=bool(Z1lo_A > 0), Z2_pos=bool(Z2lo_A > 0), note='bounds monotone in c (c1^-2, c^-1, c^-1.5): valid for every real c >= 20000')
    pr('Theorem A (every real c >= 20000): Z1 in [%.10f, %.10f], Z2 in [%.10f, 1], eta <= %.3e  => int M_i = 1 with Z_i > 0, supports [-c/2,c/2], [-c,c] (delta = .055)' % (
        thA['Z1_lower'], thA['Z1_upper'], thA['Z2_lower'], thA['eta_upper']))
    # spot checks of the family at c = 20000, 41002, 1e6: tight enclosures vs asym's family intervals (data/asym/family_c20000.json) and the uniform bounds
    FJ = json.load(open(ROOT + 'data/asym/family_c20000.json')); spots = []
    for key, cc in (('at_c0', 20000), ('at_41002', 41002), ('at_1e6', 1000000)):
        Z1s, _ = Z1_enc(fmpq(cc, 2)); Z2s, _ = Z2_closed(cc); a_ = FJ[key]
        in1 = bool(arb(a_['Z1'][0]) - arb('1e-15') <= Z1s and Z1s <= arb(a_['Z1'][1]) + arb('1e-15')); in2 = bool(arb(a_['Z2'][0]) - arb('1e-15') <= Z2s and Z2s <= arb(a_['Z2'][1]) + arb('1e-15'))
        un = bool(Z1lo_A <= Z1s and Z1s <= Z1hi_A and Z2lo_A <= Z2s)
        spots.append(dict(c=cc, Z1=Z1s.str(18), Z2=Z2s.str(18), in_asym_Z1=in1, in_asym_Z2=in2, within_uniform_bounds_of_c0=un))
        pr('  family spot c=%d: Z1 = %s, Z2 = %s | inside asym intervals: %s %s | inside the uniform c>=20000 bounds: %s' % (cc, Z1s.str(16), Z2s.str(16), in1, in2, un))
    thA['spots'] = spots
    return dict(f_facts=facts, int_f=str(If), int_abs_f=float(If_abs), int_abs_f4=float(If4_abs), m0abs=float(m0abs), T4=float(T4), Kz1=float(Kz1), shapes=rows, theoremA=thA,
                time=time.time() - t0)

def run():
    t0 = time.time(); log = []
    def pr(*z):
        line = ' '.join(str(v) for v in z); log.append(line); print(line, flush=True)
    ctx.prec = 160
    A = check_filtA(pr)
    Bres = check_filtB(pr)
    okA = all(r['sha_ok'] and r['int_M_is_plus_1'] and r['even'] and r['p2_matches_cert'] and r['p2_matches_core'] and r['delta_ok_chain'] and r['delta_ok_cert'] and r['cert_covers_chain'] for r in A.values())
    okB = all(r['Z1_pos'] and r['Z2_pos'] and r['eta_in_01'] and r['eta_formula_ok'] and r['lam_hi_is_22_over_c'] for r in Bres['shapes']) and len(Bres['shapes']) == 26
    okBc = all(r['p21_meets_cert'] and r['p22_meets_cert'] and r['Z1_in_asym'] and r['Z2_in_asym'] and r['core_Z1lo_valid'] and r['fix3s_Z1lo_valid'] and r['fix3s_Z2lo_valid']
               and r['dZ1_cert'] < 2.3e-16 and r['dZ2_cert'] < 2.3e-16 for r in Bres['shapes'])
    pr('filtB cross-checks (26 shapes): my p21, p22 balls meet filtB\'s stored balls [up - 2 rad, up]; Z1, Z2 within 2.3e-16 of filtB\'s float mids and inside asym\'s intervals; '
       'core Z1lo and fix3s Z1_lo, Z2_lo are valid lower bounds: %s' % okBc)
    okT = Bres['theoremA']['Z1_pos'] and Bres['theoremA']['Z2_pos']
    pr('SUMMARY: filtA (A,B,C,G43,G80c) int M = +1, even, support [-delta,delta], delta <= .055, p2 = certificate p2: %s | filtB 26 shapes Z1, Z2 > 0, eta in (0,1): %s | cross-checks vs filtB/asym/core/fix3s: %s | Theorem A family: %s | V = 0: M = delta_0 (int = 1)' % (okA, okB, okBc, okT))
    res = dict(README='coreT4 (B): normalisation / evenness / support of the filters of main-06 section 5 ([coreT4-01])', filtA=A, filtB=Bres, ok=dict(filtA=okA, filtB=okB, filtB_crosschecks=okBc, theoremA=okT),
               time=time.time() - t0, log=log)
    json.dump(res, open(OUTD + 'filter_norm.json', 'w'), indent=1)
    pr('done (%.1fs) -> data/coreT4/filter_norm.json' % (time.time() - t0))

if __name__ == '__main__':
    run()
