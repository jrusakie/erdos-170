# Erdos Problem 170, certificate package.  Piece matB: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matB/crude.py -- COMPUTER-CHECKED (arb): the scalar ingredients of the complement estimate of matB-01 section 4, per corner.

 J   = singular (delta) part of d/dx C_r:  every jump [f]_q of a kernel profile f gives a weighted shift / reflection with norm <= sup|coefficient|.
       Main part (exact formula):  Ju(x) = c_-(x)u(x-b) + c_+(x)u(x+b) + c_r(x)u(1-x)  (c_+(x) = -c_-(x+b)), Schur bound  sup_x (|c_-(x)| 1[x-b in I'] +
       |c_-(x+b)| 1[x+b in I'] + |c_r(x)| 1[1-x in I'])  (rows = columns), evaluated with balls on 4000 sub-intervals of I'.
       Tiny part: the jumps of the approximants at their interior breaks (v~, Y~, h~, p~), each bounded by sup of its coefficient.
 D_x, D_y = crude bounds of |d/dx K1|, |d/dy K1| (K1 = regular part of d/dx C_r): Schur bound |I'| sup|kernel| for the piecewise smooth part plus the
       jump terms; used only as (t/2pi) D in |(1-P)K1|, |(1-P)K1^*|.
 Also: tau_B (complement of B), and the model-error budget eps_model (approximants -> exact reference functions)."""
import sys, json, math
sys.path.insert(0, 'code/refaudit')
from data import *
from data import add as pwadd
sys.path.insert(0, 'code/matB')
from yrig import load_Y
OUT = 'data/matB/'
ctx.prec = 200
CORNERS = [(fmpq(6219, 10000), fmpq(-48, 10000)), (fmpq(6219, 10000), fmpq(71, 10000)), (fmpq(6303, 10000), fmpq(-48, 10000)), (fmpq(6303, 10000), fmpq(71, 10000))]
MSTAR = arb('1.561017821103299203438135867850355403581919') + arb(0, arb('1e-40'))

def U(x): y = float(arb(x).upper()); return y + 1e-14 * abs(y) + 1e-300    # float >= x
def jumps(F, lo_=None, hi_=None):
    """list of (q, |f(q+) - f(q-)|) over the interior breaks of F (and its end points, where F jumps to 0)"""
    out = []
    for q in F.P:
        if (lo_ is not None and q < lo_) or (hi_ is not None and q > hi_): continue
        out.append((q, abs(F.at(q, 1) - F.at(q, -1)) if F.P[0] < q < F.P[-1] else abs(F.at(q, 1 if q == F.P[0] else -1))))
    return out

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 480
    D = load(); a, bq, h, w, p = D.a, D.b, D.h, D.w, D.p; Y = load_Y(D)
    t = (1 - bq) / N; k1 = int(math.ceil(float(fmpq(55, 1000) / t) - 1e-12)); L = bq - k1 * t; R = 1 + k1 * t; Ip = R - L
    lam = arb(4); l0 = arb(fmpq(55, 1000)); m = MSTAR; c1 = 1 / (2 * m * l0); eb = (lam * bq).exp(); pi = arb.pi(); tp = arb(t) / (2 * pi)
    Ch = (lam * Ip / 2).cosh(); Sh = (lam * Ip / 2).sinh()
    W = even(w); one_pw = PW([fmpq(-1), fmpq(1)], [arb_poly([1])]); v = pwadd(one_pw, W, -m); v1 = v.der(); v2 = v1.der()
    Ye = even(Y); Y1 = Ye.der(); Y2 = Y1.der()
    hz = PW(h.P + [fmpq(22, 10)], h.f + [arb_poly([0])]); pz = PW(p.P + [fmpq(22, 10)], p.f + [arb_poly([0])])
    sup = lambda F: supnorm(F)
    # ---- sup norms and jumps of the profiles (on their whole domains: crude but valid on |u| <= |I'|, sigma in [2L,2R])
    S = dict(v=sup(v), v1=sup(v1), v2=sup(v2), Y=sup(Ye), Y1=sup(Y1), Y2=sup(Y2), h=sup(hz), h1=sup(hz.der()), h2=sup(hz.der().der()),
             p=sup(pz), p1=sup(pz.der()), p2=sup(pz.der().der()))
    Jv = jumps(v, -Ip, Ip); Jv1 = jumps(v1, -Ip, Ip); JY = jumps(Ye, -Ip, Ip); JY1 = jumps(Y1, -Ip, Ip)
    Jh = jumps(hz, 2 * L, 2 * R); Jh1 = jumps(hz.der(), 2 * L, 2 * R); Jp = jumps(pz, 2 * L, 2 * R); Jp1 = jumps(pz.der(), 2 * L, 2 * R)
    wb = w.at(bq); Yb = Y.at(bq); hb1 = h.at(fmpq(1), -1); pb1 = p.at(fmpq(1), -1)
    print('w~(b) = %s   Y~(b+) = %s   h~(1-) = %s (1/a~ = %s)   p~(1-) = %s' % (wb.str(12), Yb.str(12), hb1.str(12), (1 / a).str(12), pb1.str(12)))
    big = lambda Jl, qs: [(q, j) for q, j in Jl if any(q == s for s in qs)]
    tiny = lambda Jl, qs: [(q, j) for q, j in Jl if not any(q == s for s in qs)]
    print('interior jumps (approximant artefacts): v %.2e  Y %.2e  h %.2e  p %.2e' % tuple(max([U(j) for q, j in tiny(J_, qs)] + [0.]) for J_, qs in
          ((Jv, [bq, -bq]), (JY, [bq, -bq]), (Jh, [fmpq(1), bq]), (Jp, [fmpq(1), bq]))))
    res_ = {}
    eLq = lambda q: (-lam * (2 * L + abs(arb(q))) / 2).exp()                  # sup of e^{-lam(x+y)/2} on the line x - y = q inside I'^2
    for a1q, alq in CORNERS:
        a1 = arb(a1q); al = arb(alq); key = '%s,%s' % (float(a1q), float(alq))
        # ---------------- J main: Schur bound on 4000 sub-intervals
        A0 = -c1 * m * wb * (lam * 3 * bq / 2).exp() + al * Yb / (2 * l0) * (lam * 3 * bq / 2).exp()        # c_-(x) = A0 e^{-lam x} + B0
        B0 = (-lam * bq / 2).exp() / (4 * a1); G1 = abs(1 / a - al / a ** 2)       # |c_r(x)| = cosh(lam(2x-1)/2) G1  (g(1-) = h~(1-) + al p~(1-))
        assert abs(float((hb1 + al * pb1 - (1 / a - al / a ** 2)).mid())) < 1e-25
        cm = lambda X: A0 * (-lam * X).exp() + B0
        K = 4000; Jmax = arb(0)
        for i in range(K):
            xl = L + (R - L) * fmpq(i, K); xr = L + (R - L) * fmpq(i + 1, K); X = arb((xl + xr) / 2, arb((xr - xl) / 2) * 1.000001)
            r = arb(0)
            if xr - bq > L: r += abs(cm(X))
            if xl + bq < R: r += abs(cm(X + bq))
            if 1 - xr < R and 1 - xl > L: r += (lam * (2 * X - 1) / 2).cosh() * G1
            Jmax = Jmax.max(r)
        # tiny jumps: v~ and Y~ at interior +-q (weights c1 e^{lam b} e^{-lam(x+y)/2}), h~ + al p~ at interior sigma (weight cosh <= Ch)
        Jt = arb(0)
        for q, j in tiny(Jv, [bq, -bq]): Jt += c1 * eb * eLq(q) * j
        for q, j in tiny(JY, [bq, -bq]): Jt += abs(al) / (2 * l0) * eb * eLq(q) * j
        for (q, j) in tiny(Jh, [fmpq(1)]): Jt += Ch * j
        for (q, j) in tiny(Jp, [fmpq(1)]): Jt += Ch * abs(al) * j
        # h~ jumps at sigma = b are outside [2L,2R] (2L > b): checked
        assert 2 * L > bq
        Jn = Jmax + Jt
        # ---------------- D_x, D_y (crude)
        # V part: kernel c1 e^{lam b} e^{-lam(x+y)/2} V1(x-y), V1 = v' - (lam/2) v ; d/dx: (V1' -+ (lam/2) V1) ; jumps [V1]_q
        sV1 = S['v1'] + lam / 2 * S['v']; sV1d = S['v2'] + lam / 2 * S['v1']
        DV = c1 * eb * (-lam * L).exp() * Ip * (sV1d + lam / 2 * sV1)
        for (q, j1) in Jv1: DV += c1 * eb * eLq(q) * j1
        for (q, j0) in Jv: DV += c1 * eb * eLq(q) * lam / 2 * j0
        sY1 = S['Y1'] + lam / 2 * S['Y']; sY1d = S['Y2'] + lam / 2 * S['Y1']
        DY = abs(al) / (2 * l0) * eb * (-lam * L).exp() * Ip * (sY1d + lam / 2 * sY1)
        for (q, j1) in JY1: DY += abs(al) / (2 * l0) * eb * eLq(q) * j1
        for (q, j0) in JY: DY += abs(al) / (2 * l0) * eb * eLq(q) * lam / 2 * j0
        DB = lam * (-lam * bq / 2).exp() / (2 * a1)
        sg, sg1, sg2 = S['h'] + abs(al) * S['p'], S['h1'] + abs(al) * S['p1'], S['h2'] + abs(al) * S['p2']
        DH = Ip * (lam ** 2 / 4 * Ch * sg + lam * Sh * sg1 + Ch * sg2)
        for (q, j) in Jh: DH += lam / 2 * Sh * j
        for (q, j) in Jp: DH += lam / 2 * Sh * abs(al) * j
        for (q, j) in Jh1: DH += Ch * j
        for (q, j) in Jp1: DH += Ch * abs(al) * j
        Dx = DV + DY + DB + DH; Dy = Dx                                      # the d/dy bound is dominated term by term by the same expression
        res_[key] = dict(J_main=U(Jmax), J_tiny=U(Jt), J=U(Jn), DV=U(DV), DY=U(DY), DB=U(DB), DH=U(DH), Dx=U(Dx), Dy=U(Dy),
                         crude_K1=U(tp * (Dx + Dy)))
        print('a1 %.4f al %+.4f:  |J| <= %.5f (main %.5f, tiny %.1e) ;  D_x <= %.1f (V %.1f Y %.1f B %.2f H %.1f) ; (t/2pi)(D_x+D_y) <= %.4f' %
              (float(a1q), float(alq), U(Jn), U(Jmax), U(Jt), U(Dx), U(DV), U(DY), U(DB), U(DH), U(tp * (Dx + Dy))), flush=True)
    tauB = tp * 2 * (-lam * bq / 2).exp()
    # ---------------- model error (approximants -> exact reference): matB-01 section 5
    eY = arb(json.load(open(OUT + 'yrig.json'))['eY'])
    dw, db, dh, dp, da = arb('9.41e-32'), arb('1.46e-33'), arb('4.48e-33'), arb('1e-29'), arb('8.47e-34')
    eps = arb(0); alm = arb(fmpq(71, 10000)); sl = (2 * Ip * db).sqrt()          # sl: sqrt of the area of one strip |x -+ y - q| <= db in I'^2
    eV = c1 * eb * (-lam * L).exp() * (Ip * m * dw + 2 * sl * (2 * S['v'] + 1) + Ip * S['v'] * 8 * db)     # v: sup diff, slivers at +-b, e^{lam b}
    eYm = alm / (2 * l0) * eb * (-lam * L).exp() * (Ip * eY + 2 * sl * 2 * (S['Y'] + 1) + Ip * S['Y'] * 8 * db)
    eH = Ch * (Ip * (dh + alm * dp) + 2 * sl * 2 * (S['h'] + S['p'] + 1))                                  # Hankel: sup diff, slivers at 1-b
    eB = 2 * (2 * sl * arb(fmpq(1, 2))) / (2 * arb(fmpq(6219, 10000)))                                   # beta and res: strips at +-b
    ePhi = 2 * (arb('1e-14') + arb(fmpq(1, 4)) * arb('1e-13'))                                          # |phi1*-phi1~| <= 1e-14, |phi2*-phi2~| <= 1e-13
    eps = eV + eYm + eH + eB + ePhi
    print('model error terms: V %.1e  Y %.1e  H %.1e  B %.1e  phi %.1e' % (U(eV), U(eYm), U(eH), U(eB), U(ePhi)))
    # |p* - p~| (used in yrig.py and above as <= 1e-29): p* = -(a*+S_{h*})^{-1} h*, p^ = -(a~+S_g)^{-1} g (refaudit Lemma 2, g = h~ 1_[b*,1]),
    # |A^{-1}| <= K = 6.5137 on L^inf (refaudit Lemma 1, window d0 = 1e-6 which contains (a*,h*,b*));  |S_f q| <= 2|f|_inf |q|_1
    Kr = arb('6.5137'); eps4 = arb('2.7e-43'); hbt = arb('3.2e-44'); Pp = S['p']; p1n = Pp * (1 - bq); TVh = S['h1'] * (1 - bq); c_ = S['h1']
    dphat = Kr * (eps4 + hbt + db * Pp * (S['h'] + 2 * TVh) + db ** 2 * Pp * c_)                      # |p^ - p~|  (refaudit 2.3 with d0 = |b*-b~|)
    dpstar = Kr * (da * (Pp + dphat) + 2 * dh * (p1n + dphat) + dh)                                     # |p* - p^|
    print('|p* - p~| <= %.2e  (used: 1e-29)' % U(dphat + dpstar)); assert U(dphat + dpstar) < 1e-29
    print('tau_B <= %.4e ;  eps_model <= %.2e' % (U(tauB), U(eps)))
    print('sup norms:', {k: round(U(x), 3) for k, x in S.items()})
    json.dump(dict(N=N, t=float(t), L=float(L), R=float(R), tp=U(tp), tauB=U(tauB), eps_model=U(eps), corners=res_,
                   sup={k: U(x) for k, x in S.items()}, wb=float(wb.mid()), Yb=float(Yb.mid())), open(OUT + 'crude_N%d.json' % N, 'w'), indent=1)
