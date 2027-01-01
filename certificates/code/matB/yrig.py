# Erdos Problem 170, certificate package.  Piece matB: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matB/yrig.py -- COMPUTER-CHECKED (arb ball arithmetic): sup-norm enclosure of the response function Y around the candidate Y~ of yref.py.

Y (exact reference a*,b*,h*,w*,p*) is the solution in L^inf(b,1) of   A^T Y := a Y(x) + int_b^1 Y(t)[h(x-t)+h(x+t)] dt = W(x) + (W*p)(x)  (x in [b,1]).
refaudit-01 Lemma 1 (certify.log, window d0=1e-6, which contains b*): |(A^T)^{-1}|_{L^inf -> L^inf} <= K' = 4.4493.
Here: Y~ := the candidate (Chebyshev coefficients of yref.py, re-read on the EXACT rational breaks of approx.json), and
    r~ := a~ Y~ + S_{h~}^T Y~ - W~ - W~*p~      on [b~,1]
is computed EXACTLY as a piecewise polynomial (refaudit core.corr, ball arithmetic), |r~| by the l1 norm of Chebyshev coefficients.
Then |Y - Y~| <= K' (|r~| + transfer), transfer = the effect of replacing (a*,h*,w*,p*,b*) by the approximants (all <= 1e-29, see matB-01 2.3).
Nothing of refaudit is modified; core.py and data.py are only imported."""
import sys, json, time
sys.path.insert(0, 'code/refaudit')
from data import *                                    # load(), PW, corr, even, add, supnorm, arb, arb_poly, fmpq, ctx, ...
D_ = 'data/matB/'

def cheb2mono(c):
    """exact conversion sum c_k T_k(z) -> arb_poly in z (c = list of doubles, read exactly)"""
    T0, T1 = arb_poly([1]), arb_poly([0, 1]); out = arb_poly([0]); Ts = [T0, T1]
    for k in range(2, len(c)): Ts.append(arb_poly([0, 2]) * Ts[-1] - Ts[-2])
    for ck, Tk in zip(c, Ts): out += Tk * arb(ck)
    return out

def load_Y(D):
    J = json.load(open(D_ + 'ycand.json')); assert len(J['cheb']) == len(D.P) - 1
    for x, q in zip(J['breaks'], D.P): assert abs(float(x) - float(arb(q).mid())) < 1e-15
    return PW(D.P, [cheb2mono([float(t) for t in c]) for c in J['cheb']])

if __name__ == '__main__':
    ctx.prec = 300; t0 = time.time(); D = load(); a, b, h, w, p, one = D.a, D.b, D.h, D.w, D.p, D.one
    Y = load_Y(D)
    SY = corr(even(Y), h, b, one)                                     # S_h^T Y (both terms h(x-t), h(x+t)) on [b,1]
    Wp = corr(even(w), p, b, one)                                     # (W*p)(x) = int W(x-t)p(t)dt  on [b,1]
    r = add(add(Y.scale(a), SY, 1), add(w, Wp, 1), -1)
    er = supnorm(r); print('residual |r~| <= %s   (%.1f s)' % (arb(er).str(5, radius=False), time.time() - t0), flush=True)
    Ysup = supnorm(Y); Y1 = sum((arb(r_) * (q.integral()(arb(1)) - q.integral()(arb(-1))) for q, r_ in zip([qq * qq for qq in Y.f], Y.r)), arb(0))
    # jumps of Y~ at its interior breaks (the candidate pieces are independent interpolants)
    jmp = [abs(float(arb(Y.f[i + 1](arb(-1)) - Y.f[i](arb(1))).mid())) for i in range(len(Y.f) - 1)]
    jmpup = max(float(arb(abs(Y.f[i + 1](arb(-1)) - Y.f[i](arb(1)))).upper()) for i in range(len(Y.f) - 1))
    Kp = arb('4.4493')
    # transfer (matB-01 2.3): |a*-a~|<=8.47e-34, |h*-h~|<=4.48e-33, |w*-w~|<=9.41e-32, |p*-p~|<=1e-29 (derived there), |b*-b~|<=1.46e-33
    trans = arb('8.47e-34') * Ysup + 2 * arb('4.48e-33') * Ysup + arb('9.41e-32') * (1 + 3) + arb('1.3') * arb('1e-29') + 4 * Ysup * arb('1.46e-33') * 6
    eY = Kp * (er + trans)
    print('sup|Y~| <= %s ; max jump of Y~ at interior breaks %.2e (rigorous <= %.2e) ; Y~(b+) = %s' % (arb(Ysup).str(6, radius=False), max(jmp), jmpup, Y.f[0](arb(-1)).str(15)))
    print('|Y - Y~|_inf on [b,1] <= %s' % arb(eY).str(4, radius=False))
    json.dump(dict(residual=float(arb(er).upper()), Ysup=float(arb(Ysup).upper()), eY=float(arb(eY).upper()), Kprime=4.4493, jump_max=jmpup,
                   Yb=[float(Y.f[0](arb(-1)).lower()), float(Y.f[0](arb(-1)).upper())]), open(D_ + 'yrig.json', 'w'), indent=1)
