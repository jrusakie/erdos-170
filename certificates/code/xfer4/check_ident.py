# Erdos Problem 170, certificate package.  Piece xfer4: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""xfer4/check_ident.py -- point checks of the differentiated identities of [xfer4-01] (sections 2 and 3).
The approximants satisfy every identity up to the derivatives of their residuals (<= 1.9e-35 for p, <= 1.7e-23 for Y) and seam terms, so evaluating both
sides on the approximants at arbitrary points tests each FORMULA (signs, atoms, break terms).  This is a CHECK at finitely many points, not a proof step.
Negative controls: the same comparison with one atom term removed or with a wrong sign must fail visibly.  Writes only data/xfer4/check_ident.json."""
import sys, json
sys.path.insert(0, 'code/xfer4')
from xfer import *
r = Ref(verbose=False); B = ybuild(r); a, b, one = r.a, r.bq, r.one; h, p, Ye = r.h, r.p, B['Ye']; X2 = fmpq(6, 5)
cut = min(q for q in r.Wfull.P if q >= fmpq(13, 10)); We = even(restrict_to(r.Wfull, b, cut)); wb = r.w.at(b); pb = p.at(b); hpb = h.der().at(b)
z = fmpq(0); h1, h2, p1, p2, Y1, Y2 = h.der(), h.der().der(), p.der(), p.der().der(), Ye.der(), Ye.der().der(); W1, W2 = We.der(), We.der().der()
def ev(F, x):
    return F.at(x) if F.P[0] < x < F.P[-1] else arb(0)
def conv_sym(F, G, x):                       # int F(x-t) G(t) dt, F given on R by its PW, via reflect
    return ev(corr(F.reflect(), G, x - fmpq(1, 10 ** 6), x + fmpq(1, 10 ** 6)), x)
def cor(F, G, x):                            # int F(s) G(s+x) ds
    return ev(corr(F, G, x - fmpq(1, 10 ** 6), x + fmpq(1, 10 ** 6)), x)
# breaks: b = .1602, 2b = .3204, 3b = .4806, 1-2b = .6796, 1-b = .8398, 1, 1+b = 1.1602; at least two points in every interval between them
pts = [fmpq(k, 1000) for k in (163, 171, 213, 263, 307, 331, 371, 455, 499, 555, 633, 667, 691, 777, 829, 847, 913, 987)]; ptsY = pts + [fmpq(1031, 1000), fmpq(1113, 1000), fmpq(1187, 1000)]
out = {}; bad = {}
def rec(name, x, lhs, terms, ctrl):
    d = abs(lhs - sum(terms, arb(0))).upper(); out.setdefault(name, []).append((float(x.p) / float(x.q), float(d)))
    e = min(float(abs(lhs - sum((t for j, t in enumerate(terms) if j != c), arb(0))).lower()) for c in ctrl if float(abs(terms[c]).lower()) > 0) if any(float(abs(terms[c]).lower()) > 0 for c in ctrl) else None
    bad.setdefault(name, []).append(e)
for t in pts:
    # (P1): a p' = -h' + int h'(x)p(x+t)dx - int p(x)h'(x+t)dx + p(1-t)/a
    rec("a p'", t, a * ev(p1, t), [-ev(h1, t), cor(h1, p, t), -cor(p, h1, t), ev(p, 1 - t) / a], (3,))
    # (P2): a p'' = -h'' + int h'(x)p'(x+t)dx + int p'(x)h'(x+t)dx + p(b+)h'(b+t) + h'(1-t)/a^2 - p'(1-t)/a
    rec("a p''", t, a * ev(p2, t), [-ev(h2, t), cor(h1, p1, t), cor(p1, h1, t), pb * ev(h1, b + t), ev(h1, 1 - t) / a ** 2, -ev(p1, 1 - t) / a], (3, 4, 5))
Wp = lambda x: corr(We, p, x - fmpq(1, 1000), x + fmpq(1, 1000))
STY = lambda x: add(corr(Ye.reflect(), h, x - fmpq(1, 1000), x + fmpq(1, 1000)), corr(Ye, h, x - fmpq(1, 1000), x + fmpq(1, 1000)), 1)
for x in ptsY:
    J = wb / a ** 2; w1b = r.w.der().at(b)
    # (W2): (W*p)'' = int W''(x-y)p(y)dy + sum_c [W']_c p(x-c) + w(b)[p'(x-b)-p'(x+b)]
    w2 = [conv_sym(p, W2, x), w1b * (ev(p, x - b) + ev(p, x + b)), -J * (ev(p, x - (1 - b)) + ev(p, x + (1 - b))), J * (ev(p, x - (1 + b)) + ev(p, x + (1 + b))), wb * (ev(p1, x - b) - ev(p1, x + b))]
    # int W''(x-y) p(y) dy = int W2(s) p(x-s) ds;  W2 even => = int W2(s)p(x+s)ds
    w2[0] = cor(W2, p, x)
    rec("(W*p)''", x, ev(Wp(x).der().der(), x), w2, (1, 2, 4))
    # (S2): (S^T Y)'' = int Y h''(x-.) + int Y h''(x+.) + h'(b+)Y(x-b) - Y'(x-1)/a + Y'(1-x)/a
    s2 = [cor(Ye.reflect(), h2, x), cor(Ye, h2, x), hpb * ev(Ye, x - b), -ev(Y1, x - 1) / a, ev(Y1, 1 - x) / a]
    rec("(S^T Y)''", x, ev(STY(x).der().der(), x), s2, (2, 4))
    # (Y2): a Y'' = W'' + (W*p)'' - (S^T Y)''
    rec("a Y''", x, a * ev(Y2, x), [ev(r.Wfull.der().der(), x)] + w2 + [-q for q in s2], (2, 8, 10))
for k in out: print('%-10s max |lhs - rhs| over %d points: %.3e    smallest residual when one listed atom term is dropped (points where that term is not 0): %.3e'
                    % (k, len(out[k]), max(v for _, v in out[k]), min(e for e in bad[k] if e is not None)))
json.dump(dict(residuals=out, controls=bad), open(OUT + 'check_ident.json', 'w'), indent=0)
