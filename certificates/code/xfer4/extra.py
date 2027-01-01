# Erdos Problem 170, certificate package.  Piece xfer4: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""xfer4/extra.py -- item (3), leftover a-priori bounds: third and fourth derivatives of the EXACT h and W from the tight genuine sups of xfer.json
(note [xfer4-01] section 6.3).  coreT4 (its H-list) takes |h'''| <= 38.6, |W'''| <= 56.7, |w'''| <= 59.8 from refaudit and |W''''| <= 1e4 as a
'generous' number; here |h'''|, |W'''|, |h''''|, |W''''| are bounded directly from the equations.  Also compares coreT4's a-priori p'', Y'', zeta^''
with xfer4's.  Reads data/xfer4/xfer.json and data/coreT4/transfer_items.json; writes data/xfer4/extra.json only."""
import sys, json
sys.path.insert(0, 'code/xfer4')
from xfer import *
def main():
    X = json.load(open(OUT + 'xfer.json'))['res']; T = {k: [des(z) for z in v] for k, v in X['tight'].items()}; C = {k: [des(z) for z in v] for k, v in X['crude'].items()}
    S = {k: des(v) for k, v in X['summary'].items()}; am, om = S['am'], S['om']; r = Ref(verbose=False); TV = U(r.R['TVh'] + r.R['TE'])
    s0h, s1h, s2h = T['h']; W0, W1, W2 = T['W [b,1.32]']; j2h = U(s2h + s1h / am ** 2)                       # sum of |jumps of h''| (b and 1-b)
    # a h''' = int h'(y)h''(y+t)dy + h''(1-t)/a
    h3 = U(s2h * (TV + 1 / am) / am)
    # a h'''' = int h'(y)h'''(y+t)dy + [h'']_{1-b} h'(1-b-t) - h'''(1-t)/a
    h4 = U((h3 * TV + s1h ** 2 / am ** 2 + h3 / am) / am)
    # a W''' = -int h'''(u)W(x-u)du - sum_c [h'']_c W(x-c) - h'(b+)W'(x-b) + W''(x-1)/a
    W3 = U((W0 * om * h3 + W0 * j2h + s1h * W1 + W2 / am) / am)
    # a W'''' = -int h''''(u)W(x-u)du - sum_c [h''']_c W(x-c) - sum_c [h'']_c W'(x-c) - h'(b+)W''(x-b) + W'''(x-1)/a      (h''' jumps only at b, 1-b)
    W4 = U((W0 * om * h4 + W0 * 2 * h3 + W1 * j2h + s1h * W2 + W3 / am) / am)
    out = {}
    def put(k, v, lim=None):
        out[k] = ser(v); print('  %-52s %s%s' % (k, arb(v).str(8, radius=False), '' if lim is None else '   (<= %s: %s)' % (lim, bool(v <= arb(lim)))))
        if lim is not None: assert bool(v <= arb(lim)), k
    print('genuine sups of the exact functions, from the equations and the tight sups of orders 0-2 (W on [b,1.32])')
    put("sup|h*'''|", h3); put("sup|h*''''|", h4); put("sup|W*'''|", W3); put("sup|W*''''|", W4, '1e4')
    J = json.load(open('data/coreT4/transfer_items.json'))
    print("xfer4's genuine sups against the a-priori sups printed in coreT4-01 (p'' 381.4, Y'' 739.4, zeta^'' 463)")
    put("sup|p*''|", T['p'][2], '381.4'); put("sup|Y*''|", T['Y'][2], '739.4'); put("sup|zeta^*''|", T['zeta^ (0,1.2]'][2], '463')
    E = {k: arb(repr(v)) for k, v in J['constants'].items()}
    print('coreT4 inputs (stored floats) against the exact-input values of xfer.py: relative excess of the exact value (positive = coreT4 input rounded down)')
    for k, kk in (('Ea', 'Ea'), ('Eb', 'Eb'), ('Eh', 'Eh'), ('Eh1', 'Eh1'), ('Eh2', 'Eh2'), ('Ew', 'Ew'), ('Ew1', 'Ew1'), ('Ew2', 'Ew2'), ('EW', 'EW'), ('EW1', 'EW1'), ('EW2', 'EW2'),
                  ('Ep', 'Ep'), ('Ep1', 'Ep1r'), ('EYa', 'EYa'), ('EY1', 'EY1r'), ('Ephi1', 'E1phi'), ('Ephi2', 'E2phi')):
        print('  %-6s %+.2e' % (k, float((S[kk] - E[k]) / E[k])))
    json.dump(out, open(OUT + 'extra.json', 'w'), indent=0)
if __name__ == '__main__': main()
