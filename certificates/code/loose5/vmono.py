# Erdos Problem 170, certificate package.  Piece loose5: Appendix I; verify.py group(s): transfer.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""loose5/vmono.py -- item (1): monotonicity in (V, delta, H1, H2, H3) of every perturbation bound of the small-V certificate code/e2run/s/final_x.py.
Note [loose5-01], part 1.  Writes data/loose5/vmono.json only.

(a) TYPE CHECK (COMPUTER-CHECKED, structural).  The text of final_x.py up to the Q* section (constants and the functions eps_n, Jcost, eps_L, lipL, eps_E, lipE, eps_C) is
    executed with V, DEL, H1F, H2F, H3F replaced by objects of class M that carry a direction: d = +1 (-1) means "nondecreasing (nonincreasing) in each of
    V in [0,V_s], delta in [0,.055], H1 in [0,1.08], H2 in [0,7e-4], H3 in [0,3e-6]", d = 0 "constant".  An operation is accepted only when the rule below
    proves the direction of the result; otherwise the run stops:
      x + y: equal directions (or one constant);  -x: flips;  x y: both nonnegative and equal directions, or constant of known sign;  1/x: x > 0, flips;
      sqrt (x >= 0), exp, x^2 (x >= 0), cosh (x >= 0): keep;  min, max: equal directions.
    Nonnegativity on the box is read off the values at the two corners of the box (monotone function: range = [corner, corner]) or is structural
    (abs, max(.,0), and the inputs gamma >= 0, d1 >= 0, a1 > 0 of the budget box).
    E1 enters as a leaf (its monotonicity is Lemma 1.3 of the note: J(mu_s, V) is increasing in V).
    Every result must have d = +1 (or 0) and its value at the top corner must be the number final.py uses.
(b) CONTROL (NUMERICAL): the same functions at random smaller (V, delta, H1, H2, H3) are <= the values at the top corner.
(c) WINDOWS (COMPUTER-CHECKED, arb): for every constant of funcs.py taken over a window, the window needed for all |S| <= .11, |Z| <= .05, |T| <= .16,
    |u| <= .055, x in [0,b*], t in [b*,1] is contained in the window used, or the constant over the needed window is <= the one used.
(d) SANITY (NUMERICAL): the law/filter lemmas behind Pt, Et, E1, EKk, EJ, EK, Ae against random symmetric laws and random signed even measures."""
import sys, json, time, random, math
sys.dont_write_bytecode = True
ROOT = '.'
sys.path.insert(0, ROOT + '/code/fix3s'); sys.path.insert(0, ROOT + '/code/e2run/s')
from flint import arb, fmpq, ctx
SRC = open(ROOT + '/code/e2run/s/final_x.py').read()
HEAD = SRC[:SRC.index('# ---------------- Q* from the seven numbers')]
OUTL = ROOT + '/data/loose5/'

class M:
    n_ops = 0; declared = {}
    __slots__ = ('b', 't', 'd', 'nn')
    def __init__(s, b, t, d, nn=False):
        s.b, s.t, s.d = arb(b), arb(t), d; s.nn = bool(nn) or bool((s.b if d >= 0 else s.t).lower() >= 0)     # infimum on the box: bottom corner (d >= 0) or top corner
    @staticmethod
    def lift(x):
        if isinstance(x, M): return x
        x = arb(x); return M(x, x, 0)
    @staticmethod
    def dirs(x, y, what):
        if x.d == 0: return y.d
        if y.d == 0 or y.d == x.d: return x.d
        raise ArithmeticError('directions do not match in ' + what)
    def pos(s): return bool((s.b if s.d >= 0 else s.t).lower() > 0)
    def npos(s): return bool((s.t if s.d >= 0 else s.b).upper() <= 0)
    def __add__(s, o): o = M.lift(o); M.n_ops += 1; return M(s.b + o.b, s.t + o.t, M.dirs(s, o, '+'), s.nn and o.nn)
    __radd__ = __add__
    def __neg__(s): return M(-s.b, -s.t, -s.d)
    def __sub__(s, o): return s + (-M.lift(o))
    def __rsub__(s, o): return M.lift(o) + (-s)
    def __mul__(s, o):
        o = M.lift(o); M.n_ops += 1; x, y = (s, o) if s.d == 0 else (o, s)
        if x.d == 0 and y.d == 0: return M(x.b * y.b, x.t * y.t, 0, x.nn and y.nn)
        if x.d == 0:
            if x.nn: return M(x.b * y.b, x.t * y.t, y.d, y.nn)
            if x.npos(): return M(x.b * y.b, x.t * y.t, -y.d)
            raise ArithmeticError('constant of unknown sign times a variable: %s' % x.t.str(5))
        if x.nn and y.nn: return M(x.b * y.b, x.t * y.t, M.dirs(x, y, '*'), True)
        raise ArithmeticError('product of variables without sign')
    __rmul__ = __mul__
    def inv(s):
        if s.d == 0: return M(1 / s.b, 1 / s.t, 0)
        assert s.pos(); M.n_ops += 1; return M(1 / s.b, 1 / s.t, -s.d, True)
    def __truediv__(s, o): return s * M.lift(o).inv()
    def __rtruediv__(s, o): return M.lift(o) * s.inv()
    def __pow__(s, k):
        assert k == 2
        if s.d == 0: return M(s.b ** 2, s.t ** 2, 0, True)
        assert s.nn; M.n_ops += 1; return M(s.b ** 2, s.t ** 2, s.d, True)
    def sqrt(s): assert s.nn; M.n_ops += 1; return M(s.b.sqrt(), s.t.sqrt(), s.d, True)
    def exp(s): M.n_ops += 1; return M(s.b.exp(), s.t.exp(), s.d, True)
    def cosh(s): assert s.nn; M.n_ops += 1; return M(s.b.cosh(), s.t.cosh(), s.d, True)
    def min(s, o): o = M.lift(o); M.n_ops += 1; return M(s.b.min(o.b), s.t.min(o.t), M.dirs(s, o, 'min'), s.nn and o.nn)
    def max(s, o): o = M.lift(o); M.n_ops += 1; return M(s.b.max(o.b), s.t.max(o.t), M.dirs(s, o, 'max'), s.nn or o.nn)
    def __abs__(s): assert s.d == 0; return M(abs(s.b), abs(s.t), 0, True)
    def __gt__(s, o): assert s.d == 0; return s.t > M.lift(o).t
    def __lt__(s, o): assert s.d == 0; return s.t < M.lift(o).t

def rep(t, a, c):
    assert t.count(a) == 1, (t.count(a), a); return t.replace(a, c)

def typed_namespace():
    t = HEAD
    t = rep(t, "arb('0.05'), arb('0.055')\n", "arb('0.05'), arb('0.055'); DEL = VAR(DEL)\n")
    t = rep(t, "H1F, H2F, H3F = arb(FL['H1']), arb(FL['H2']), arb(FL['H3'])", "H1F, H2F, H3F = VAR(arb(FL['H1'])), VAR(arb(FL['H2'])), VAR(arb(FL['H3']))")
    t = rep(t, "V = VS; s2", "V = VAR(VS); s2")
    t = rep(t, "E1 = E1bound(V)\n", "E1 = VAR(E1bound(VS))\n")
    t = rep(t, "def F(k): return desI(Fj[k])", "def F(k): return LIFT(desI(Fj[k]))")
    t = rep(t, "(arb(x) - b)", "(LIFT(x) - b)")
    ns = dict(VAR=lambda x: M(arb(0), x, 1), LIFT=M.lift, __name__='typed_final'); exec(compile(t, 'final.py[typed]', 'exec'), ns); return ns

def scaled_namespace(fv, fd, f1, f2, f3):
    """final.py's own code at (V, delta, H1, H2, H3) = factors x top corner"""
    t = HEAD
    t = rep(t, "arb('0.05'), arb('0.055')\n", "arb('0.05'), arb('0.055'); DEL = DEL * %r\n" % fd)
    t = rep(t, "H1F, H2F, H3F = arb(FL['H1']), arb(FL['H2']), arb(FL['H3'])", "H1F, H2F, H3F = %r * arb(FL['H1']), %r * arb(FL['H2']), %r * arb(FL['H3'])" % (f1, f2, f3))
    t = rep(t, "V = VS; s2", "V = VS * %r; s2" % fv)
    ns = dict(__name__='scaled_final'); exec(compile(t, 'final.py[scaled]', 'exec'), ns); return ns

def windows(out):
    """(c): needed window versus used window, for every windowed constant of funcs.py"""
    from svbase import Base, jumps_kinks, sup2, sup_abs, rngPW, corr, add, restrict_to, EBQ, des, U, shift
    import funcs
    S = Base(verbose=False); b = S.b; one = fmpq(1); q = lambda n, d=100: fmpq(n, d); Fj = json.load(open(ROOT + '/data/fix3s/funcs.json'))
    F = lambda k: des(Fj[k]); e = EBQ; rows = []
    # (name, needed [lo,hi] (exact b* replaced by b~ -+ EBQ, outward), used [lo,hi])
    m, u, z = q(11), q(11, 200), q(5)                                               # |S| <= .11, |u| <= .055, |z| <= .05
    tab = [('Fh, W*p at x+S', -m, b + e + m, -m, b + m), ('P5 at T', -m - z, m + z, -q(16), q(16)), ('P6 at x+S and T', -m - z, b + e + m, -q(16), b + m), ('Fh, zeta, SpY at t+S', b - e - m, one + m, b - m, q(111)),
           ('Jb: h^\', p\' and jumps on b+x+S', b - e, 2 * b + 2 * e + m, b, b + q(27)), ('T2, S13: b+T+x', b - e, b + e + m + z, b, b + q(17)), ('G6, G15: x+S', b - e, b + e + m, b, b + q(12)),
           ('J1: 1-x-u', one - b - e - m, one, q(72), one), ('cp Wc, Yc: s-x-u and s-u, s in I', -2 * u - e, one + 2 * u, -m, q(111)), ('cp hc, pc: s+x+u and s+u, s in I', b - e - 2 * u, one + b + e + 2 * u, b - m, q(127)),
           ('cp We, Yev: t-s-u', b - e - one - 2 * u, one - b + e + 2 * u, -q(95), q(95)), ('cp W, Y (Delta): s-u-z', b - e - 2 * u - z, one + 2 * u + z, b - q(16), q(116)), ("sup|W'|: s, s-x, t-s for s in I", b - e, one + u, b, q(111)), ('costs: t+S', b - e, one + m, b, q(111))]
    for nm, l0, h0, l1, h1 in tab:
        gl, gh = float(arb(l1 - l0)), float(arb(h0 - h1)); rows.append(dict(use=nm, needed=[float(arb(l0)), float(arb(h0))], used=[float(arb(l1)), float(arb(h1))], excess_left=max(gl, 0), excess_right=max(gh, 0)))
        print('  %-42s needed [%+.6f,%+.6f] used [%+.6f,%+.6f]  outside by %.2e (left) %.2e (right)' % (nm, rows[-1]['needed'][0], rows[-1]['needed'][1], rows[-1]['used'][0], rows[-1]['used'][1], max(gl, 0), max(gh, 0)))
    # the needed window is not contained in the used one in two places: constants recomputed on the needed window (plus margin); left slivers of length <= EBQ are covered by transfer.py's strips
    hp, pp = S.h.der(), S.p.der(); hi = 2 * b + m + q(1, 10 ** 6)
    a1, a2 = sup_abs(hp, b, hi), sup_abs(pp, b, hi); sj1 = funcs.ksum(S.h, b, hi)[0]; sj2 = funcs.ksum(S.p, b, hi)[0]
    for nm, v, k in (("sup|h'| on [b,2b+.11]", a1, "sup|h'| [b,b+.27]"), ("sup|p'| on [b,2b+.11]", a2, "sup|p'| [b,b+.27]"), ('jumps of h on [b,2b+.11]', sj1, 'h sumJ (b,b+.27]'), ('jumps of p on [b,2b+.11]', sj2, 'p sumJ [b,b+.27]')):
        ok = bool(U(v) <= U(F(k)) * (1 + arb('1e-12')) + arb('1e-30')); print('  %-28s = %s ; used (%s) = %s ; no larger: %s' % (nm, v.str(10), k, F(k).str(10), ok)); out.setdefault('needed_vs_used', {})[nm] = [U(v).str(12, radius=False), U(F(k)).str(12, radius=False), ok]; assert ok
    new = [x for x in S.h.P if b + q(27) < x <= hi] + [x for x in S.p.P if b + q(27) < x <= hi]; print('  partition points of h~, p~ in (b+.27, 2b+.11]:', new); assert not new
    ext = [(nm, G, x, j, k) for nm, G in (('hc', S.hc), ('pc', S.pc)) for x, j, k in jumps_kinks(G) if q(127) < x < q(13, 10)]
    lastpiece = all(G.f[-1].length() <= 1 and G.P[-2] == one for G in (S.hc, S.pc)); print('  h_c, p_c on [1,1.3] constant: %s ; breaks in (1.27,1.3): %s' % (lastpiece, ext)); assert lastpiece and not ext
    out['windows'] = rows; out['hc_pc_constant_on_[1,1.3]'] = lastpiece

def sanity(ns, n=4000, seed=5):
    """(d) NUMERICAL: random symmetric laws k on (-c,c) (atoms +-z_i) with E Z^2 = 2V, V <= V_s; random signed even M = sum m_i (delta_{u_i}+delta_{-u_i})/2"""
    rnd = random.Random(seed); lam = 4.0; c = .05; VS = float(ns['VS']); mx = {}
    def rec(k, r): mx[k] = max(mx.get(k, 0.0), r)
    def int_steps(pts, g):          # 2 int_0^inf g(y)^2 e^{lam y} dy, g constant between consecutive pts
        s = 0.0; y0 = 0.0
        for y1 in pts: s += g((y0 + y1) / 2) ** 2 * (math.exp(lam * y1) - math.exp(lam * y0)) / lam; y0 = y1
        return 2 * s
    for _ in range(n):
        V = VS * rnd.choice([1, 1, rnd.random(), 10 ** -rnd.uniform(0, 6)]); m = rnd.randint(1, 5); z = [math.exp(rnd.uniform(math.log(1e-7), math.log(.0499))) for _ in range(m)]; w = [rnd.random() ** 3 for _ in range(m)]
        q0 = sum(a * y * y for a, y in zip(w, z)); f = 2 * V / q0; w = [a * f for a in w]           # sum w z^2 = 2V ; the remaining mass sits at 0
        if sum(w) > 1: k = max(z); s_ = math.sqrt(2 * V); z, w = [s_], [1.0]
        G = lambda y: sum(a for a, x in zip(w, z) if x > y) / 2                                       # P(Z > y), y > 0
        rec('E1^2 (law): int e^{lam|y|} e_k^2 / E1^2', int_steps(sorted(z), G) / float(ns['E1']) ** 2)
        sg2 = 2 * V; xi = math.exp(rnd.uniform(math.log(1e-6), math.log(.05)))
        rec('Pt', sum(a for a, x in zip(w, z) if x >= xi) / 2 / float(ns['Pt'](arb(sg2), arb(xi)))); rec('Et', sum(a * max(x - xi, 0) for a, x in zip(w, z)) / 2 / float(ns['Et'](arb(sg2), arb(xi))))
        ky = lambda y: sum(a * max(x - y, 0) for a, x in zip(w, z)) / 2; N = 400; Z = max(z); h = Z / N
        rec('EKk^2 (law)', 2 * sum(ky((i + .5) * h) ** 2 * math.exp(lam * (i + .5) * h) for i in range(N)) * h / (math.exp(lam * c) * V * math.sqrt(2 * V) / 2))
        # signed even M, int M = 1, supp in [-.055,.055]
        d = .055 * rnd.random(); mu = rnd.randint(1, 5); us = [d * rnd.random() ** rnd.choice([1, 3]) for _ in range(mu)]; ms = [rnd.uniform(-1, 1) for _ in range(mu)]; m0 = 1 - sum(ms)
        A1 = abs(m0) + sum(map(abs, ms)); A2 = sum(abs(a) * x for a, x in zip(ms, us)); B3 = sum(abs(a) * x * x for a, x in zip(ms, us)); el = math.exp(lam * d)
        eM = lambda y: sum(a for a, x in zip(ms, us) if x > y) / 2
        rec('EJ^2 (filter)', int_steps(sorted(us), eM) / (A1 * (A2 / 2 + el * B3))); kM = lambda y: sum(a * max(x - y, 0) for a, x in zip(ms, us)) / 2; h = max(us) / N
        rec('EK^2 (filter)', 2 * sum(kM((i + .5) * h) ** 2 * math.exp(lam * (i + .5) * h) for i in range(N)) * h / (A2 * B3 * el))
        rec('Ae (filter)', (abs(m0) + sum(abs(a) * math.exp(2 * x) for a, x in zip(ms, us))) / (A1 + 2 * math.exp(2 * d) * A2))
    return mx

def main():
    t0 = time.time(); out = {}
    import final_x as FO                                                               # the original (module level only reads data; run() is not called)
    T = typed_namespace(); print('typed copy of final_x.py (first %d lines) executed; V_s = %s' % (HEAD.count('\n'), FO.VS.str(12)), flush=True)
    names = ['s2', 'sS', 'sT2', 'sT', 'eLd', 'EJ', 'EK', 'EJ0', 'EK0', 'Ae', 'E1', 'EKk', 'no_I', 'ni_I', 'no_Id', 'ni_Id', 'wo_I', 'wi_I', 'wo_Id', 'wi_Id']
    same = lambda x, y: bool(x.overlaps(y)) and abs(float(x.upper()) - float(y.upper())) <= 1e-12 * (1 + abs(float(y)))
    rows = {}
    for k in names:
        x = T[k]; assert isinstance(x, M) and x.d == 1 and x.nn, k; assert same(x.t, getattr(FO, k)), k
        rows[k] = dict(direction='+', at_bottom=x.b.str(6), at_top=x.t.str(10)); print('  %-6s nondecreasing: from %s (all variables 0) to %s' % (k, x.b.str(6), x.t.str(10)))
    out['scalars'] = rows
    pc = FO.param_cells(); K = M.lift; cnt = dict(eps_n=0, Jcost=0, eps_C=0, eps_L=0, lipL=0, eps_E=0, lipE=0)
    def nnc(x): return M(x, x, 0, True)
    ratq = FO.ratq; xis = [0] + [arb(fmpq(j, 4000)) for j in (1, 2, 5, 20, 100, 400, 640)] + [arb('1e-4')]
    def chk(nm, x, y):
        x = K(x); assert x.d in (0, 1), (nm, x.d); assert same(x.t, arb(y)), (nm, x.t, y); cnt[nm] += 1
    for (p0, p1, g0, g1, a1lo, a1hi) in pc:
        ap = FO.iv(p0, p1); ga = FO.iv(g0, g1); a1 = FO.iv(a1lo, a1hi); al = a1 - FO.a0; c1 = 1 / FO.a0 - ap / FO.a0 ** 2; d1 = (ga + al * al / a1) / FO.a0 ** 2       # as in final.run()
        chk('eps_n', T['eps_n'](K(ap), nnc(a1), nnc(ga), nnc(d1), nnc(c1)), FO.eps_n(ap, a1, ga, d1, c1)); chk('eps_C', T['eps_C'](K(ap)), FO.eps_C(ap))
        for xi in xis: chk('Jcost', T['Jcost'](xi, K(ap), nnc(a1), nnc(ga)), FO.Jcost(xi, ap, a1, ga))
    aps = sorted(set([c[0] for c in pc] + [c[1] for c in pc]))
    for p in aps:
        p = arb(p)
        for x, y in zip(T['eps_L'](K(p)), FO.eps_L(p)): chk('eps_L', x, y)
        for x, y in zip(T['lipL'](K(p)), FO.lipL(p)): chk('lipL', x, y)
        chk('eps_E', T['eps_E'](K(p)), FO.eps_E(p))
        for x, y in zip(T['lipE'](K(p)), FO.lipE(p)): chk('lipE', x, y)
    print('(a) type check passed: %d operations; evaluations certified nondecreasing in (V, delta, H1, H2, H3): %s  (%.0f s)' % (M.n_ops, cnt, time.time() - t0), flush=True); out['type_check'] = dict(operations=M.n_ops, evaluations=cnt, cells=len(pc), alphas=len(aps))
    # negative control: the type checker must refuse a non-monotone expression
    try: v = T['V']; v * (1 - v / FO.VS); raise SystemExit('checker accepted a non-monotone expression')
    except ArithmeticError as ex_: print('    negative control: V (1 - V/V_s) refused (%s)' % ex_)
    # (b)
    rnd = random.Random(1); worst = {}; nb = 0
    top = {}
    for f in [(1, 1, 1, 1, 1)] + [tuple(rnd.choice([1.0, rnd.random(), 10 ** -rnd.uniform(0, 8)]) for _ in range(5)) for _ in range(40)]:
        ns = scaled_namespace(*[float(v) for v in f]); vals = {}
        for i in (0, 700, 1300, len(pc) - 1):
            p0, p1, g0, g1, a1lo, a1hi = pc[i]; ap = FO.iv(p0, p1); ga = FO.iv(g0, g1); a1 = FO.iv(a1lo, a1hi); al = a1 - FO.a0; c1 = 1 / FO.a0 - ap / FO.a0 ** 2; d1 = (ga + al * al / a1) / FO.a0 ** 2
            vals['eps_n', i] = ns['eps_n'](ap, a1, ga, d1, c1); vals['eps_C', i] = ns['eps_C'](ap); vals['eps_L', i] = ns['eps_L'](arb(p1))[0]; vals['eps_E', i] = ns['eps_E'](arb(p1)); vals['lipL', i] = ns['lipL'](arb(p1))[0]
            for xi in (0, arb('1e-3'), arb('.05')): vals['Jcost', i, float(xi)] = ns['Jcost'](xi, ap, a1, ga)
        if not top: top = vals; continue
        nb += 1
        for k in vals: worst[k[0]] = max(worst.get(k[0], -9), float(vals[k].upper()) / float(top[k].upper()))
    print('(b) control (NUMERICAL): %d random points of the box, max value/top value: %s' % (nb, {k: round(v, 6) for k, v in worst.items()})); assert all(v <= 1 + 1e-9 for v in worst.values()); out['control'] = worst
    print('(c) windows'); windows(out)
    mx = sanity(vars(FO)); print('(d) sanity (NUMERICAL), max ratio true/bound over 4000 random laws and filters:'); [print('  %-45s %.4f' % kv) for kv in mx.items()]; out['sanity'] = mx; assert all(v <= 1 + 1e-6 for v in mx.values())
    # numbers quoted in the note
    out['V_s'] = FO.VS.str(15); out['E1'] = FO.E1.str(12); out['mu_s'] = (1 / (32 * FO.VS).sqrt()).str(10)
    out['time'] = time.time() - t0; json.dump(out, open(OUTL + 'vmono.json', 'w'), indent=1); print('done %.0f s -> data/loose5/vmono.json' % (time.time() - t0))

if __name__ == '__main__':
    main()
