# Erdos Problem 170, certificate package.  Piece expchk: Appendix D; verify.py group(s): identity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""expchk/pf.py -- exact lattice calculus (python-flint fmpq) for the discrete analogue of budB's expansions.

A lattice object lives on the integers k (physical point x = k d, d = 1/n).  PF stores
    value cL for k < o,   c[k - o] for o <= k < o + len(c),   value cR for k >= o + len(c).
MEASURES are stored by their masses (cL = cR = 0, finite support); FUNCTIONS by their values (they may have constant tails, e.g. 1 - F,
the step 1_[b,inf), W_c = W - w(b) 1_{|y|>=b}).  A density f has values fv and masses fv*d.
    conv(a, b)(x) = sum_s a(s) b(x - s)      (at least one argument a finite measure; computed EXACTLY, no window, no truncation)
    corr(a, b)(t) = sum_x a(x) b(x + t)      ( = A[a,b] of main-05: image of a x b under (x,y) -> y - x )
    pair(f, m)    = sum_k f(k) m(k)          (m finite)
In this calculus commutativity/associativity of convolution, Fubini, reflection rules hold exactly, so an algebraic identity of the
continuum derivation must hold with residual exactly 0 as soon as the discrete hypotheses it uses hold.
Convolution of finite parts uses fmpq_poly multiplication (FLINT), everything else plain fmpq arithmetic.
"""
from flint import fmpq, fmpq_poly

Z = fmpq(0)
ONE = fmpq(1)
HALF = fmpq(1, 2)


def Q(a, b=1):
    return fmpq(a, b)


class PF:
    __slots__ = ('o', 'c', 'cL', 'cR')

    def __init__(s, o, c, cL=Z, cR=Z):
        s.o = int(o)
        s.c = [v if isinstance(v, fmpq) else fmpq(v) for v in c]
        s.cL = cL if isinstance(cL, fmpq) else fmpq(cL)
        s.cR = cR if isinstance(cR, fmpq) else fmpq(cR)

    # ------------------------------------------------------------------ access
    @property
    def hi(s):                      # exclusive end of the explicit part
        return s.o + len(s.c)

    def at(s, k):
        i = k - s.o
        if i < 0:
            return s.cL
        if i >= len(s.c):
            return s.cR
        return s.c[i]

    def finite(s):
        return s.cL == 0 and s.cR == 0

    def support(s):                 # (lo, hi) inclusive range of nonzero explicit entries (finite objects only)
        assert s.finite()
        nz = [i for i, v in enumerate(s.c) if v != 0]
        if not nz:
            return None
        return s.o + nz[0], s.o + nz[-1]

    def trim(s):
        c = s.c; i0 = 0; i1 = len(c)
        while i0 < i1 and c[i0] == s.cL:
            i0 += 1
        while i1 > i0 and c[i1 - 1] == s.cR:
            i1 -= 1
        return PF(s.o + i0, c[i0:i1], s.cL, s.cR)

    def total(s):
        assert s.finite(), 'total of an infinite object'
        t = Z
        for v in s.c:
            t += v
        return t

    def is_zero(s):
        return s.cL == 0 and s.cR == 0 and all(v == 0 for v in s.c)

    def maxabs(s):
        m = max([abs(v) for v in s.c] + [abs(s.cL), abs(s.cR)])
        return m

    # ------------------------------------------------------------------ linear operations
    def _binop(s, t, f):
        lo = min(s.o, t.o); hi = max(s.hi, t.hi)
        return PF(lo, [f(s.at(k), t.at(k)) for k in range(lo, hi)], f(s.cL, t.cL), f(s.cR, t.cR)).trim()

    def __add__(s, t):
        if not isinstance(t, PF):
            t = const(t)
        return s._binop(t, lambda a, b: a + b)

    __radd__ = __add__

    def __sub__(s, t):
        if not isinstance(t, PF):
            t = const(t)
        return s._binop(t, lambda a, b: a - b)

    def __rsub__(s, t):
        return const(t) - s

    def __neg__(s):
        return PF(s.o, [-v for v in s.c], -s.cL, -s.cR)

    def scale(s, a):
        a = a if isinstance(a, fmpq) else fmpq(a)
        return PF(s.o, [a * v for v in s.c], a * s.cL, a * s.cR)

    def __mul__(s, t):              # pointwise product (or scalar)
        if not isinstance(t, PF):
            return s.scale(t)
        return s._binop(t, lambda a, b: a * b)

    __rmul__ = __mul__

    def __truediv__(s, a):          # by a scalar
        return s.scale(ONE / a)

    def shift(s, t):                # (shift f t)(k) = f(k + t)
        return PF(s.o - t, s.c, s.cL, s.cR)

    def rev(s):                     # f^-(k) = f(-k)
        return PF(-(s.hi - 1), s.c[::-1], s.cR, s.cL)

    def restrict(s, lo, hi):        # finite object, values of s on [lo, hi] (inclusive), 0 elsewhere
        return PF(lo, [s.at(k) for k in range(lo, hi + 1)])

    def values(s, lo, hi):
        return [s.at(k) for k in range(lo, hi + 1)]

    def __repr__(s):
        return 'PF(o=%d, len=%d, cL=%s, cR=%s)' % (s.o, len(s.c), s.cL, s.cR)


# ---------------------------------------------------------------------- constructors
def const(a):
    return PF(0, [], a, a)


def delta(k, mass=ONE):
    return PF(k, [mass])


def step_ge(k0):                    # 1 for k >= k0
    return PF(k0, [], Z, ONE)


def step_lt(k0):                    # 1 for k < k0
    return PF(k0, [], ONE, Z)


def abs_ge(k0):                     # 1 for |k| >= k0 (k0 >= 1)
    return PF(-k0 + 1, [Z] * (2 * k0 - 1), ONE, ONE)


def from_vals(lo, vals):
    return PF(lo, vals).trim()


# ---------------------------------------------------------------------- products
def _polymul(a, b):
    if not a or not b:
        return []
    pa = fmpq_poly(a); pb = fmpq_poly(b)
    r = (pa * pb).coeffs()
    L = len(a) + len(b) - 1
    r = list(r) + [Z] * (L - len(r))
    return r


def conv(a, b):
    """(a*b)(x) = sum_s a(s) b(x-s); at least one of a, b must be finite."""
    if not a.finite():
        a, b = b, a
    assert a.finite(), 'conv of two infinite objects'
    if not a.c:
        return PF(0, [])
    if b.finite():
        return PF(a.o + b.o, _polymul(a.c, b.c)).trim()
    lm = len(a.c); sm = a.total()
    fe = [b.cL] * (lm - 1) + b.c + [b.cR] * (lm - 1)
    prod = _polymul(fe, a.c)
    mid = prod[lm - 1: len(fe)]
    return PF(b.o + a.o, mid, b.cL * sm, b.cR * sm).trim()


def corr(a, b):
    return conv(a.rev(), b)


def pair(f, m):
    """sum_k f(k) m(k); one of them finite (the 'measure')."""
    if not m.finite():
        f, m = m, f
    assert m.finite(), 'pair of two infinite objects'
    s = Z
    for i, v in enumerate(m.c):
        if v != 0:
            s += f.at(m.o + i) * v
    return s


def oscat(f, x):
    return f.at(x) - f.at(0)


def cumsum_le(m):
    """distribution function CS(y) = sum_{j <= y} m(j) of a finite measure, as a function (tail cR = total)."""
    acc = Z; out = []
    for v in m.c:
        acc += v; out.append(acc)
    return PF(m.o, out, Z, acc)


def fdec(q, digits=6):
    """short decimal string of an exact rational"""
    if q == 0:
        return '0'
    return '%.*e' % (digits - 1, float(q)) if abs(float(q)) > 0 else ('%s' % q)
