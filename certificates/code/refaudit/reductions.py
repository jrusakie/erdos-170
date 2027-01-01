"""Binary64 operations in a specified order for the localization and kernel tables.

The finite proposals are validated independently. The independent localization
replay still bounds each final functional by ball arithmetic. In the mixture
proof every exponential node is compared with Arb and the sums include their
original gamma bounds. Floating point material is never rounded for comparison.
"""
from functools import lru_cache
import math
from fractions import Fraction
import numpy as np
from numba import njit
from flint import arb, ctx
import binary64 as f

if not __debug__:
    raise RuntimeError("Run without -O")


def vector(x, kind):
    a = np.asarray(x, dtype=np.float64)
    y = f.unary(a.ravel(), kind).reshape(a.shape)
    return y if a.ndim else y[()]


def sin(x):
    return vector(x, 0)


def cos(x):
    return vector(x, 1)


def exp(x):
    return vector(x, 2)


def cosh(x):
    return (exp(x) + exp(-x)) / 2


def sinh(x):
    return (exp(x) - exp(-x)) / 2


@lru_cache(maxsize=32768)
def nearest(op, x, y=0.):
    """Choose one float only when the two directed endpoints round alike."""
    with ctx.workprec(196):
        u, v = arb(float(x)), arb(float(y))
        if op == 'atan2':
            z = arb.atan2(u, v)
        elif op == 'hypot':
            z = (u*u + v*v).sqrt()
        elif op == 'eta':
            z = 1 / (u * u.sqrt())
        elif op in ('sin', 'cos', 'acos', 'exp', 'cosh'):
            z = getattr(u, op)()
        else:
            raise ValueError(op)
        return f.unique64(z)


def mesh(a, b, order):
    """Closed shared cells with the original endpoints and a deterministic mesh."""
    assert 0 < a < b
    if not order:
        span = Fraction.from_float(b) / Fraction.from_float(a)
        order = 1
        while Fraction(5, 4) ** order < span:
            order += 1
    with ctx.workprec(196):
        grid = [a] + [f.unique64((arb(a)**(order-i) * arb(b)**i).root(order))
                      for i in range(1, order)] + [b]
    assert all(v < w for v, w in zip(grid, grid[1:]))
    return grid


@njit(fastmath=False, cache=False)
def vm(a, b):
    assert len(a) == b.shape[0]
    out = np.zeros(b.shape[1])
    for j in range(len(a)):
        for i in range(len(out)):
            out[i] = out[i] + a[j] * b[j, i]
    return out


@njit(fastmath=False, cache=False)
def length(a, b):
    assert len(a) == len(b)
    r = np.empty(len(a))
    for i in range(len(a)):
        u = max(abs(a[i]), abs(b[i]))
        t = min(abs(a[i]), abs(b[i])) / u if u else 0.
        r[i] = u * math.sqrt(1 + t*t)
    return r


@njit(fastmath=False, cache=False)
def ordered(a):
    s = 0.
    for i in range(len(a)):
        s += a[i]
    return s


def total(a):
    return np.float64(ordered(np.asarray(a, dtype=np.float64).ravel()))


@njit(fastmath=False, cache=False)
def rows(a):
    out = np.empty(a.shape[0])
    for i in range(len(out)):
        out[i] = ordered(a[i])
    return out


def power(x, n):
    assert int(n) == n and n >= 0
    v = 1.
    for _ in range(n):
        v = v * x
    return v


@njit(fastmath=False, cache=False)
def kernel(a, b, first, n):
    """Coefficient first+k of the full product, zero outside its support.

    For each k we accumulate a[i]*b[first+k-i] in increasing i. Blocking
    interleaves disjoint coefficients without changing that order.
    """
    assert first >= 0 and n >= 0
    out = np.zeros(n)
    for start in range(0, n, 2048):
        end = min(start + 2048, n)
        for i in range(max(0, first+start-len(b)+1), min(len(a), first+end)):
            left = max(start, i-first)
            right = min(end, len(b)+i-first)
            for k in range(left, right):
                out[k] = out[k] + a[i]*b[k+first-i]
    return out


def convolve(a, b, first=0, n=None):
    assert a.ndim == b.ndim == 1 and len(a) and len(b)
    assert a.dtype == b.dtype == np.float64
    assert np.isfinite(a).all() and np.isfinite(b).all()
    if n is None:
        n = len(a) + len(b) - 1
    out = kernel(np.ascontiguousarray(a), np.ascontiguousarray(b), first, n)
    assert np.isfinite(out).all()
    return out


@njit(fastmath=False, cache=False)
def proposal(z, x, w, u, v):
    """Quadrature estimate used to select the initial cover threshold only."""
    a = np.zeros(len(z))
    b = np.zeros(len(z))
    for i in range(len(z)):
        for j in range(len(x)):
            s, c = f.sc(z[i]*x[j])
            a[i] += (c*u[j])*w[j]
            b[i] += (s*v[j])*w[j]
    return a, b


def upper(x):
    """Directed binary64 upper bound with a ball comparison after conversion."""
    v = math.nextafter(float(x.upper()), math.inf)
    assert math.isfinite(v) and arb(v) > x
    return v


def lower(x):
    v = math.nextafter(float(x.lower()), -math.inf)
    assert math.isfinite(v) and arb(v) < x
    return v


def centred(x):
    """Encode the midpoint and an outward radius including conversion error."""
    centre = float(x.mid())
    radius = max(math.ulp(centre), upper(abs(x - arb(centre))))
    assert arb(centre) - arb(radius) < x < arb(centre) + arb(radius)
    return [centre, radius]


def envelope_weight(c, weight):
    # Cover the binary64 value and the printed decimal under either convention.
    q = Fraction(str(weight))
    t = arb(weight).union(arb(q.numerator) / q.denominator)
    h = arb(1) / 100 if c == 100 else arb(11) / 2000 if c == 120 else 5 / (arb(c)*arb(c).sqrt())
    if abs(h - t) < abs(h) * arb('1e-14'):
        t = t.union(h)
    return t


def check_mixture(m1, m2, m3, K2lo, F1lo, F2lo, F3lo, Delta1, absK1, dl, gam, eta):
    """A second conservative floor for rounding in the final affine sums.

    The interval for each weight lies within 1e-14 relative error of its
    stored value. The separate error terms in the kernel estimates are
    retained. This guard additionally subtracts 1e-12 times a sum of
    absolute terms after interpolation, before any positivity decision.
    """
    assert np.all(np.isfinite(gam)) and np.all(gam < 1.3)
    scale = ((np.abs(F1lo) + np.abs(F2lo) + np.abs(F3lo) +
              np.abs(Delta1) + absK1*np.abs(dl)) + eta*(2.3+gam)*np.abs(K2lo))
    guard = scale*1.e-12 + 1.e-300
    return all(np.all(np.isfinite(y)) and np.all(y > guard) for y in (m1, m2, m3))
