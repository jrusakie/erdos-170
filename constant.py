#!/usr/bin/env python3
"""constant.py - the restricted sparse-ruler constant c = m_*, computed from nothing and certified.

    python3 constant.py                      40 decimals of m_* (a few seconds)
    python3 constant.py --digits 100         100 decimals
    python3 constant.py --claim M R          additionally prove |m_* - M| <= R
    python3 constant.py --controls           negative controls: falsified runs, each of which must be refused

Exit code 0 only if every inequality below has been proved in ball arithmetic; 1 otherwise.
Requirements: python-flint 0.9.0, numpy 2.5.x (tested 2.5.5), Python 3.12.  No data file is read or written.

DEFINITION.  Write (f*g)(t) = int f(x) g(x+t) dx (correlation, not convolution).  Consider numbers a > 0, 0 < b < 1/2 and
bounded Borel functions h,w on [b,1], extended by 0, with

    (E1)  a h(t) + (h*h)(t) = 1                                 for b <= t <= 1,   and h(b) = 0,
    (E2)  a w(x) + int_b^1 w(t) [h(x-t) + h(x+t)] dt = 1        for b <= x <= 1    (a linear equation for w),
    (E3)  int_b^1 w(t) h(t) dt = 1.

THEOREM (proved by each successful run together with the argument in the comments of `certify`; the paper proves the same
statement in Section 3 and Appendix A, and the sharper bound for the mass in Section 11).  In the window

    |a - 0.6266| <= 0.017,    0.160103 <= b <= 0.160297,    |h(t) - f0(t)| <= 0.017 for 0 <= t <= 1,
    f0 = 0 on [0, 0.1602),    f0 = 1.5959 on (0.8398, 1],   and between, with u = 3t - 3/2,
    f0 = 1.11 + 0.928 u - 0.352 u^2 - 0.149 u^3 + 0.05 u^4 + 0.009 u^5,

there is exactly one solution (a_*, b, h_*).  Put m_* := a_* + int h_*.  The measure mu_* = a_* delta_0 + h_*(x) dx has
mass m_* and is feasible: its correlation with itself is >= Lebesgue measure on [-1,1].  The numbers m_*, m_*^2, a_*, b
lie in the printed intervals.  The window is the one of the paper and does not depend on --digits, so all runs enclose
the same numbers.

Theorem 1.1 of the paper proves that m_* is the MINIMAL mass of a feasible measure, so c = m_*. This program computes m_*.

STRUCTURE.  Part 1: calculus of piecewise polynomials with ball coefficients.  Part 2: a solver.  It uses floating point
and its output is only a candidate.  Part 3: `certify`, the proof.  It uses only the candidate and Part 1.
"""
import argparse
import bisect
import sys
import time

import flint
import numpy as np
from flint import arb, arb_mat, arb_poly, ctx, fmpq
from numpy.polynomial import legendre

# The window of the theorem, and the working radii of the proof.  They are fixed numbers, the same for every precision.
B_MIN, B_MAX = fmpq(160103, 10**6), fmpq(160297, 10**6)
A_MID, A_RAD, H_RAD = fmpq(6266, 10**4), fmpq(17, 1000), fmpq(17, 1000)
F0_LEFT, F0_RIGHT, F0_TOP = fmpq(1602, 10**4), fmpq(8398, 10**4), fmpq(15959, 10**4)
F0 = [fmpq(k, 1000) for k in (1110, 928, -352, -149, 50, 9)]
D0 = fmpq(1, 10**4)                                     # all b' with |b'-b~| <= D0 are treated; they cover [B_MIN,B_MAX]
RHO = fmpq(5, 1000)                                     # operator norms are uniform for |a-a~|, sup|h-h~| <= RHO
BALL_A, BALL_H = fmpq(171, 10**4), fmpq(177, 10**4)     # ball around the candidate in which solutions are unique


class Refused(Exception):
    """raised as soon as an inequality of the proof cannot be established"""


def need(condition, text):
    # A comparison of balls is True only if it holds for all points of the balls.
    if not bool(condition):
        raise Refused(text)


# =====================================================================================================================
# Part 1.  Piecewise polynomials on exact rational partitions, coefficients = balls (python-flint `arb`).
# =====================================================================================================================
def up(x):
    """exact upper bound of |x|"""
    return arb(x).abs_upper()


def hi(x):
    return arb(x).upper()


def lo(x):
    return arb(x).lower()


def above(x, down=False):
    """x > 0 as a decimal with three digits, rounded up (or down): the printed bound is itself a valid bound"""
    x, e = arb(x), 0
    need(x.is_finite(), 'printing: a bound is not finite')
    if not bool(x > 0):
        return '0' if bool(x == 0) else str(x)
    while bool(x >= arb(10)**(e + 1)):
        e += 1
    while bool(x < arb(10)**e):
        e -= 1
    y = x / arb(10)**(e - 2)
    n = int((lo(y).floor() if down else hi(y).ceil()).unique_fmpz())
    # Move the point with integer arithmetic. The same rule handles a carry to 1000.
    if abs(e) > 3:
        return '%d.%02de%d' % (n // 100, n % 100, e)
    if e >= 2:
        return str(n * 10**(e - 2))
    t = str(n).rjust(3 - e, '0')
    return t[:e-2] + '.' + t[e-2:]


def biggest(values):
    m = arb(0)
    for v in values:
        m = m.max(up(v))
    return hi(m)


class PW:
    """Function equal to f[i](z), z = (x-c[i])/r[i] in [-1,1], on [P[i],P[i+1]), including the last endpoint. Zero elsewhere."""

    def __init__(self, P, f):
        self.P, self.f = list(P), list(f)
        self.c = [(u + v) / 2 for u, v in zip(P[:-1], P[1:])]
        self.r = [(v - u) / 2 for u, v in zip(P[:-1], P[1:])]
        self.float_breaks = [float(arb(q)) for q in P]

    def piece(self, q):
        """index of the piece containing the exact rational q (the right one at a break)"""
        return min(max(bisect.bisect_right(self.P, q) - 1, 0), len(self.f) - 1)

    def __call__(self, x):
        """value at a ball x (first and last piece are used at the ends); the ball must lie in one piece"""
        i = min(max(bisect.bisect_right(self.float_breaks, float(x)) - 1, 0), len(self.f) - 1)
        for k in (i, i - 1, i + 1):
            if 0 <= k < len(self.f) and bool(x >= arb(self.P[k])) and (
                    bool(x < arb(self.P[k + 1])) or (k + 1 == len(self.f) and bool(x <= arb(self.P[k + 1])))):
                return self.f[k]((x - arb(self.c[k])) / arb(self.r[k]))
        raise Refused('evaluation point not separated from a break')

    def map(self, g):
        return PW(self.P, [g(q) for q in self.f])

    def derivative(self):
        return PW(self.P, [q.derivative() * arb(1 / r) for q, r in zip(self.f, self.r)])

    def integral(self):
        total = arb(0)
        for q, r in zip(self.f, self.r):
            Q = q.integral()
            total += arb(r) * (Q(arb(1)) - Q(arb(-1)))
        return total

    def restrict(self, P):
        """the same function on another partition P (cells inside one piece, or outside the support)"""
        out = []
        for u, v in zip(P[:-1], P[1:]):
            c, r = (u + v) / 2, (v - u) / 2
            if c < self.P[0] or c > self.P[-1]:
                out.append(arb_poly([0]))
                continue
            i = self.piece(c)
            need(self.P[i] <= u and v <= self.P[i + 1], 'restriction to a partition that is not finer')
            out.append(self.f[i](arb_poly([arb((c - self.c[i]) / self.r[i]), arb(r / self.r[i])])))
        return PW(P, out)

    def jumps(self):
        """sum of the absolute jumps at the interior breaks"""
        return hi(sum((up(v(arb(-1)) - u(arb(1))) for u, v in zip(self.f[:-1], self.f[1:])), arb(0)))


def cut(points, a, b):
    """sorted partition of [a,b] by the given points"""
    return sorted({a, b} | {q for q in points if a < q < b})


def combine(f, g, op, a, b):
    """op(f,g) on [a,b], op acting on polynomials"""
    P = cut(f.P + g.P, a, b)
    return PW(P, [op(u, v) for u, v in zip(f.restrict(P).f, g.restrict(P).f)])


def inner(f, g):
    return combine(f, g, lambda u, v: u * v, max(f.P[0], g.P[0]), min(f.P[-1], g.P[-1])).integral()


def even(f):
    """even extension of a function given on [b,1]"""
    mirror = [arb_poly([-x if k % 2 else x for k, x in enumerate(q.coeffs())]) for q in f.f[::-1]]
    return PW([-q for q in f.P[::-1]] + f.P, mirror + [arb_poly([0])] + f.f)


def corr(f, g, a, b):
    """t -> int f(x) g(x+t) dx on [a,b], again a piecewise polynomial, computed without discretisation error.

    On a cell of the partition of [a,b] by the differences (break of g) - (break of f) the active limits A < x < B are
    `constant` or `constant - t`.  Repeated integration by parts gives, with G_k the (k+1)-fold primitive of g,
        int_A^B f(x) g(x+t) dx = [ sum_k (-1)^k f^(k)(x) G_k(x+t) ]_A^B ,
    a polynomial in t.  The bracket at `x = end of a piece of f` is stored as a polynomial in the local variable of g,
    the bracket at `x+t = end of a piece of g` as a polynomial in the local variable of f."""
    ders = []
    for q in f.f:
        L = [q]
        while L[-1].degree() >= 1:
            L.append(L[-1].derivative())
        ders.append(L)
    prims = []
    for q in g.f:
        L = [q.integral()]
        for _ in range(max(map(len, ders)) - 1):
            L.append(L[-1].integral())
        prims.append(L)
    ends = (arb(-1), arb(1))
    ders_at = [[[d(e) for d in L] for e in ends] for L in ders]
    prims_at = [[[d(e) for d in L] for e in ends] for L in prims]
    memo = {}

    def bracket(i, j, e, at_f):
        key = (i, j, e, at_f)
        if key not in memo:
            ratio, weight, T = arb(g.r[j] / f.r[i]), arb(g.r[j]), arb_poly([0])
            for k in range(len(ders[i])):
                T += prims[j][k] * (ders_at[i][e][k] * weight) if at_f else ders[i][k] * (prims_at[j][e][k] * weight)
                weight = -weight * ratio
            memo[key] = T
        return memo[key]

    P, out = cut([q - p for p in f.P for q in g.P], a, b), []
    for u, v in zip(P[:-1], P[1:]):
        t0, half, T = (u + v) / 2, (v - u) / 2, arb_poly([0])
        for i in range(len(f.f)):
            for j in range(len(g.f)):
                A = (f.P[i], g.P[j] - t0)               # lower limit: the larger of the two, at the centre of the cell
                B = (f.P[i + 1], g.P[j + 1] - t0)       # upper limit: the smaller of the two
                if min(B) <= max(A):
                    continue
                for (x1, x2), e, sign in ((B, 1, 1), (A, 0, -1)):
                    if (x1 < x2) == (e == 1):
                        local = arb_poly([arb((x1 + t0 - g.c[j]) / g.r[j]), arb(half / g.r[j])])
                        T += bracket(i, j, e, True)(local) * sign
                    else:
                        local = arb_poly([arb((x2 - f.c[i]) / f.r[i]), arb(-half / f.r[i])])
                        T += bracket(i, j, e, False)(local) * sign
        out.append(T)
    return PW(P, out)


def sup(F):
    """upper bound of sup|F|: on each piece the sum of the absolute Chebyshev coefficients"""
    best = arb(0)
    for q in F.f:
        T = [arb(0)]                                    # Horner's rule in the Chebyshev basis: z T_k = (T_{k+1}+T_{k-1})/2
        for x in q.coeffs()[::-1]:
            N = [arb(0)] * (len(T) + 1)
            N[1] += T[0]
            for k in range(1, len(T)):
                N[k + 1] += T[k] / 2
                N[k - 1] += T[k] / 2
            N[0] += x
            T = N
        best = best.max(hi(sum((up(x) for x in T), arb(0))))
    return hi(best)


def bounds(F, a=None, b=None, tol=1e-9):
    """(lower, upper) bounds of F on [a,b] (default: the support).  Bisection: a cell on which F' has one sign is decided
    by its end points; a cell on which the enclosure of F has width < tol is accepted as it is."""
    a, b = F.P[0] if a is None else a, F.P[-1] if b is None else b
    low, high = None, None

    def include(y):
        nonlocal low, high
        low, high = (lo(y), hi(y)) if low is None else (lo(low.min(lo(y))), hi(high.max(hi(y))))

    def enclose(q, u, v):
        s = q(arb_poly([(u + v) / 2, (v - u) / 2])).coeffs()
        return (s[0] if s else arb(0)) + arb(0, 1) * hi(sum((up(x) for x in s[1:]), arb(0)))
    for i, q in enumerate(F.f):
        u, v = max(F.P[i], a), min(F.P[i + 1], b)
        if u >= v:
            continue
        cells, dq = [(arb((u - F.c[i]) / F.r[i]), arb((v - F.c[i]) / F.r[i]))], q.derivative()
        while cells:
            u, v = cells.pop()
            include(q(u))
            include(q(v))
            slope = enclose(dq, u, v)
            if bool(slope >= 0) or bool(slope <= 0):
                continue
            y = enclose(q, u, v)
            if float(hi(y) - lo(y)) < tol:
                include(y)
                continue
            mid = ((u + v) / 2).mid()
            need(u < mid and mid < v, 'bounds: precision exhausted in subdivision')
            cells += [(u, mid), (mid, v)]
    return low, high


# =====================================================================================================================
# Part 2.  The solver.  HEURISTIC: floating point, no error control.  Nothing in Part 3 relies on how the candidate arose.
# =====================================================================================================================
def singular_points(order):
    """All m + k b in (b,1) at which h or w has a jump in a derivative of order <= `order`, as pairs (m,k).
    h starts with a jump of h' at b (order 1) and of h at 1 (order 0), w with jumps of w at b and 1.  If f has order p
    at x and g has order q at y, then f*g has order p+q+1 at y-x; the equations (E1), (E2) propagate the list."""
    def inside(z):
        return 0.1602 + 1e-9 < z[0] + 0.1602 * z[1] < 1 - 1e-9
    h, w = {(0, 1): 1, (1, 0): 0}, {(0, 1): 0, (1, 0): 0}
    changed = True
    while changed:
        changed = False
        for (x, p) in list(h.items()):
            new = [(h, (y[0] - x[0], y[1] - x[1]), p + q + 1) for y, q in h.items()]
            new += [(w, (x[0] - y[0], x[1] - y[1]), p + q + 1) for y, q in w.items()]
            new += [(w, (x[0] + y[0], x[1] + y[1]), p + q + 1) for y, q in w.items()]
            for table, z, s in new:
                if s <= order and inside(z) and s < table.get(z, 10**9):
                    table[z] = s
                    changed = True
    return sorted((set(h) | set(w)) - {(0, 1), (1, 0)})


class Mesh:
    """[b,1] cut at the singular points; polynomials of degree < n on each piece, given by values at Gauss nodes"""

    def __init__(self, b, n, points):
        self.b, self.n = b, n
        self.P = cut([m + k * b for m, k in points], b, fmpq(1))
        self.N = n * (len(self.P) - 1)
        self.c = [(u + v) / 2 for u, v in zip(self.P[:-1], self.P[1:])]
        self.r = [(v - u) / 2 for u, v in zip(self.P[:-1], self.P[1:])]
        self.Pf, self.cf, self.rf = (np.array([float(arb(q)) for q in L]) for L in (self.P, self.c, self.r))
        self.zf = legendre.leggauss(n)[0]
        self.T = (self.cf[:, None] + self.rf[:, None] * self.zf).ravel()
        self.to_legendre = np.linalg.inv(legendre.legvander(self.zf, n - 1))
        self.weights = (self.rf[:, None] * legendre.leggauss(n)[1]).ravel()

    # --- double precision ---
    def rows(self, x):
        """interpolation matrix from the nodes to the points x, all of them in one piece"""
        i = min(max(int(np.searchsorted(self.Pf, x.mean())) - 1, 0), len(self.r) - 1)
        block = legendre.legvander((x - self.cf[i]) / self.rf[i], self.n - 1) @ self.to_legendre
        return slice(i * self.n, (i + 1) * self.n), block

    def values(self, u, x):
        return np.array([(R @ u[s])[0] for s, R in (self.rows(np.array([y])) for y in x)])

    def operators(self, h, wrong_kernel=False):
        """matrices of S d = h*d + d*h and of its transpose, S'w(x) = int w(t)[h(x-t)+h(x+t)]dt"""
        S, St, b, P = np.zeros((self.N, self.N)), np.zeros((self.N, self.N)), self.Pf[0], self.Pf
        gz, gw = legendre.leggauss(self.n + 1)

        def segments(u, v, moving):
            q = np.concatenate([[u, v], P[(P > u) & (P < v)], moving[(moving > u) & (moving < v)]])
            q = np.unique(q)
            return [((s + t) / 2 + (t - s) / 2 * gz, gw * (t - s) / 2) for s, t in zip(q[:-1], q[1:]) if t - s > 1e-13]
        for k, t in enumerate(self.T):
            for x, g in segments(b, 1 - t, P - t) if 1 - t > b else ():
                (i, A), (j, B) = self.rows(x), self.rows(x + t)
                first, second = (g * (A @ h[i])) @ B, (g * (B @ h[j])) @ A
                S[k, j] += first
                S[k, i] += second
                St[k, i] += second
                if wrong_kernel:                        # negative control: h(|x-t|) in place of h(x-t)
                    St[k, j] += first
            for x, g in segments(b, t - b, t - P) if t - b > b else ():
                (i, A), (j, B) = self.rows(x), self.rows(t - x)
                St[k, i] += (g * (B @ h[j])) @ A
        return S, St

    # --- multiple precision ---
    def prepare(self):
        self.z = [arb.legendre_p_root(self.n, k).mid() for k in range(self.n)][::-1]
        self.vandermonde_inverse = arb_mat(self.n, self.n, [x**j for x in self.z for j in range(self.n)]).inv()

    def move(self, b, points):
        other = Mesh(b, self.n, points)
        other.z, other.vandermonde_inverse = self.z, self.vandermonde_inverse
        return other

    def polynomials(self, U):
        """the piecewise polynomial with the nodal values U; coefficients rounded to exact numbers"""
        n = self.n
        out = [self.vandermonde_inverse * arb_mat(n, 1, U[i:i + n]) for i in range(0, self.N, n)]
        return PW(self.P, [arb_poly([c[k, 0].mid() for k in range(n)]) for c in out])

    def sample(self, F):
        """values of F at the nodes"""
        out = []
        for c, r in zip(self.c, self.r):
            for z in self.z:
                x = arb(c) + arb(r) * z
                k = min(max(bisect.bisect_right(F.float_breaks, float(x)) - 1, 0), len(F.f) - 1)
                out.append(F.f[k]((x - arb(F.c[k])) / arb(F.r[k])))
        return out


def newton_double(mesh, a, h):
    """solve (E1) for (a,h) at fixed b in double precision, then (E2) and the equation of p = dh/da"""
    N, at_b = mesh.N, np.zeros(mesh.N)
    at_b[:mesh.n] = (legendre.legvander(np.array([-1.0]), mesh.n - 1) @ mesh.to_legendre)[0]
    for _ in range(12):
        S, St = mesh.operators(h)
        J = np.block([[a * np.eye(N) + S, h[:, None]], [at_b[None, :], np.zeros((1, 1))]])
        step = np.linalg.solve(J, -np.append(a * h + S @ h / 2 - 1, at_b @ h))      # h*h = S h / 2
        h, a = h + step[:N], a + step[N]
        if abs(step).max() < 1e-11:
            break
    w = np.linalg.solve(a * np.eye(N) + St, np.ones(N))
    return a, h, w, np.linalg.solve(a * np.eye(N) + S, -h), (J, St), mesh.weights @ (w * h) - 1


def decimal_fraction(x, d):
    """rational with d decimals next to the midpoint of x"""
    return fmpq(int((x.mid() * arb(10)**d + arb(0.5)).mid().floor().unique_fmpz()), 10**d)


def solve(digits, degree, order, wrong_kernel=False, log=lambda *x: None):
    """candidate (a~, b~, h~, w~, p~).  Because the certified error of m_* is quadratic in the residuals, residuals of size
    10^-(digits/2+2) are enough."""
    goal, places = 10.0**(-(digits / 2 + 2)), int(digits / 2) + 8
    # Double precision, coarse mesh: Newton for (a,h) from a straight line, secant method for b.
    points, G, start = singular_points(8), {}, (0.63, None)
    b0, b1 = 0.1600, 0.1604
    slope = None
    for _ in range(6):
        for b in (b0, b1):
            if b not in G:
                mesh = Mesh(fmpq(round(b * 10**16), 10**16), 12, points)
                h = np.clip(2.5 * (mesh.T - b), 0, 1.6) if start[1] is None else start[1]
                a, h, w, p, _, G[b] = newton_double(mesh, start[0], h)
                start = (a, h)
        # Keep the last well-separated secant when the abscissae are close.
        if abs(b1 - b0) > 1e-5:
            slope = (G[b1] - G[b0]) / (b1 - b0)
        need(slope is not None and np.isfinite(slope) and slope != 0, 'search: unusable initial secant')
        if abs(G[b1]) < 1e-13:
            break
        b0, b1 = b1, b1 - G[b1] / slope
    # Double precision, final mesh: approximate inverses for the iteration below.
    b, points, coarse = fmpq(round(b1 * 10**16), 10**16), singular_points(order), mesh
    mesh = Mesh(b, degree + 1, points)
    a, h, w, p, (J, St), _ = newton_double(mesh, start[0], coarse.values(start[1], mesh.T))
    N, wrong = mesh.N, None
    if wrong_kernel:
        wrong = np.linalg.solve(a * np.eye(N) + mesh.operators(h, True)[1], np.ones(N))
    J, Jt = np.linalg.inv(J), np.linalg.inv(a * np.eye(N) + St)
    # Iterative refinement: residual midpoints, approximate inverses, a chord step in b.
    mesh.prepare()
    lift = lambda u: [arb(float(x)) for x in u]
    A, H, W, one = arb(float(a)), lift(h), lift(w), fmpq(1)

    def correct(inverse, residual):
        size = max(abs(float(x)) for x in residual) or 1e-300
        return size, [arb(float(x)) * arb(size) for x in inverse @ np.array([float(x / arb(size)) for x in residual])]
    for step in range(100):
        hp = mesh.polynomials(H)
        residual = [(A * x + y - 1).mid() for x, y in zip(H, mesh.sample(corr(hp, hp, b, one)))]
        e1, d = correct(J, residual + [hp.f[0](arb(-1)).mid()])
        H, A = [(x - y).mid() for x, y in zip(H, d)], (A - d[N]).mid()
        hp, wp = mesh.polynomials(H), mesh.polynomials(W)
        e2, d = correct(Jt, [(A * x + y - 1).mid() for x, y in zip(W, mesh.sample(corr(even(wp), hp, b, one)))])
        W = [(x - y).mid() for x, y in zip(W, d)]
        wp = mesh.polynomials(W)
        gap = (inner(wp, hp) - 1).mid()
        log('   step %d: residual (E1) %.1e, (E2) %.1e, (E3) %.1e' % (step, e1, e2, abs(float(gap))))
        if abs(float(gap)) < goal and max(e1, e2) * 1e-9 < goal:
            break
        if step == 0:
            first = (b, gap, [A] + H + W)
        if step == 1:                                   # d/db of (E3) and of all unknowns, accurate to about 1e-12
            db = arb(b - first[0])
            need(db.is_finite() and not db.contains(0), 'search: coincident chord abscissae')
            slope, rate = (gap - first[1]) / db, [((x - y) / db).mid() for x, y in zip([A] + H + W, first[2])]
            need(slope.is_finite() and not slope.contains(0), 'search: unusable refined secant')
        old, b = b, decimal_fraction(arb(b) - gap / slope, places)
        mesh = mesh.move(b, points)
        if step >= 1:
            A, *rest = [(x + arb(b - old) * y).mid() for x, y in zip([A] + H + W, rate)]
            H, W = rest[:N], rest[N:]
    else:
        raise Refused('search: refinement did not converge in 100 iterations')
    if wrong is not None:
        wp = mesh.polynomials(lift(wrong))
    return A, b, hp, wp, mesh.polynomials(lift(p))


# =====================================================================================================================
# Part 3.  The proof.  Input: ANY exact a~, b~ and piecewise polynomials h~, w~, p~ with exact coefficients, all on the
# same partition of [b~,1].  All bounds are balls or outward-rounded; a failed inequality raises Refused.
# =====================================================================================================================
def inverse_norms(a, b, h, L, J, top, cells=400):
    """Uniform bounds K, K' of the L^infinity norms of (a'+S_f)^{-1} and (a'+S_f^T)^{-1} on [b',1], for all
    |b'-b| <= D0, |a'-a| <= RHO and all bounded f with sup_R|f-h| <= RHO.    Here
        S_f d(t) = int [f(y-t)+f(y+t)] d(y) dy,      S_f^T w(x) = int [f(x-t)+f(x+t)] w(t) dt.
    Lemma.  Cut [b,1] into n cells of length eta with centres t_i and replace the kernel by its value s_ij at the
    centres.  If M = eta (s_ij), then a + (step operator) is inverted by g -> (g - M(a+M)^{-1} P g)/a, P = cell means, so
    its inverse has norm <= k := (1 + |M(a+M)^{-1}|_row)/a.  Map [b',1] affinely to [b,1]; points move by <= D0.  The two
    kernels differ, integrated over y, by at most tau:
      - |f-h| <= RHO in each of the two terms:                                                    2 RHO (1-b+D0)
      - the argument y-t or y+t is off by |y-t_j|+|t-t_i|+2 D0, mean over y <= 3 eta/4 + 2 D0, and h has Lipschitz
        constant L on (-inf,1] up to jumps of total size J:            (1-b+D0) (1.5 L eta + 4 L D0 + 2 J)
      - h jumps at 1; y+t and t_j+t_i are on different sides of 1 only for y in a set of length <= eta + 4 D0:
                                                                                           (top+RHO) (eta + 4 D0)
      - the factor (1-b')/(1-b) in dy:                                                              2 top D0.
    Neumann series: the exact inverse has norm <= k/(1 - k (tau + RHO)), provided k (tau + RHO) < 1."""
    n, old = cells, ctx.prec
    ctx.prec = 128
    try:
        beta, d0, rho = arb(b), arb(D0), arb(RHO)
        eta = (1 - beta) / n
        tau = (1 - beta + d0) * (2 * rho + L * (arb('1.5') * eta + 4 * d0) + 2 * J)
        tau += (top + rho) * (eta + 4 * d0) + 2 * top * d0
        # differences t_j - t_i = eta k and sums t_i + t_j = 2 b + eta (k+1), k = i+j; h = 0 off [b,1]
        diff = [value_or_zero(h, eta * k, beta) for k in range(n)]
        summ = [value_or_zero(h, 2 * beta + eta * (k + 1), beta) for k in range(2 * n - 1)]
        out = []
        for sign in (1, -1):
            M = arb_mat(n, n, [eta * ((diff[sign * (j - i)] if sign * (j - i) > 0 else 0) + summ[i + j])
                               for i in range(n) for j in range(n)])
            shifted = arb_mat(n, n, [M[i, j] + (a if i == j else 0) for i in range(n) for j in range(n)])
            Y = M * shifted.inv()                       # rigorous ball inverse; raises if it cannot be verified
            k = (1 + biggest(sum((up(Y[i, j]) for j in range(n)), arb(0)) for i in range(n))) / a
            need(k * (tau + rho) < 1, 'operator norm: Neumann series')
            out.append(hi(k / (1 - k * (tau + rho))))
        return out
    finally:
        ctx.prec = old


def value_or_zero(h, x, beta):
    """h(x) with h = 0 off [beta,1]; Refused if the ball x meets an end point"""
    if bool(x < beta) or bool(x > 1):
        return arb(0)
    return h(x)


def newton_ball(K, res, end, p0, P, length):
    """Smallest radii (ra, rh) found for the contraction of step 2, with both conditions verified:
    self-map (end + K(res+Q))/p0 <= ra, K(res+Q) + P ra <= rh and contraction 2KQ/p0 < ra, 2KQ(1+P/p0) < rh,
    where Q = ra rh + length rh^2."""
    need(p0 > 0 and length > 0, 'step 2: nonpositive lower bound or range')
    ra = rh = arb(0)
    for _ in range(100):
        Q = ra * rh + length * rh * rh
        ra1 = hi((end + K * (res + Q)) / p0)
        rh1 = hi(K * (res + Q) + P * ra1)
        if bool(ra1 <= ra) and bool(rh1 <= rh):
            break
        ra, rh = hi(ra1 * arb('1.0001')), hi(rh1 * arb('1.0001'))
    else:
        raise Refused('step 2: no ball is mapped into itself (residual too large)')
    need(2 * K * Q / p0 < ra and 2 * K * Q * (1 + P / p0) < rh, 'step 2: contraction')
    return ra, rh


def certify(a, b, h, w, p, log=lambda *x: None):
    """Prove the theorem of the header from the candidate (a~,b~,h~,w~,p~), written a,b,h,w,p here.  Returns enclosures.

    Notation.  All functions vanish off their interval [b~,1] (or [b',1]); |.| is the sup norm, |.|_1 the L1 norm,
    TV the total variation on R; S_f d = f*d + d*f, S_f^T its transpose.  For b' with |b'-b~| <= D0, (a',h') denotes the
    solution of (E1) at b' found in step 2, w' the solution of (E2) for it, U'(x) = int w'(t) h'(x+t) dt for 0 <= x < b',
    m' = a' + int h'.  Always |f*g| <= |f| |g|_1, and |(f*g)(t)| <= (1-2b')|f||g| for t >= b' if f = g = 0 off [b',1].

    In the paper this is the a posteriori criterion of Appendix A: `inverse_norms` checks its condition (C1), steps 2 to 6
    check (C2) to (C6) with d = D0 and rho = RHO, and step 7 is the lemma of Section 11.  The proofs are given there in
    full; the comments below state, for each inequality, which statement needs it."""
    zero, one, beta, d0 = arb(0), fmpq(1), arb(b), arb(D0)

    # ---- 0. The candidate consists of exact numbers, and the b' to be treated cover the window of the theorem. --------
    for F in (h, w, p):
        need(len(F.P) == len(F.f) + 1 and len(F.f) >= 1 and F.P == h.P and F.P[0] == b and F.P[-1] == 1
             and all(isinstance(t, fmpq) for t in F.P) and all(t < u for t, u in zip(F.P, F.P[1:])),
             'step 0: partition')
        need(F.c == [(t+u)/2 for t,u in zip(F.P, F.P[1:])] and F.r == [(u-t)/2 for t,u in zip(F.P, F.P[1:])],
             'step 0: inconsistent coordinates')
        need(all(x.is_exact() and x.is_finite() for q in F.f for x in q.coeffs()), 'step 0: coefficients are not exact')
    need(a.is_finite() and a > arb(RHO) and 4*D0 < b and 2*(b + D0) < 1, 'step 0: inadmissible window')
    need(a.is_exact() and b - D0 <= B_MIN and B_MAX <= b + D0, 'step 0: b~ is too far from the window')
    need(h.P[1] > b + 2 * D0, 'step 0: a second break too close to b~')

    # ---- 1. Residuals of the candidate (piecewise polynomials again; sup norms by Chebyshev coefficients). -------------
    hh = corr(h, h, fmpq(0), one)                                               # h~*h~ on [0,1]
    r1 = combine(h, hh, lambda x, y: a * x + y - 1, b, one)                     # (E1)
    r2 = combine(w, corr(even(w), h, b, one), lambda x, y: a * x + y - 1, b, one)      # (E2)
    Sp = combine(corr(h, p, b, one), corr(p, h, b, one), lambda x, y: x + y, b, one)
    rp = combine(combine(p, h, lambda x, y: a * x + y, b, one), Sp, lambda x, y: x + y, b, one)     # a~p~+S p~ = -h~
    e1, e1d, eb, e2, ep = sup(r1), sup(r1.derivative()), up(h.f[0](arb(-1))), sup(r2), sup(rp)
    e3 = up(inner(w, h) - 1)
    log(' 1. residuals: (E1) %s, h~(b~) %s, (E2) %s, (E3) %s; equation of p~ = dh/da: %s'
        % tuple(above(x) for x in (e1, eb, e2, e3, ep)))
    need(e1 < arb('0.1') and e2 < arb('0.1'), 'step 1: the candidate does not solve the equations')     # early message only

    # ---- Norms of the candidate. --------------------------------------------------------------------------------------
    dh, J = h.derivative(), h.jumps()
    h_min, h_max = bounds(h)
    dh_min, dh_max = bounds(dh)
    below, fall = up(h_min.min(zero)), up(dh_min.min(zero))                     # sup of the negative parts of h~, h~'
    Hm, L = hi(h_max.max(below)), hi(dh_max.max(fall))                          # |h~|, |h~'|
    H1, TVh = hi(h.integral() + 2 * below), hi(2 * (Hm + fall + J + eb))        # |h~|_1, TV(h~)
    w_min, Wm = bounds(w)
    need(w_min > 0, 'w~ is not positive')
    W1 = hi(w.integral())
    Pm, Lp = biggest(bounds(p)), biggest(bounds(p.derivative(), b, b + D0))
    P1 = hi((inner(p, p) * (1 - beta)).sqrt())                                  # |p~|_1, by Cauchy-Schwarz
    c_low, c_end = bounds(dh, b, b + D0)                                        # h~' just to the right of b~
    need(c_low >= 0, 'step 1: h~ is not increasing at b~')
    slope_max, slope_min = (-x for x in bounds(hh.derivative(), b - D0, b + 2 * D0))    # -(h~*h~)' near b~
    K, Kt = inverse_norms(a, b, h, L, J + eb, Hm)
    log('    inverse of the linearised operator: |A^-1| <= %s, transposed <= %s, for every b\' in the window'
        % (above(K), above(Kt)))

    # ---- 2. Existence and uniqueness at fixed b' (Newton-Kantorovich with a free boundary). ----------------------------
    # Fix b' and let g = h~ on [b',1], r = a~ g + g*g - 1 there, A = a~ + S_g, P' = -A^{-1} g.  Then (a~+s, g+d) solves
    # (E1) iff      d = s P' - A^{-1}(r + s d + d*d)    and    s P'(b') = -g(b') + A^{-1}(r + s d + d*d)(b').
    # On |s| <= ra, |d| <= rh:  |s d + d*d| <= Q = ra rh + (1-2b') rh^2, and its variation is <= 2 Q kappa if (s,d)
    # varies by kappa in the norm max(|s|/ra, |d|/rh).  This gives the conditions checked in `newton_ball`.
    # At b' = b~: |r| <= e1, |g(b')| = eb, and p~ - P' = A^{-1}(a~p~ + S p~ + h~) is at most K ep.
    length = hi(1 - 2 * beta + 2 * d0)
    ra0, rh0 = newton_ball(K, e1, eb, lo(p.f[0](arb(-1)) - K * ep), hi(Pm + K * ep), length)
    # For the other b' (h~ = 0 and p~ = p~(b~) to the left of b~).  If b' > b~, cutting h~ changes h~*h~ by at most
    # |h~| int_{b~}^{b'} h~;  if b' < b~, then on [b',b~] g = 0 and h~*h~ - 1 varies by at most D0 |(h~*h~)'|.
    res = hi(e1 + (1 + a) * eb + hi(Hm * (c_end * d0 * d0 / 2 + eb * d0)).max(hi(d0 * biggest((slope_min, slope_max)))))
    end = hi(eb + c_end * d0)
    # Residual of p~ in A P = -g on [b',1]: moving the end of the integral costs D0 |p~||h~|, translations of h~ by D0
    # cost 2 D0 |p~| TV(h~), the removed piece of h~ costs D0 |p~|(c_end D0 + eb).
    epw = hi(ep + eb + d0 * Pm * (Hm + 2 * TVh + c_end * d0 + eb))
    p0, P = lo(p.f[0](arb(-1)) - d0 * Lp - K * epw), hi(Pm + K * epw)
    need(p0 > 0, 'step 2: P\'(b\') is not bounded away from 0')
    ra, rh = newton_ball(K, res, end, p0, P, length)
    need(ra0 <= ra and rh0 <= rh, 'step 2: Newton rectangles are not nested')
    rH = hi(rh + end)                                                           # sup_R |h'-h~|
    need(rH <= arb(RHO) and ra <= arb(RHO), 'step 2: solution outside the range of the operator bounds')
    # Uniqueness needs only the contraction, hence holds in the larger ball |a'-a~| <= BALL_A, |h'-g| <= BALL_H.
    BA, BH = arb(BALL_A), arb(BALL_H)
    need(ra <= BA and rH <= BH, 'step 2: solution not covered by uniqueness rectangle')
    Q = BA * BH + length * BH * BH
    need(2 * K * Q / p0 < BA and 2 * K * Q * (1 + P / p0) < BH, 'step 2: uniqueness ball')
    # For every b' in [B_MIN,B_MAX] the window of the theorem is contained in that ball:
    f0 = PW([b - D0, F0_LEFT, F0_RIGHT, one], [arb_poly([0]), comparison_polynomial(), arb_poly([arb(F0_TOP)])])
    distance = biggest(bounds(combine(h, f0, lambda x, y: x - y, b - D0, one)))
    # The right endpoint of the comparison polynomial belongs to that polynomial.
    # Include the actual pair of node values even if h has a jump at the very same node.
    i = h.piece(F0_RIGHT)
    at_right = h.f[i](arb((F0_RIGHT - h.c[i]) / h.r[i])) - comparison_polynomial()(arb(1))
    distance = biggest((distance, at_right))
    need(up(a - arb(A_MID)) + arb(A_RAD) <= BA and distance + arb(H_RAD) <= BH, 'step 2: window not in the uniqueness ball')
    log(' 2. at b~: exactly one solution (a,h) with |a-a~| <= %s, |h-h~| <= %s' % (above(ra0), above(rh0)))
    log('    for every b\' with |b\'-b~| <= %s: exactly one with |a-a~| <= %s, |h-h~| <= %s, no other in the window'
        % (float(d0), above(ra), above(rH)))

    # ---- 3. The free boundary moves regularly:  c1 <= (h')' <= c2 on [b', b~+2 D0]. -----------------------------------
    # E = h'-h~ satisfies a'E' = -(a'-a~)h~' - (E*h~+h~*E+E*E)' - r1' beyond the gap between b' and b~, and
    # |(f*g)'| <= min(|f| TV(g), TV(f)|g|).  In the gap |E'| <= L or |(h')'| <= (Hm+rH)(TVh+TV(E))/a'.  Adding the jumps
    # of E (<= rH at 1, eb at b~, J inside) gives a linear inequality for TV(E), solved here.
    a_low = a - ra
    shrink = 1 - rH / a_low - d0 * (Hm + rH) / a_low
    need(shrink > 0, 'step 3: total variation')
    TE = hi((rH + eb + J + (2 * rH * TVh + ra * L + e1d) / a_low + d0 * (L + (Hm + rH) * TVh / a_low)) / shrink)
    dhh = hi(rH * (2 * TVh + TE))                                               # sup |(h'*h')' - (h~*h~)'|
    c1, c2 = lo((slope_min - dhh) / (a + ra)), hi((slope_max + dhh) / a_low)    # from a'(h')' = -(h'*h')'
    need(c1 > 0, 'step 3: h\' is not increasing at b\'')
    log(' 3. slope at the free boundary between %s and %s' % (above(c1, down=True), above(c2)))

    # ---- 4. The multipliers w' and the function U'. --------------------------------------------------------------------
    # Insert w~ (constant to the left of b~) in (E2) for (a',b',h'): the residual is at most the bracket below.
    def w_error(da, dh_, db):
        return hi(Kt * (e2 + da * Wm + 2 * dh_ * (W1 + db * Wm) + db * Wm * (2 * Hm + TVh)))
    rW = w_error(ra, rH, d0)
    rU = hi(rW * (H1 + rH) + (W1 + d0 * Wm) * rH + d0 * Wm * Hm)
    U = corr(w, h, fmpq(0), b + D0)
    need(w_min - rW > 0, 'step 4: w\' is not positive')
    margin = lo(1 - bounds(U, b - D0, b + D0)[1] - rU)
    need(margin > 0, 'step 4: U\' < 1 fails near b\'')
    log(' 4. w >= %s and 1-U >= %s near b on the gap side' % (above(w_min - rW, down=True), above(margin, down=True)))

    # ---- 5. Strict convexity.  Let (a_i,b_i,h_i) be two of the solutions, s = a_2-a_1, d = h_2-h_1.  Exactly
    #     m_2-m_1 = (1-U_1(0)) s + int_0^{b_1} (1-U_1) h_2 + <w_1, a_2 h_2+h_2*h_2-1>  - s<w_1,d> - <w_1,d*d>,
    #  with <,> on [b_1,1] (pair the difference of the two equations with w_1).  The second and third terms are >= 0 by
    #  step 4 and because (h_2*h_2)' < 0 near b_2.  On [max b_i,1] the averages solve (a+S_h)d = -s h, so d = s p~ + Z;
    #  |b_1-b_2| <= Gam |s| since |d(max b_i)| >= c1 |b_1-b_2|; and int|Z| <= zeta |s|.  Hence
    #     m_2 >= m_1 + (1-U_1(0)) s + c s^2,      c = -<w~, p~+p~*p~> - (the error terms below).
    P1w = hi(P1 + d0 * Pm)
    slip = hi(K * (epw + rH * (1 + 2 * P1w) + ra * Pm))                          # |dh/da - p~| for the averaged operator
    Cg = hi(c2 * (Hm + 2 * rH))
    steep = c1 - 2 * K * Cg * d0
    need(steep > 0 and p.f[0](arb(-1)) - d0 * Lp - slip > 0, 'step 5: free boundary')    # b' -> a' is monotone, Lipschitz
    Gam = hi((Pm + slip) / steep)
    z = hi(slip + 2 * K * Cg * Gam * d0)
    zeta = hi(z * (1 - beta + d0) + 2 * d0 * (c2 * Gam + Pm))
    W = hi(Wm + rW)
    curvature = inner(w, p) + inner(w, corr(p, p, b, one))
    c = lo(-curvature - rW * (P1w + P1w**2 / 2) - 4 * d0 * W * Pm * (1 + P1w) - W * (zeta * (1 + P1w) + zeta**2 / 2))
    need(c > 0, 'step 5: convexity')
    log(' 5. m(a2) >= m(a1) + G(a1)(a2-a1) + k (a2-a1)^2 on the family, k >= %s;  |b2-b1| <= %s |a2-a1|'
        % (above(c, down=True), above(Gam)))

    # ---- 6. The solution of (E3).  By step 5 applied twice, G(a) = 1-U(0) = 1 - int w'h' satisfies
    #  (G(a_2)-G(a_1))(a_2-a_1) >= 2c(a_2-a_1)^2: at most one zero a_*.  (a',h') and w' depend continuously on b' by the
    #  same estimates, hence so does G.  |G| <= g0 at b' = b~, and by step 5 b' -> a' is strictly monotone, so the a'
    #  cover an interval of radius D0/Gam around the one of b~; so a_* exists and is within g0/(2c) of it, and
    #      m(b~) - g0^2/(4c) <= m_* <= m(b~).
    rW0 = w_error(ra0, rh0, zero)
    g0 = hi(e3 + rW0 * (H1 + rh0) + W1 * rh0)
    da = hi(g0 / (2 * c))
    need(da < d0 / Gam, 'step 6: zero of G outside the window')
    db, err_a = hi(Gam * da), hi(ra0 + da)
    err_h = hi(rh0 + hi(da * (Pm + slip) + K * Cg * db * db).max(hi(c2 * db)))   # sup |h_* - h~|
    a_star, b_star = a + arb(0, 1) * err_a, beta + arb(0, 1) * db
    need(b_star >= arb(B_MIN) and b_star <= arb(B_MAX) and up(a_star - arb(A_MID)) <= arb(A_RAD)
         and distance + err_h <= arb(H_RAD), 'step 6: the solution is not in the window')
    log(' 6. |1 - int w h| <= %s at b~, hence |a_*-a~| <= %s, |b-b~| <= %s, |h_*-h~| <= %s; it lies in the window'
        % tuple(above(x) for x in (g0, err_a, db, err_h)))

    # ---- 7. The mass.  Let (a~+s, h~+d) be the solution at b~.  Pair 0 = r1 + a~d + S d + s h~ + s d + d*d with w~:
    #      m(b~) = a~ + int h~ - <w~,r1> + s(1-<w~,h~>) - <r2,d> - s<w~,d> - <w~,d*d>.
    #  The first three terms are computed; the others are products of two small factors, |d|_1 <= (1-b~) rh0.
    d1 = (1 - beta) * rh0
    second_order = hi(ra0 * e3 + e2 * d1 + ra0 * Wm * d1 + Wm * d1 * d1 / 2)
    m_b = a + h.integral() - inner(w, r1)
    m_star = lo(m_b - second_order - g0 * g0 / (4 * c)).union(hi(m_b + second_order))
    need(m_star.is_finite() and m_star > 0, 'step 7: mass not proved positive and finite')
    log(' 7. |m(b~) - (a~ + int h~ - <w~,r1>)| <= %s,  0 <= m(b~) - m_* <= %s'
        % (above(second_order), above(g0 * g0 / (4 * c))))

    # ---- 8. mu_* is feasible: h_* >= 0, and h_* * h_* >= 1 on (0,b), because it is 1 at b and decreasing on (0,b). -----
    need(bounds(hh.derivative(), fmpq(0), b + 2 * D0)[1] + dhh < 0, 'step 8: h*h is not decreasing on (0,b)')
    need(bounds(h, b + D0, one)[0] - err_h > 0, 'step 8: h_* is not positive')
    log(' 8. h_* >= 0 and a_* h_* + h_* * h_* >= 1 on (0,1]: mu_* is feasible, so c <= m_*')
    return dict(m=m_star, m2=m_star * m_star, a=a_star, b=b_star)


def comparison_polynomial():
    """f0 on [F0_LEFT,F0_RIGHT] in the local variable; u = 3t - 3/2 is 0 at the centre, since F0_LEFT + F0_RIGHT = 1"""
    out = arb_poly([0])
    for c in F0[::-1]:
        out = out * arb_poly([0, arb(3 * (F0_RIGHT - F0_LEFT) / 2)]) + arb(c)
    return out


# =====================================================================================================================
# Command line
# =====================================================================================================================
def decimals(x, d, upper=False):
    """x >= 0 rounded down (up) to d decimals; exact integer arithmetic on the exact end point"""
    need(x.is_finite() and x >= 0 and d > 0, 'printing: expected a nonnegative finite interval')
    e = (hi(x) if upper else lo(x)) * arb(10)**d
    n = (e.upper().ceil() if upper else e.lower().floor()).unique_fmpz()
    need(n is not None, 'printing: working precision too small')
    s = str(int(n)).rjust(d + 1, '0')
    return s[:-d] + '.' + s[-d:]


def parameters(digits):
    """degree, order of the singular points, bits.  These are choices, found by experiment; if they do not suffice, the
    certificate says so."""
    e = digits / 2 + 2
    degree = max(12, int(np.ceil(0.43 * e + 4.5)))
    return degree, max(9, int(np.ceil(0.45 * e + 1))), int(3.4 * digits + 4 * degree + 80)


CONTROLS = {'coefficient': 'one coefficient of h~ changed by 1e-12',
            'coarse': 'one coefficient of h~ changed by 1e-2',
            'boundary': 'b~ moved by 1e-9',
            'kernel': 'w~ solves the wrong equation, with h(|x-t|) in place of h(x-t)',
            'radius': 'claimed radius ten times smaller than the proved width',
            'centre': 'claimed value shifted by ten times the proved width'}


def correct_refusal(name, exc):
    """An unrelated exception is a failed control, even if it happens during the wrong-kernel solve."""
    if not isinstance(exc, Refused):
        return False
    if name in ('coefficient', 'boundary'):
        return str(exc).startswith('proved, but only with width ')
    if name == 'coarse':
        return str(exc) == 'step 2: no ball is mapped into itself (residual too large)'
    if name == 'kernel':
        return str(exc) == 'step 1: the candidate does not solve the equations'
    return name in ('centre', 'radius') and str(exc) == 'the claim |m_* - M| <= R is not proved'


def falsify(name, a, b, h, w, p):
    """the candidate with one deliberate error (unchanged for the controls that falsify the solver or the claim)"""
    if name in ('coefficient', 'coarse'):
        shift = arb_poly([arb(10)**(-12 if name == 'coefficient' else -2)])
        h = PW(h.P, [(q + shift if i == 3 else q) for i, q in enumerate(h.f)])
        h = h.map(lambda q: arb_poly([x.mid() for x in q.coeffs()]))
    if name == 'boundary':
        b2 = b + fmpq(1, 10**9)
        h, w, p = (PW([b2] + F.P[1:], F.f) for F in (h, w, p))
        b = b2
    return a, b, h, w, p


def attempt(control, args, solved, log):
    """solve (once), falsify if asked, certify, and check the promised width and the claims |m_* - M| <= R"""
    start, wrong = time.time(), control == 'kernel'
    if wrong not in solved:
        log(' candidate (floating point, certified in the next step):')
        solved[wrong] = solve(args.digits, args.degree, args.order, wrong, log)
        log('    candidate on %d pieces after %.1f s' % (len(solved[wrong][2].f), time.time() - start))
    R = certify(*falsify(control, *solved[wrong]), log=log)
    m, width = R['m'], hi(hi(R['m']) - lo(R['m']))
    claims = [(arb(M), arb(radius)) for M, radius in args.claim]
    claims += {'radius': [(m.mid(), width / 10)], 'centre': [(m.mid() + 10 * width, width)]}.get(control, [])
    need(width <= arb(10)**-args.digits, 'proved, but only with width %s > 1e-%d' % (above(width), args.digits))
    for M, radius in claims:
        need(M.is_finite() and radius.is_finite() and radius >= 0, 'claim needs a finite centre and nonnegative finite radius')
        need(hi(m) - M <= radius and M - lo(m) <= radius, 'the claim |m_* - M| <= R is not proved')
    log('    all inequalities proved after %.1f s' % (time.time() - start))
    return R


def main():
    ap = argparse.ArgumentParser(description='Certified computation of the sparse-ruler constant c = m_*.')
    ap.add_argument('--digits', type=int, default=40, help='prove an interval for m_* of width <= 10^-DIGITS (default 40)')
    ap.add_argument('--claim', nargs=2, metavar=('M', 'R'), action='append', default=[], help='also prove |m_* - M| <= R')
    ap.add_argument('--degree', type=int, help='degree of the piecewise polynomials')
    ap.add_argument('--order', type=int, help='singular points up to this order are nodes of the partition')
    ap.add_argument('--bits', type=int, help='working precision')
    ap.add_argument('--control', choices=sorted(CONTROLS), help='falsify the run in one way: it must end with exit code 1')
    ap.add_argument('--controls', action='store_true', help='all negative controls: exit code 0 if every one is refused')
    args = ap.parse_args()
    if not 10 <= args.digits <= 500:
        ap.error('--digits must be between 10 and 500')
    choice = parameters(args.digits)
    args.degree, args.order, args.bits = args.degree or choice[0], args.order or choice[1], args.bits or choice[2]
    ctx.prec = args.bits
    print('python-flint %s, numpy %s; degree %d, singular points up to order %d, %d bits'
          % (flint.__version__, np.__version__, args.degree, args.order, args.bits), flush=True)
    failures = (Refused, ArithmeticError, ValueError, np.linalg.LinAlgError)

    if args.controls and (args.control or args.claim):
        ap.error('--controls requires no external claim or single control')
    if args.controls:
        solved, bad = {}, 0
        attempt(None, args, solved, lambda *x: None)    # the unchanged candidate must be accepted
        print('unchanged candidate: accepted')
        for name, text in CONTROLS.items():
            try:
                attempt(name, args, solved, lambda *x: None)
                print('NOT REFUSED  %s: %s' % (name, text))
                bad += 1
            except failures as e:
                if not correct_refusal(name, e):
                    print('UNEXPECTED FAILURE %s: %s: %s' % (name, type(e).__name__, e))
                    return 1
                print('refused as required  %s: %s\n    reason: %s' % (name, text, e))
        return 1 if bad else 0

    try:
        R = attempt(args.control, args, {}, lambda text: print(text, flush=True))
    except failures as e:
        print('REFUSED: %s: %s' % (type(e).__name__, e))
        return 1
    intervals = []
    for name, key in (('m_*', 'm'), ('m_*^2', 'm2'), ('a_*', 'a'), ('b', 'b')):
        width, d = hi(hi(R[key]) - lo(R[key])), 1
        need(width.is_finite() and width > 0, 'printing: invalid width')
        while bool(width * arb(10)**(d - 7) < 1):
            d += 1
        left, right = decimals(R[key], d), decimals(R[key], d, True)
        diff = int(right.replace('.', '')) - int(left.replace('.', ''))
        displayed = fmpq(diff, 10**d)
        need(key != 'm' or displayed <= fmpq(1, 10**args.digits), 'printing: the decimal interval is too wide')
        intervals.append((name, left, name, right, above(arb(displayed))))
    print('PROVED:')
    for row in intervals:
        print(' %-5s >= %s\n %-5s <= %s   (width <= %s)' % row)
    for M, radius in args.claim:
        print(' claim |m_* - %s| <= %s: proved' % (M, radius))
    print('processor time %.1f s' % time.process_time())
    return 0


if __name__ == '__main__':
    sys.exit(main())
