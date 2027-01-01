# Erdos Problem 170, certificate package.  Piece filtA: Section 6 and Appendix E; verify.py group(s): kernels-legendre.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""filtA/leak.py -- rigorous upper bound (arb/acb ball arithmetic) of the leak functional of main-05 (F4):

   L(y) = sup_{z >= c} D(z) |M^(z + i y)|^2 ,  D(z) = cos^2(sqrt th) - cos_+^2(sqrt(th) z/c),  y = beta/2 = lambda*delta/2,
   M^(zeta) = int_{-1}^1 M(x) e^{i zeta x} dx   (x-units; |M^(z+iy)| = |M^(z-iy)| since M is even and real).

Exact closed form (M polynomial, repeated integration by parts, finite):  for f_j(x) = x^j M(x),
   M^(j)(zeta) = i^j [ e^{i zeta} A_j(w) + (-1)^j e^{-i zeta} A_j(-w) ],  w = 1/(i zeta),  A_j(w) = sum_k (-1)^k f_j^(k)(1) w^{k+1}.
Covering: the strip {z in [c, ZT], y in [y1,y2]} is covered by disks around zeta0 = z_mid + i y_mid; on a disk of radius rho
   |M^(zeta0+t)| <= sum_{j<J} |M^(j)(zeta0)| rho^j/j! + e^{y_mid} |M|_1 rho^J e^rho / J!,   |M|_1 <= sqrt(2 int M^2),
and D <= D(right end of the cell).  Tail z >= ZT:  |M^(zeta)| <= 2 e^{y2} sum_k |M^(k)(1)| / ZT^{k+1}.
"""
import math
import numpy as np
from math import factorial
from flint import arb, acb, acb_poly, arb_poly, fmpq, fmpq_poly, ctx

class LeakCert:
    def __init__(s, M, c, theta=fmpq(95, 100), J=24, prec=256):
        s.M, s.c, s.theta, s.J = M, c, theta, J
        ctx.prec = prec; s.prec = prec
        s.d = M.degree()
        s.A = []          # A_j coefficient lists (exact fmpq), as acb_poly
        s.Aneg = []
        for j in range(J):
            f = M * fmpq_poly([0] * j + [1]); cs = []; D = f
            for k in range(f.degree() + 1):
                cs.append(D(fmpq(1)) * (-1)**k); D = D.derivative()
            co = [fmpq(0)] + cs                      # w^{k+1}
            s.A.append(acb_poly([acb(arb(v)) for v in co]))
            s.Aneg.append(acb_poly([acb(arb(v)) * (-1)**i for i, v in enumerate(co)]))
        dM = []; D = M
        for k in range(M.degree() + 1): dM.append(abs(D(fmpq(1)))); D = D.derivative()
        s.dM1 = dM
        K0 = (M * M).integral(); K0 = K0(fmpq(1)) - K0(fmpq(-1)); s.L1 = (2 * arb(K0)).sqrt()   # |M|_1 <= sqrt(2 |M|_2^2)
        s.sth = arb(theta).sqrt(); s.ke = s.sth.cos()**2
    def derivs(s, zeta, J):
        """[M^(j)(zeta) for j<J] as acb balls"""
        w = 1 / (acb(0, 1) * zeta); e = (acb(0, 1) * zeta).exp(); ei = 1 / e; out = []; ij = acb(1)
        for j in range(J):
            v = e * s.A[j](w) + (ei * s.Aneg[j](w) if j % 2 == 0 else -ei * s.Aneg[j](w))
            out.append(ij * v); ij = ij * acb(0, 1)
        return out
    def Dw(s, z):
        """upper bound of D at z (arb)"""
        ph = s.sth * arb(z) / arb(s.c)
        if float(ph.upper()) >= 1.5707963:      # near or beyond pi/2: use D <= cos^2 sqrt(th) (always true)
            return s.ke
        return s.ke - ph.cos()**2              # D is nondecreasing in z, so D(z2) bounds D on the cell
    def cell(s, z1, z2, y1, y2):
        """upper bound of sup D(z)|M^(z+iy)|^2 over [z1,z2]x[y1,y2] (z1,z2,y1,y2 floats/fmpq)"""
        zm = (arb(z1) + arb(z2)) / 2; ym = (arb(y1) + arb(y2)) / 2
        rho = (((arb(z2) - arb(z1)) / 2)**2 + ((arb(y2) - arb(y1)) / 2)**2).sqrt(); rho = arb(rho.upper())
        r = float(rho.upper()); J = 4; t = r**4 / 24.
        while J < s.J and t * np.exp(r) * float(s.L1.upper()) * 3 > 1e-14: J += 1; t *= r / J
        dv = s.derivs(acb(zm, ym), J)
        tot = arb(0); rj = arb(1)
        for j in range(J):
            tot += dv[j].abs_upper() * rj; rj = rj * rho / (j + 1)
        rem = (ym).exp() * s.L1 * rj * rho.exp()        # rj = rho^J/J! now
        bnd = (tot + rem)**2 * s.Dw(z2)
        return math.nextafter(float(bnd.upper()), math.inf), math.nextafter(float(rem.upper()), math.inf), float(tot.mid())
    def tail(s, ZT, y2):
        Z = arb(ZT); tot = arb(0); p = 1 / Z
        for v in s.dM1:
            tot += arb(v) * p; p = p / Z
        T = 2 * arb(y2).exp() * tot
        return math.nextafter(float((s.ke * T**2).upper()), math.inf)

def cover(LC, y1, y2, zmax, target, h0=0.02, hmax=4.0, log=None):
    """adaptive covering of [c, zmax] x [y1,y2]; every cell bound must be <= target. returns (max cell bound, ncells)"""
    z = float(LC.c) * (1 - 1e-12); worst = 0.; n = 0; h = h0; nfail = 0      # start strictly below c (float(c) may exceed c)
    while z < zmax:
        hh = min(h, zmax - z)
        b, rem, mid = LC.cell(z, z + hh, y1, y2); n += 1
        if b <= target:
            worst = max(worst, b); z += hh; h = min(hh * 1.5, hmax)
        else:
            if hh < 1e-5: raise ArithmeticError('cannot certify near z=%.6f: bound %.3e > target %.3e' % (z, b, target))
            h = hh / 3
    return worst, n
