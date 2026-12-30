#!/usr/bin/env python3
"""Independent piecewise constant proof of coercivity (Appendix F).

Reads only approximation coefficients. Uses exact knot arithmetic, Arb for
univariate integrals and integers for the symmetric matrix tests. Numerical
linear algebra supplies a candidate Gram factor, with no trust in its entries.
"""
import argparse
from bisect import bisect_right
from math import comb, factorial
from pathlib import Path
import sys

import numpy as np
from flint import arb as A, arb_poly as P, fmpq as Q, ctx
sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as ref
from reference import dec, need, S
from response import candidate

ctx.prec = 1024
ZERO, ONE, X = P(), P([1]), P([0,1])
PI = A.pi()
TH, V0, ELL = map(dec,('.95','.0000163','.055'))
CORNERS = [(a,b) for a in map(dec, ('.6219','.6303')) for b in map(dec, ('-.0048','.0071'))]


def shift(m, b):
    return P([A(b),A(m)])


def taylor(s):
    # All arguments used here have absolute value <= 4.
    return P([A(1)/factorial(i) for i in range(49)])(s)


def integ(p, l, u):
    q = p.integral()
    return q(A(u))-q(A(l))


def knots(l, u, *families):
    return sorted({l,u}|{v for f in families for v in f if l<v<u})


def pairs(y):
    return zip(y,y[1:])


class Pieces:
    def __init__(self, nodes, polys):
        self.x, self.p = nodes, polys
        need(len(nodes)==len(polys)+1 and all(l<r for l,r in pairs(nodes)), 'polynomial pieces')

    def at(self,x):
        j = bisect_right(self.x,x)-1
        return self.p[j] if 0<=j<len(self.p) else ZERO

    def integral(self, f=None):
        out = A(0)
        for (l,u),p in zip(pairs(self.x),self.p):
            out += integ(f(p) if f else p,l,u)
        return out

    def primitive(self):
        # Continuous primitive on the partition.
        b, polys = A(0),[]
        for (l,u),f in zip(pairs(self.x),self.p):
            y = f.integral()
            y = y+(b-y(A(l)))
            b = y(A(u))
            polys.append(y)
        return Pieces(self.x,polys)

    def convert(sections):
        return Pieces([Q(l)/S for l,_,_ in sections]+[Q(sections[-1][1])/S],
            [P([A(z*Q(S)**i) for i,z in enumerate(p.coeffs())]) for _,_,p in sections])


class Mesh:
    def __init__(self):
        a,b,h,w,p = ref.load(ref.DATA)
        self.a, self.b = a,b
        self.mass = a+ref.integral(h)
        self.h,self.w,self.p,self.y = [Pieces.convert(f) for f in (h,w,p,candidate(h))]
        need(self.h.x==self.p.x==self.w.x==self.y.x, 'common knots')
        self.nodes = self.h.x
        self.t = (1-b)/1252
        self.n = 1416
        self.l = b-82*self.t
        self.u = 1+82*self.t
        self.length = self.u-self.l
        need(self.l+self.t*self.n==self.u and 2*self.l>b and self.length<1 and
             82*self.t>ELL+dec('3e-6'), 'mesh containment')
        need(Q(55*4**49,factorial(49)) < dec('1e-30'), 'exponential error')
        need(abs(self.mass-dec('1.5610178211032992034381358678503554035819193'))
             < dec('1e-29'),'approximate mass')

    def phi(self, z):
        polys = [P([A(1/self.mass)])]+[y*A(z)-w+A(1/self.mass) for w,y in zip(self.w.p,self.y.p)]
        return Pieces([Q(0)]+self.nodes,[p*A(1/(2*ELL)) for p in polys])

    def sum_profile(self, z):
        return Pieces(self.nodes,[h+p*A(z) for h,p in zip(self.h.p,self.p.p)])

    def elementary_bounds(self):
        for f in (self.h,self.w,self.p,self.y):
            for (l,u),p in zip(pairs(f.x),f.p):
                for v in (p,p.derivative()):
                    co = v(shift((u-l)/2,(l+u)/2)).coeffs()
                    need(sum(abs(c) for c in co)<100,'local polynomial size')
        need(Q(1)<self.mass<2 and dec('.62')<self.a<dec('.63') and
             dec('.16')<self.b<dec('.161') and self.u<dec('1.06') and
             self.l>dec('.10'), 'domain of Taylor bounds')
        print('POLYNOMIAL SIZES PASS profiles and first derivatives')

    def integral_I2(self):
        # The maximum of the two squares changes at H=1/(2a).
        # Test the sign by the sum of absolute nonconstant coefficients.
        def part(f,g,h,l,r,depth=0):
            q = h(shift((r-l)/2,(l+r)/2))
            rem = sum(abs(c) for c in q.coeffs()[1:])
            if q[0]>rem:
                return integ(f,l,r)
            if q[0]<-rem:
                return integ(g,l,r)
            if depth==50:
                # The two squares on a cell differ by an explicit multiple
                # of H-1/(2a). A crude absolute bound also suffices here.
                need(abs(q[0])+rem<A('1e-8'),'undecided cell')
                return integ(f,l,r)+A(0,A(r-l)*A('1e-6'))
            u = (l+r)/2
            return part(f,g,h,l,u,depth+1)+part(f,g,h,u,r,depth+1)
        w = taylor(shift(4,-4*self.b))*A(ELL)
        limits = iter(('.882779625831062','.8482037','.8817065','.8471497'))
        for a in map(dec,('.621922','.630288')):
            for z in map(dec,('-.004679','.006212')):
                H = self.sum_profile(z)
                total = A(0)
                for (l,r),h in zip(pairs(H.x),H.p):
                    total += part(w*h*h,w*(A(1/a)-h)**2,h-A(1/(2*a)),l,r)
                print('I2',a,z,total.str(17),flush=True)
                if a==dec('.621922') and z<0:
                    need(total-A('1e-18')>A('.88277962583'),'I2 lower denominator')
                need(total+A('1e-18')<A(next(limits)),'I2 budget')

    def derivative(self,a,z):
        """Integrate the square on the diamond 2l+|s| <= r <= 2u-|s|."""
        b,l,u,L = self.b,self.l,self.u,self.length
        phi, H = self.phi(z), self.sum_profile(z)
        rknots = knots(2*l,2*u,H.x)
        sknots = knots(Q(0),L,phi.x,[r-2*l for r in rknots],[2*u-r for r in rknots])
        rterms = []
        for x,y in pairs(rknots):
            f = H.at((x+y)/2)
            rterms.append([taylor(shift(-2,4*b)),f,f.derivative(),ONE])
        neg,pos = taylor(-2*X),taylor(2*X)
        s_even,s_odd = [],[]
        for x,y in pairs(sknots):
            mid = (x+y)/2
            f = phi.at(mid)
            s_even.append([-2*f,ZERO,(pos+neg)*A(Q(1,2)),ZERO])
            s_odd.append([f.derivative(),pos-neg,ZERO,
                          neg*A(-1/(2*a)) if mid>b else ZERO])
        # Average over signs of s. Jacobian 1/2 times two halves.
        hs2 = A(0)
        upper,lower = shift(-1,2*u),shift(1,2*l)
        for i in range(4):
            for j in range(i+1):
                g = Pieces(rknots,[v[i]*v[j] for v in rterms]).primitive()
                for (x,y),e,o in zip(pairs(sknots),s_even,s_odd):
                    m = (x+y)/2
                    f = e[i]*e[j]+o[i]*o[j]
                    if len(f)==0:
                        continue
                    v = g.at(2*u-m)(upper)-g.at(2*l+m)(lower)
                    hs2 += (1 if i==j else 2)*integ(f*v,x,y)
        hs = hs2.sqrt()+A('1e-18')
        # All jumps including any mismatches in the input polynomials.
        jump = A(0)
        for k,r in enumerate(phi.x[1:-1],start=1):
            if r>=L:
                continue
            delta = (phi.p[k]-phi.p[k-1])(A(r))
            add = (-2*A(b)).exp()/(4*A(a)) if r==b else A(0)
            bounds = [abs(delta*A(-2*(v-2*b)).exp()+add) for v in (2*l+r,2*u-r)]
            jump += 2*bounds[0].max(bounds[1])
        for k,r in enumerate(H.x[1:],start=1):
            if not 2*l<r<2*u:
                continue
            delta = ((H.p[k] if k<len(H.p) else ZERO)-H.p[k-1])(A(r))
            jump += abs(delta)*A(2*min(r-2*l,2*u-r)).cosh()
        beta = A(self.t)/PI*(hs+jump)
        print('DERIVATIVE',a,z,'HS',hs.str(9),'J',jump.str(9),'beta',beta.str(9),flush=True)
        need(hs>0 and beta<A('.00243'),'derivative budget')

    def rank(self):
        """Cell integrals of the two orthonormal directions."""
        b,l,u,t = self.b,self.l,self.u,self.t
        c = self.w.p[0](A(b))
        ep = taylor(shift(2,-2*b))*A(ELL).sqrt()
        em = taylor(shift(-2,2*b))*(1/A(ELL).sqrt())
        x = knots(b,Q(1),self.nodes,[k+b for k in self.nodes],[k-b for k in self.nodes])
        fg = []
        for j,k in pairs(x):
            m = (j+k)/2
            h, w = self.h.at(m),self.w.at(m)
            left = self.w.at(m-b)(shift(1,-b))-c if m>2*b else ZERO
            right = self.h.at(m+b)(shift(1,b)) if m<1-b else P([A(1/self.a)])
            f = em*w.derivative()+ep*h.derivative()
            g = em*(w-c-left)+ep*(right-h)
            fg.append((f,g))
        n1 = Pieces(x,[f*f for f,g in fg]).integral().sqrt()
        ip = Pieces(x,[f*g for f,g in fg]).integral()/n1
        n2 = Pieces(x,[(g-f*(ip/n1))**2 for f,g in fg]).integral().sqrt()
        need(A('5.725347019')<n1<A('5.725347020') and A('.692379399')<ip<A('.692379400')
             and A('.288523568')<n2<A('.288523569'),'orthonormalization')
        def vector(fs):
            J = Pieces(x,fs).primitive()
            ys = []
            for j in range(1253):
                r = b+j*t
                ys.append(J.p[-1](A(1)) if j==1252 else J.at(r)(A(r)))
            return [A(0)]*82+[(q-p)/A(t).sqrt() for p,q in pairs(ys)]+[A(0)]*82
        w1 = vector([f*(1/n1) for f,g in fg])
        w2 = vector([(g-f*(ip/n1))*(1/n2) for f,g in fg])
        q1,q2 = [1-sum(y*y for y in row) for row in (w1,w2)]
        need(0<q1<A('9.58e-7') and 0<q2<A('7.52e-6') and q1+q2/4<A('3e-6') and
             q1+q2/16<A('.0012')**2,'discarded directions')
        print('DIRECTIONS PASS',n1.str(14),ip.str(14),n2.str(14),q1.str(8),q2.str(8),flush=True)
        return w1,w2



    def diagonals(self):
        """Ball enclosures of the diagonals and anti-diagonals of PTP."""
        t,b,n = self.t,self.b,self.n
        h = A(t)
        om = A(TH/V0).sqrt()
        s = A(V0).sqrt()
        k = A(TH).sqrt().cos()**2
        c = A('.5')-k

        def sinc(z):
            return om if z.is_zero() else (om*z).sin()/z

        def pair(z):
            def prim(u):
                return u*(om*u).si()+(om*u).cos()/om
            y = (c*prim(z)+(prim(z-2*s)+prim(z+2*s))/4)/PI
            y2 = ((c*c+A('.125'))*sinc(z)+c*(sinc(z-2*s)+sinc(z+2*s))/2+
                  (sinc(z-4*s)+sinc(z+4*s))/16)/PI
            return y,y2
        band = [pair(A(t*i)) for i in range(-1,n+1)]
        ks = [(r[0]-2*m[0]+l[0])/h for l,m,r in zip(band,band[1:],band[2:])]
        grad = [(2*m[1]-l[1]-r[1])*h/PI**2 for l,m,r in zip(band,band[1:],band[2:])]
        # Ep at distance i*t: its diagonal is the linear-weighted integral
        # of exp(-2s)/2 on [b,1]. Use the degree-48 Taylor polynomial.
        w = (taylor(-2*X)*A('.5'))
        ep = []
        for i in range(n):
            x = i*t
            total = A(0)
            for l,r,weight in ((x-t,x,shift(1,t-x)),(x,x+t,shift(-1,x+t))):
                if r>b:
                    total += integ(w*weight,max(l,b),r)
            ep.append(total/h+A(0,A('1e-28')))
        self.k,self.ks,self.grad,self.ep = k,ks,grad,ep
        # Half sinh(2u), 0<=u<=t. Taylor through order ten.
        need(t<dec('.000671') and (2*t)**11*2/factorial(11)<dec('1e-38'),
             'Galerkin remainder')
        weight = P([A(Q(2**j,2*factorial(j))) if j%2 else A(0) for j in range(10)])

        def triangular(fs,start,count,even):
            # For each cell evaluate the profiles with the left- and
            # right-facing integration weights. A split is made at every knot.
            offset = 0 if even else -1
            hits = [[] for _ in fs]
            for i in range(offset,count):
                l,r = start+i*t,start+(i+1)*t
                wl,wr = weight(shift(1,-l)),weight(shift(-1,r))
                for f,out in zip(fs,hits):
                    left,right = A(0),A(0)
                    for u,v in pairs(knots(l,r,f.x)):
                        poly = f.at((u+v)/2)
                        if len(poly):
                            left += integ(poly*wl,u,v)
                            right += integ(poly*wr,u,v)
                    out.append((left,right))
            out = []
            for sub in hits:
                z = [2*sub[0][1]/h] if even else []
                z += [(u[0]+v[1])/h for u,v in pairs(sub)]
                need(len(z)==count,'diagonal count')
                out.append([q+A(0,A('1e-31')) for q in z])
            return out
        Y = Pieces([Q(0)]+self.nodes,[ZERO]+[v*A(1/(2*ELL)) for v in self.y.p])
        self.tv,self.ty = triangular([self.phi(Q(0)),Y],Q(0),n,True)
        self.th,self.tp = triangular([self.h,self.p],2*self.l+t,2*n-1,False)
        self.ee = [A(-2*(2*self.l+(i+1)*t-2*b)).exp() for i in range(2*n-1)]
        self.ch = [A(2*i*t).cosh() for i in range(n)]
        print('DIAGONALS PASS',n,'P0, first Ks and derivative multiplier entries',
              ks[0].str(10),grad[0].str(10),flush=True)

    def verify_pair(self):
        need(A(self.t)*2/PI<A('.00043'),'Ep projection')
        rho = dec('.150897')
        need(rho+dec('.00043')**2/(rho-dec('.00043'))<dec('.1509'),'Ep upper bound')
        m = Symmetric(self.n)
        m.direct([A(rho)-self.ep[0]]+[-z for z in self.ep[1:]])
        m.positive('Ep',3e-6)

    def verify_corner(self, a, z, w1, w2):
        # The block estimate with weights 1/5, 4/5. Absorb the
        # discarded part of the rank correction into the second term.
        beta,beta_rank = A('.00243'),A('.00120')
        eps = A('.00594')
        a,z = A(a),A(z)
        d = a*self.k-A('.150900')/(2*a)-A('.041')
        gap = d-beta-A('.000003')-eps
        need(gap>A('.025'),'orthogonal complement gap')
        diag = d-eps-5*(beta+beta_rank)**2/(4*gap)
        m = Symmetric(self.n)
        base = [a*k+e/(2*a)-5*a*a*v/gap for k,e,v in zip(self.ks,self.ep,self.grad)]
        base[0] += diag
        m.direct(base)
        m.product([x+z*y for x,y in zip(self.tv,self.ty)],self.ee,34,26)
        m.product(self.ch,[x+z*y for x,y in zip(self.th,self.tp)],24,36)
        m.subtract_rank(w1)
        m.subtract_rank([v/2 for v in w2])
        m.positive('corner '+a.str(6)+' '+z.str(6),1.e-5)


SCALE = 2**60


def rounded(values,bits):
    # The method of finding the integer is immaterial: verify its enclosure.
    scale = 2**bits
    arr = []
    for z in values:
        v = z*scale
        q = int((v+A('.5')).mid().floor().unique_fmpz())
        need(abs(v-q)<A('.51') and abs(q)<2**60,'dyadic enclosure')
        arr.append(q)
    return np.array(arr,dtype=np.int64)


def dot_factor(f):
    # This is the only dense product that the certificate trusts.
    # Check row norms using arbitrary-precision integers. Cauchy--Schwarz
    # then bounds every partial sum of every scalar product by SCALE.
    need(f.dtype==np.int64 and f.ndim==2 and f.shape[0]==f.shape[1],'factor type')
    for row in f.tolist():
        need(sum(y*y for y in row)<SCALE,'factor row norm')
    return np.einsum('ik,jk->ij',f,f,optimize=False)


def residual(m,gram,entry_error):
    d = m-gram
    n = len(d)
    need(np.array_equal(d,d.T),'residual symmetry')
    diag = d.diagonal().copy()
    d.flat[::n+1] = 0
    need(int(np.abs(d).max())*n<2**62,'residual sum overflow')
    margin = int((diag-np.abs(d).sum(1)).min())
    need(margin>n*entry_error,'diagonal dominance')
    return margin-n*entry_error


class Symmetric:
    def __init__(self,n):
        self.n = n
        i,j = np.ogrid[:n,:n]
        self.diff,self.total = np.abs(i-j),i+j
        self.limit,self.error = 0,Q(0)
        self.m = np.zeros((n,n),dtype=np.int64)

    def direct(self,values):
        v = rounded(values,60)
        self.limit += int(np.abs(v).max())
        need(self.limit<SCALE,'direct range')
        self.m += v[self.diff]
        self.error += 1

    def add_product(self,u,v,rank=False):
        a,b = int(np.abs(u).max()),int(np.abs(v).max())
        self.limit += a*b
        need(self.limit<SCALE,'fixed-point range')
        self.error += dec('.51')*(a+b)+1
        if rank:
            self.m -= np.outer(u,v)
        else:
            self.m += u[self.diff]*v[self.total]

    def product(self,x,y,i,j):
        need(i+j==60,'scale')
        self.add_product(rounded(x,i),rounded(y,j))

    def subtract_rank(self,x):
        p = rounded(x,30)
        self.add_product(p,p,True)

    def positive(self,name,shift):
        need(np.array_equal(self.m,self.m.T),'target symmetry')
        need(self.n*self.error<dec('1e-6')*SCALE,'entry budget')
        # Untrusted proposal. The only output used is the integer array f.
        c = np.linalg.cholesky(self.m.astype(np.float64)/SCALE-shift*np.eye(self.n))
        f = np.rint(c*2**30).astype(np.int64)
        gram = dot_factor(f)
        lower = residual(self.m,gram,self.error)
        need(lower>dec('1e-6')*SCALE,'verified margin')
        print('INTEGER GRAM PASS',name,'entry budget times n',ref.say(self.error*self.n/SCALE,5),
              'lower in millionths',int((lower*10**6/SCALE).floor()),flush=True)


def controls():
    def rejected(reason, work):
        try:
            work()
        except ValueError as exc:
            need(str(exc)==reason,'unexpected rejection')
        else:
            raise RuntimeError('accepted altered input '+reason)
    f = np.eye(2,dtype=np.int64)*2**28
    g = dot_factor(f)
    t = g+np.eye(2,dtype=np.int64)*2**20
    need(residual(t,g,1)>0,'positive control')
    f[0,0]+=2**20
    rejected('diagonal dominance',lambda: residual(t,dot_factor(f),1))
    f[0,0]=2**30
    rejected('factor row norm',lambda: dot_factor(f))
    rejected('diagonal dominance',lambda: residual(t,g,2**19))
    t[0,1]+=1
    rejected('residual symmetry',lambda: residual(t,g,1))
    print('MATRIX CONTROLS PASS 4 rejections')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--integrals',action='store_true',help='only check the four scalar maxima')
    opt = parser.parse_args()
    mesh = Mesh()
    mesh.elementary_bounds()
    mesh.integral_I2()
    if opt.integrals:
        return
    w = mesh.rank()
    mesh.diagonals()
    mesh.verify_pair()
    for a,z in CORNERS:
        mesh.derivative(a,z)
        mesh.verify_corner(a,z,*w)
    controls()
    print('COERCIVITY PASS integer Gram matrices 5/5, epsilon .00594 before model error')


if __name__ == '__main__':
    main()
