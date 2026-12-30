"""Bernstein bounds for the localization functionals of Appendix C.

Only the binary64 inputs and the directions supplied by the search are used.
Arb forms checked lattice enclosures. A small integer kernel treats every
interior interval including both traces of a discontinuity.
"""
from array import array
from functools import lru_cache
import math
from math import comb, factorial
from pathlib import Path
import subprocess
from flint import arb, fmpq

BINS = 125
D = 19
UNIT = 1 << 60
GRID = 4000
ZERO = arb(0)
ONE = arb(1)


def need(test, message):
    if not test:
        raise ValueError(message)


def lattice(x):
    """Provide an integer at distance at most one unit from x * UNIT."""
    y = x * UNIT
    z = int((y.mid()+arb(1)/2).floor().fmpz())
    need(abs(y-z) < 1, "lattice enclosure")
    return z


def bernstein(r, k):
    """Index k of the degree-D Bernstein representation of (2t-1)^r."""
    return fmpq(sum((-1)**(r-j)*comb(r,j)*comb(D-r,k-j)
                    for j in range(max(0,k+r-D),min(k,r)+1)), comb(D,k))


class Minima:
    """Rows are stored by the integer child, sent once per frequency."""

    def __init__(self, path, replay):
        need(array('q').itemsize == 8, "eight-byte words required")
        self.H = [[arb(bernstein(r,k)) for r in range(D+1)] for k in range(D+1)]
        need(UNIT * fmpq(233,250)**20 < factorial(20), "trigonometric remainder")
        self.rows = 0
        self.cache = {}
        self.count = 0
        self.child = subprocess.Popen([str(Path(path).resolve())], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.checker = subprocess.Popen([str(Path(replay).resolve())], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.segments = self.nodes = self.leaves = self.depth = 0
        self.const = self.push([UNIT]*(BINS*(D+1)))
        self.x = self.push([lattice((b+arb(k)/D)/BINS) for b in range(BINS) for k in range(D+1)])
        self.x2 = self.push([lattice((b*b+2*b*arb(k)/D+arb(k*(k-1))/(D*(D-1)))/BINS**2)
                             for b in range(BINS) for k in range(D+1)])

    def push(self, col):
        need(len(col)==BINS*(D+1), "column length")
        msg = array('q',[0]+col).tobytes()
        self.child.stdin.write(msg)
        self.checker.stdin.write(msg)
        i = self.rows
        self.rows += 1
        return i

    def trig(self, key, xi, centered):
        """Generate a pair of rows for the exponential at xi*(x-offset)."""
        tag=(type(key),key,centered)
        need(0 < xi < 233, "frequency")
        # Cache keys are either the exact binary frequency, or the half-width
        # of an arch in grid units. Each has a unique prescribed frequency.
        expect = arb(key) if isinstance(key,float) else arb.pi()*GRID/(2*key)
        need(xi.overlaps(expect) and xi.mid()==expect.mid(), "frequency key")
        if tag in self.cache:
            return self.cache[tag]
        xi=expect
        a = [(xi/(2*BINS))**r * (-1)**(r//2) / factorial(r) for r in range(D+1)]
        re = [sum(a[r]*h[r] for r in range(0,D+1,2)) for h in self.H]
        im = [sum(a[r]*h[r] for r in range(1,D+1,2)) for h in self.H]
        cosine,sine=[],[]
        for b in range(BINS):
            s,c = (xi*(2*b+1-(BINS if centered else 0))/(2*BINS)).sin_cos()
            for u,v in zip(re,im):
                cosine.append(lattice(c*u-s*v))
                sine.append(lattice(s*u+c*v))
        result = self.push(cosine), self.push(sine)
        self.cache[tag]=result
        return result

    def minimum(self, terms):
        """Bound min(0,inf f). Intervals are in units of 1/4000."""
        terms = [(i,b,l,r) for i,b,l,r in terms if not b.is_zero() and l != r]
        if not terms:
            return ZERO
        size = sum(abs(b) for _,b,_,_ in terms)
        # Exponent selection can affect tightness but is not relied on.
        # The exact norm of the rounded weights is checked again by the child.
        scale = arb(2)**(math.frexp(float(size))[1]+1)
        need(scale>0 and size<=scale, "scaling")
        words = array('q',[len(terms)])
        for i,b,l,r in terms:
            need(0 <= l < r <= GRID, "support")
            words.extend((i,lattice(b/scale),l,r))
        self.child.stdin.write(words.tobytes())
        self.child.stdin.flush()
        result = array('q',self.child.stdout.read(8))
        need(len(result)==1 and result[0]<=0, "integer reply")
        ok,seg,nodes,leaves,depth = self.audit(result[0],words)
        need(ok==1 and 125<=seg<=GRID and seg<=leaves<=nodes<=500000 and 0<=depth<=30,
             "integer certificate rejected at residual "+str(self.count))
        self.segments += seg
        self.nodes += nodes
        self.leaves += leaves
        self.depth = max(self.depth,depth)
        self.count += 1
        # Per weight, replacing the coefficient of an exact basis function
        # incurs <= scale/UNIT since the function has modulus at most 1.
        # Each basis function costs <= 2/UNIT (Taylor and lattice).
        return (result[0]-len(terms)-2)*scale/UNIT

    def audit(self,cut,terms):
        self.checker.stdin.write(array('q',[terms[0],cut]).tobytes()+terms[1:].tobytes())
        self.checker.stdin.flush()
        result = array('q',self.checker.stdout.read(40))
        need(len(result)==5,"incomplete certificate reply")
        return result

    @staticmethod
    def finish(proc):
        try:
            proc.stdin.write(array('q',[-1]).tobytes())
            proc.stdin.close()
        finally:
            need(proc.wait()==0, "integer kernel failure")
            proc.stdout.close()

    def close(self):
        try:
            self.finish(self.child)
        finally:
            self.finish(self.checker)

    def report(self):
        need(self.count>0 and self.nodes>=self.leaves>=self.segments>=125*self.count,
             "integer certificate counts")
        print("BERNSTEIN REPLAY OK",self.count,"claims",self.segments,"segments",
              self.nodes,"nodes",self.leaves,"leaves",self.depth,"max depth",flush=True)

    def sample(self):
        q = self.minimum([(self.const,ONE/16,0,GRID),
                          (self.x,-ONE,0,GRID),(self.x2,ONE,0,GRID)])
        need(-arb(3)/16-arb("1e-13") < q <= -arb(3)/16, "interior minimum")
        q = self.minimum([(self.x,-ONE,0,31),(self.const,-ONE/160,31,GRID)])
        need(-arb(31)/GRID-arb("1e-13") < q <= -arb(31)/GRID, "left trace")
        q = self.minimum([(self.x,ONE,2373,GRID),(self.const,-ONE,2373,GRID)])
        need(-arb(1627)/GRID-arb("1e-13") < q <= -arb(1627)/GRID, "right trace")
        c,s = self.trig(232.5,arb(232.5),True)
        q = self.minimum([(c,arb(3),0,GRID),(s,arb(4),0,GRID)])
        need(-arb(5)-arb("2e-13") < q <= -5, "phase minimum")
        print("Integer kernel OK. Interior, two one-sided traces, 3-4-5 wave.")
        # Each proposed false bound exceeds a negative one-sided value
        # by a single 2^-60 unit. The last trial also detects truncation
        # of an odd negative coefficient in a scaled dot product.
        for col,w,l,r,b in [(self.const,-1,0,1,-1),(self.const,-77,3999,4000,-77),
                           (self.const,-3,31,33,-3),(self.x,-1,0,32,-1)]:
            data=array('q',[1,col,w,l,r])
            need(self.audit(b,data)[0]==1,"correct minimum rejected")
            need(self.audit(b+1,data)[0]==0,"one-unit false lower bound accepted")
        print("REJECTED four one-unit Bernstein changes",flush=True)

def index(q):
    x = float(q)
    k = round(GRID*x)
    need(0 <= k <= GRID and abs(arb(x)*GRID-k)<arb("1e-9"), "endpoint index")
    return k


def pos(y):
    f = float(y)
    need(f >= 0 and math.isfinite(f), "nonnegative finite multiplier")
    return arb(f)


def real(y):
    x = arb(float(y))
    need(x.is_finite(), "finite coefficient")
    return x


def down(x):
    y = math.nextafter(float(x.lower()),-math.inf)
    need(math.isfinite(y) and arb(y) <= x, "outward endpoint")
    return y


def up(x):
    return -down(-x)


def add(term, key, value, l=0, r=GRID):
    if not value.is_zero():
        term.append((key,value,l,r))


class System:
    def __init__(self, core):
        self.core = core
        # The four components of Branches.Schedule. Shared by every branch.
        self.tones, self.ends, self.cones, self.arches = set(), set(), set(), set()
        self.al = arb(5059129290065581)/2**50
        self.M = arb("2.43677664")
        self.mass = self.M.sqrt()
        self.m0 = arb("1.56027794204")
        self.m1 = arb("1.5610178219")
        self.S = self.M-2
        self.K = 2-2*self.al.sin()/self.al
        self.gap = self.M-self.K
        need(arb.pi()<self.al<2*arb.pi() and self.m0**2<self.K<self.M<self.m1**2,
             "initial inequalities")
        need(2*arb.pi()/self.al>arb("1.398") and (self.al/2).sin()>arb("0.780")
             and arb("0.00230938357")<self.gap<arb("0.00230938358"),"ratio constants")

    def ratio(self, x):
        need(x>0,"positive frequency")
        if x<=self.al:
            return (1-x.cos())/(1-self.al.cos())
        need(x>=self.al,"frequency branch")
        return (x/self.al)**2

    @lru_cache(maxsize=256)
    def frequency(self, f):
        x=arb(f)
        k=2*x.sin()/x
        c,s=self.core.trig(f,x,True)
        d,_=self.core.trig(f,x,False)
        lo=max(0.,down(k+self.K-2-(self.ratio(x)-1).max(ZERO)*self.gap))
        hi=up(k+self.S)
        return k,lo,hi,c,s,d

    @lru_cache(maxsize=2048)
    def arch(self,A,dl,hw,center):
        need(0<dl<2*hw and dl+hw<=center<=GRID and A>0,"arch support")
        d=arb(dl)/GRID
        w=arb.pi()*GRID/(2*hw)
        c,s=self.core.trig(hw,w,False)
        m=arb(min(hw,GRID-center+dl))/GRID
        price=(1+(w*m).sin())/w
        z=self.gap+2*(d-(self.al*d).sin()/self.al)
        v=arb(A)**2-self.ratio(w)*z
        need(v>0,"arch positivity")
        return c,s,v.sqrt(),price,(w*center/GRID).sin_cos(),(w*(center-dl)/GRID).sin_cos()

    def extra(self,q,t,mu,sig):
        tag=q[0]
        one=self.core.const
        if tag=="low":
            add(mu,one,-t,0,index(q[1]))
            return t*real(q[2])
        if tag in ("up","sup"):
            l,r=map(index,q[1:3])
            need(l<r,"upper window")
            add(mu if tag=="up" else sig,one,t,l,r)
            return -t*real(q[3])
        if tag=="cone":
            side=q[1]
            e,l,r=map(index,q[2:5])
            need(side in (0,1) and 0<e and l<r and r+e<=GRID, "cone")
            if pos(q[5])>0:
                self.cones.add((e,l,r,float(q[5])))
            add(mu,one,-t,*( (0,e) if not side else (GRID-e,GRID) ))
            add(mu,one,t*pos(q[5]),*( (l,r) if not side else (GRID-r,GRID-l) ))
            return ZERO
        need(tag=="lobe","unknown hypothesis")
        dl,h,z=map(index,q[2:5])
        c,s,A,I,(s1,c1),(s2,c2)=self.arch(float(q[1]),dl,h,z)
        self.arches.add((dl,h,z,float(q[1])))
        for col,a,b in ((c,c1,c2),(s,s1,s2)):
            add(mu,col,t*A*a,z-h,min(GRID,z+h))
            add(sig,col,-t*b/2,z-dl-h,z-dl)
            add(sig,col,-t*a/2,z,min(GRID,z+h))
        add(sig,one,-t/2,z-dl,z)
        return -I*t


class Fourier:
    """A fixed list of frequencies. Inputs to evaluate are one dual witness."""
    def __init__(self,system,frequencies):
        self.sys=system
        self.x=tuple(map(float,frequencies))
        self.n=len(self.x)
        self.k,self.nl,self.nh,self.c,self.s,self.d=zip(*(system.frequency(f) for f in self.x))
        need(len(set(self.x))==self.n, "distinct frequencies")
        system.tones.update(self.x)

    def evaluate(self,lo,hi,nl,nh,ends,previous,t,obj):
        z=self.sys
        core=z.core
        one=core.const
        mu,sig=[],[]
        need(len(lo)==len(hi)==len(nl)==len(nh)==self.n,"frequency ranges")
        # Global mass secant, mass-square ceiling, and mass tangent.
        a,b,h=map(pos,(t["mass1"],t["bud"],t["l5"]))
        v=real(t["z5"])
        need(h>0 or v==0,"mass tangent")
        add(mu,one,-a*(z.m0+z.m1)-2*v)
        add(sig,one,a+b-h)
        cost=a*(2+z.m0*z.m1)-b*z.S
        if h>0:
            cost-=2*h+v*v/h

        # The Fourier square constraints and the three cuts for each narrow arc.
        need(len(t["lam"])==len(t["z2"])==len(t["z3"])==self.n,"Fourier dimensions")
        P,Q,C=[],[],[]
        for j,(lam,u,v) in enumerate(zip(t["lam"],t["z2"],t["z3"])):
            h=pos(lam)
            u,v=real(u),real(v)
            P.append(-2*u)
            Q.append(-2*v)
            C.append(-h)
            if h>0:
                cost-=h*self.k[j]+(u*u+v*v)/h
            else:
                need(u==v==0,"Fourier tangent")
        for idx,y,p,m in zip(t["act"],t["chord"],t["wp"],t["wm"],strict=True):
            j=int(idx)
            need(0<=j<self.n,"arc index")
            y,p,m=pos(y),pos(p),pos(m)
            if y==p==m==0:
                continue
            l,r=real(lo[j]),real(hi[j])
            D=(r-l)/2+ONE/(1<<40)
            need(0<=D<arb.pi()/2,"arc half-width")
            s,c=D.sin_cos()
            u,v=((l+r)/2).sin_cos()
            R=y+s*(p+m)
            J=c*(m-p)
            P[j]-=R*v-J*u
            Q[j]-=R*u+J*v
            if y>0:
                L,H=real(nl[j]),real(nh[j])
                need(0<=L<=H and H>0,"squared moduli")
                L,H=L.sqrt(),H.sqrt()
                b=y*c/(L+H)
                C[j]+=b
                cost+=b*(self.k[j]+L*H)
        # Endpoint products, previous windows, arches and cones.
        need(len(ends)>=len(t["cu"])==len(t["cv"]),"corner dimensions")
        for e,p,q in zip(ends,t["cu"],t["cv"]):
            i=index(e)
            need(i>0,"endpoint width")
            z.ends.add(i)
            a,b=pos(p),pos(q)
            add(mu,one,-a,0,i)
            add(mu,one,-b,GRID-i,GRID)
            cost+=2*(a*b*i/GRID).sqrt()
        for hyp,y in zip(previous,t["extra"],strict=True):
            w=pos(y)
            if w>0:
                cost+=z.extra(hyp,w,mu,sig)
        # Objectives in the multipliers use N minus its constant Fourier term.
        tag="S" if obj is None else obj[0]
        if tag=="S":
            add(sig,one,ONE)
        elif tag in ("mu","sb","p2"):
            l,r=map(index,obj[1:3])
            need(l<r,"objective window")
            if tag=="p2":
                for col,w in zip((one,core.x,core.x2),obj[3:],strict=True):
                    add(mu,col,real(w),l,r)
            else:
                add(mu if tag=="mu" else sig,one,real(obj[3]),l,r)
        elif tag=="steps":
            for l,r,w in obj[1]:
                i,j=index(l),index(r)
                need(i<j,"step window")
                add(mu,one,real(w)*real(obj[2]),i,j)
        elif tag=="tr":
            j=self.x.index(float(obj[1]))
            P[j]+=real(obj[2])
            Q[j]+=real(obj[3])
        elif tag=="N":
            j=self.x.index(float(obj[1]))
            C[j]+=real(obj[2])
        else:
            raise ValueError("invalid objective")
        for j in range(self.n):
            add(mu,self.c[j],P[j])
            add(mu,self.s[j],Q[j])
            add(sig,self.d[j],C[j])
        return cost+z.mass*core.minimum(mu)+z.S*core.minimum(sig)

