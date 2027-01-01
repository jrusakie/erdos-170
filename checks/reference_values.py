#!/usr/bin/env python3
"""Check the decimal values of Appendix A and the two quadratic envelopes.

Uses no sampled grid. All polynomials are rational. Each endpoint of a reported
range requires a witness as well as a global inequality on all pieces. Run after
reference.py and propagation.py, whose analytical comparison bounds are used.
"""
from math import comb, factorial
from pathlib import Path
import re
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as r
from reference import P, Q, S, dec, need, deriv, inner, integral, ranges, say
from propagation import coefficients

ERR = dec('1e-20')


def quadratic(f,lo,hi,label):
    """Integrate the regular part of -F'' twice, with initial value and slope zero.
    Here F and the differentiation in the loop use the scaled variable X=S*x.
    Terms from jumps of F or F' are intentionally absent in the two primitives."""
    c,d = Q(0),Q(0)
    L,H = [],[]
    for l,u,q in f:
        slope = (-q.derivative().derivative()).integral()
        slope += c-slope(l)
        val = slope.integral()
        val += d-val(l)
        c,d = slope(u),val(u)
        L.append((l,u,val-P([0,0,dec(lo)/S**2])))
        H.append((l,u,P([0,0,dec(hi)/S**2])-val))
    ranges(L,0,1,label+' lower')
    ranges(H,0,1,label+' upper')
    print(label,'quadratic:',lo,hi,flush=True)


def witness(f,lo,hi,t,sign):
    """Exhibit a point or a one-sided endpoint where sign*f <= t."""
    def seek(p,depth):
        n = max(0,p.degree())
        if min(p(0),p(1)) <= t:
            return True
        c = [z*factorial(i)*factorial(n-i) for i,z in enumerate(p.numer().coeffs())]
        z = min(sum(comb(k,i)*c[i] for i in range(min(k+1,len(c)))) for k in range(n+1))
        if z>t*p.denom()*factorial(n) or not depth:
            return False
        return seek(p(P([0,Q(1,2)])),depth-1) or seek(p(P([Q(1,2),Q(1,2)])),depth-1)
    for l,u,p in f:
        l,u=max(l,lo),min(u,hi)
        if l<u and seek(sign*p(P([l,u-l])),32):
            return True
    return False


def trace(f,x,side=1):
    for l,u,p in f:
        if (side==1 and l<=x<u) or (side==-1 and l<x<=u):
            return p(x)
    raise ValueError('missing one-sided piece')


def table(path):
    part = path.read_text('ascii').split(r'\label{tab:reference-values}',1)[1].split(r'\end{longtable}',1)[0]
    rows = [line.split('&')[1] for line in part.splitlines() if ' & ' in line and not line.startswith('quantity')]
    need(len(rows)==34,'reference table length')
    numbers = [re.findall(r'-?\d+(?:\.\d+)?',row) for row in rows]
    return [[(dec(z),Q(1,10**len(z.split('.')[1])) if '.' in z else dec('1e-12')) for z in row]
            for row in numbers]


def main():
    start = time.monotonic()
    a,b,h,w,p = r.load(r.DATA)
    W = w+coefficients()
    B = int(S*b)
    plus = r.corr(w,h,0,B)
    minus = r.corr(h,W,0,B)
    quadratic(plus,'3.9537076441','4.1795962184','right')
    quadratic(minus,'3.8181157391','3.9316424859','left')
    rows = table(r.HERE.parent / 'paper/sections/A-reference.tex')
    used = set()

    def take(i,k):
        need((i,k) not in used,'duplicate decimal')
        used.add((i,k))
        x,d = rows[i-1][k]
        return x,d-ERR

    def point(i,*values):
        for k,x in enumerate(values):
            t,d = take(i,k)
            need(abs(t-x)<d,f'row {i} entry {k}: difference {say(t-x)}')

    def span(i,f,lo,hi,k=0):
        m,dm = take(i,k)
        M,dM = take(i,k+1)
        ranges(f,m-dm,M+dM,'range row '+str(i),(lo,hi))
        need(witness(f,lo,hi,m+dm,1),'lower witness row '+str(i))
        need(witness(f,lo,hi,-M+dM,-1),'upper witness row '+str(i))

    dh,dw,dW,dp = map(deriv,(h,w,W,p))
    d2h,d2w,d2W = map(deriv,(dh,dw,dW))
    phi = r.corr(h,h,0,S)
    dphi = deriv(phi)
    ddphi = deriv(dphi)
    # Bounds for moving a value on its own side of a moving node.
    for f in (deriv(d2h),deriv(d2W),deriv(ddphi),deriv(deriv(deriv(plus))),
              deriv(deriv(deriv(minus))),dp):
        ranges(f,-1000,1000,'third derivative or direction')
    for f in (dh,d2h,dw,d2w,dW,d2W,dphi,ddphi,deriv(plus),deriv(minus),
              deriv(deriv(plus)),deriv(deriv(minus))):
        ranges(f,-1000,1000,'trace slope')
    for f in (h,W,p,phi,plus,minus):
        knots = sorted({t for l,u,_ in f for t in (l,u)})
        need(all(v-u>dec('1e-20')*S for u,v in zip(knots,knots[1:])),'nearby polynomial nodes')
    hb,wb,pb = trace(dh,B),trace(w,B),trace(p,B)
    # A sign near the endpoint and a separate bound elsewhere fix extremisers.
    J = 17*S//100
    ranges(dw,1,4,'w increasing',(B,J))
    ranges(w,'0.17',2,'w separated',(J,S))
    ranges(dp,-25,-10,'p decreasing',(B,J))
    ranges(p,-6,'5.2','p separated',(J,S))
    need(wb<dec('0.162') and pb>dec('5.28'),'endpoint values')
    # A sign on either side locates all maximisers, even without a uniqueness assumption.
    for f,where,end in ((d2h,'0.304247279992',S-B),(dw,'0.699718175250',S)):
        x = dec(where)*S
        tol = dec('1e-12')*S
        ranges(f,dec('1e-14'),100,'before maximum '+where,(B,x-tol))
        ranges(f,-100,-dec('1e-14'),'after maximum '+where,(x+tol,end))
    beta,sg = a*hb,inner(h,h)-1
    need(beta+ERR<dec('1.918971') and sg/b-ERR>dec('1.6123'),'chord and tangent')
    point(1,1/a,1/a**2)
    point(2,hb,beta)
    point(3,trace(d2h,B),trace(d2h,S-B,-1))
    span(4,dh,B,S-B)
    span(5,d2h,B,S-B)
    point_near = trace(d2h,dec('0.69575272')*S)
    need(abs(point_near-rows[4][0][0])<rows[4][0][1]-ERR,'witness h double prime')
    point(6,integral(h),inner(h,h))
    point(7,inner(dh,dh),inner(h,[(0,S,P([0,Q(1,S)]))]))
    point(8,wb,a*wb)
    point(9,trace(w,S,-1))
    mx,tol = take(9,1)
    ranges(w,0,mx+tol,'w maximum')
    need(witness(w,B,S,-mx+tol,-1),'w maximum witness')
    point(10,trace(dw,B),trace(dw,S,-1))
    point(11,trace(dw,S-B,-1),trace(dw,S-B))
    span(12,dw,B,S)
    need(abs(trace(dw,dec('0.34677505')*S)-rows[11][1][0])<rows[11][1][1]-ERR,'witness w prime')
    point(13,trace(d2w,B))
    span(13,d2w,B,S,1)
    point(14,inner(w,w))
    span(15,W,S,6*S//5)
    span(16,dW,S,S+B)
    span(17,d2W,S,S+B)
    span(18,d2W,S+B,2*S-B)
    span(19,dphi,0,B)
    span(20,ddphi,0,B)
    span(21,dphi,B,S-B)
    span(22,ddphi,B,S-B)
    point(23,trace(ddphi,S-B,-1))
    m = a+integral(h)
    point(24,(m*m-2-a*a)/2,sg)
    point(25,sg/b)
    point(26,trace(plus,B,-1),trace(deriv(plus),B,-1))
    span(27,deriv(deriv(plus)),0,B)
    span(28,deriv(deriv(minus)),0,B)
    for index,f in ((19,dphi),(20,ddphi),(27,deriv(deriv(plus))),(28,deriv(deriv(minus)))):
        values = sorted((trace(f,0),trace(f,B,-1)))
        need(all(abs(x-y)<z-ERR for x,(y,z) in zip(values,rows[index-1])), 'trace row '+str(index))
    point(29,trace(minus,B,-1),trace(minus,B,-1)+a*wb)
    point(30,pb)
    mn,tol = take(30,1)
    ranges(p,mn-tol,6,'p minimum')
    need(witness(p,B,S,mn+tol,1),'p minimum witness')
    major,_ = take(31,0)
    need(inner(p,p)*(1-b)<(major-ERR)**2 and major>dec('2.43'),'absolute integral p')
    point(32,-inner(w,p)-inner(w,r.corr(p,p,B,S)))
    point(33,inner(w,ddphi))
    point(34,wb*beta)
    need(len(used)==sum(map(len,rows)),'unexamined decimal')
    print(f'REFERENCE VALUES OK rows={len(rows)} entries={len(used)} elapsed={time.monotonic()-start:.2f} s')


if __name__ == '__main__':
    try:
        main()
    except (ValueError,TypeError,ArithmeticError,OSError) as exc:
        sys.exit('REFERENCE VALUES FAIL '+str(exc))
