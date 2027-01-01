#!/usr/bin/env python3
"""Second derivation of the response bounds in Appendices B and I.
Run after reference.py and propagation.py. Parts on moving and fixed
intervals are treated separately. Only rational operations decide inequalities.
"""
import json
from pathlib import Path
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as r
from reference import P,Q,S,bound,dec,need,ranges,deriv,say,refine,corr
from propagation import coefficients


def mirror(f):
    return [(-u,-l,q(P([0,-1]))) for l,u,q in reversed(f)]


def candidate(h):
    j = json.loads((r.DATA.parents[1]/'ref2/Ytilde.json').read_text('ascii'))
    nodes = [S*dec(x) for x in j['P']]
    need(nodes == [s[0] for s in h]+[S] and j['n']==28 and len(j['coef'])==13,'Y nodes')
    out = []
    for l,u,c in zip(nodes,nodes[1:],j['coef']):
        need(len(c)==28,'Y degree')
        t,x = P([1]),P([0,1])
        a,z = t,x
        value = dec(c[0])*a+dec(c[1])*z
        for coef in c[2:]:
            a,z = z,2*x*z-a
            value += dec(coef)*z
        out.append((l,u,value(P([(-u-l)/(u-l),2/(u-l)]))))
    return out


def polynomials(a,b,h,w,p):
    B,X = int(S*b),6*S//5
    W = w+[t for t in coefficients() if t[0]<X]
    # The reflected support required in W*p ends at x-y <= 6/5-b.
    WP = corr(mirror(W)+W,p,B,X)
    R = [(l,u,y+z) for l,u,(y,z) in refine(B,X,W,WP)]
    Y = candidate(h)
    A = corr(mirror(Y)+Y,h,B,S)
    res = [(l,u,a*f+g-z) for l,u,(f,g,z) in refine(B,S,Y,A,R)]
    er = [r.cheb(f) for f in (res,deriv(res),deriv(deriv(res)))]
    print('response residuals <=',*(say(x) for x in er),flush=True)
    for k,(x,t) in enumerate(zip(er,('2.58e-30','3.884e-27','1.70e-23'))):
        bound(x,t,'response residual order '+str(k))
    # Two Volterra steps. The new piece can never enter its own defining integral.
    for left,right in ((S,S+B),(S+B,X)):
        need(right-left<=B,'Volterra step too long')
        F = corr(mirror(Y),h,left,right)
        Y += [(l,u,(f-g)*(1/a)) for l,u,(f,g) in refine(left,right,R,F)]
    for f,t in ((Y,6),(deriv(Y),40),(deriv(deriv(Y)),160),(deriv(deriv(p)),100)):
        ranges(f,-t,t,'response or direction range '+str(t))
    for f,t,knots in ((p,1500,[B,S-B]),(Y,100000,[B,2*B,S-2*B,S-B,S+B])):
        ranges(deriv(deriv(deriv(f))),-t,t,'third derivative '+str(t))
        nodes = [u for u,_,_ in f]+[f[-1][1]]
        need(all(c in nodes for c in knots) and all(10**20*(v-u)>S for u,v in zip(nodes,nodes[1:])),
             'strip spacing')
    need(r.variation(Y)<dec('7e-31'),'Y jump sum')
    need(r.variation(p)<dec('1e-42'),'p jump sum')
    print(f'Y pieces={len(Y)} jump sum <= {say(r.variation(Y))}',flush=True)
    return Y

def transfer(a):
    # Slightly relaxed inputs proved by reference.py and propagation.py.
    ea,B,eh = map(dec,('8.474e-34','1.463e-33','4.479e-33'))
    h1,h2,p0,p1 = map(dec,('5.031e-32','8.307e-31','6.016e-31','5.631e-30'))
    w0,w1,w2 = map(dec,('2.636e-29','1.345e-28','3.251e-26'))
    jh,jw,jp,jy = map(dec,('1.415e-43','1.79e-33','1e-42','7e-31'))
    H,L,W,P0 = map(dec,('1.596','3.455','1.301','5.283'))
    a0=a-ea
    need((L+3*H*P0)/a0<47 and (9+2*13*P0+H*47)/a0<400,'p derivative bounds')
    need((7+7*P0+2*W*P0+2*H*7)/a0<140,'Y derivative bound')
    lp0 = p0+P0*B
    lh1 = h1+L*B
    lp1 = p1+2*B*(47+25)
    lw1 = w1+6*B*(7+3)
    pb,wb = p0+47*B,w0+7*B
    # Second derivative of the direction, using both mixed products.
    p2 = (h2+2*(L*lp1+25*lh1)+pb*L+P0*(h1+9*B)
          +H*H*h1+2*H*eh*L+H*p1+eh*25+2*jp*L+50*jh
          +ea*100+dec('1e-32'))/a0
    bound(p2,'8.936e-29','direction second derivative')
    # W*p, then the response equation on [b,1] and both intervals up to 6/5.
    k0 = w0*dec('2.429')+W*lp0+4*B*W*P0
    rhs = w0+k0
    cost = rhs+ea*6+14*eh+200*B
    y0 = dec('4.44929')*(dec('2.58e-30')+cost)
    y1 = max(y0,(cost+dec('0.935')*y0)/a0)
    y2 = max(y1,(cost+dec('0.935')*y1)/a0)
    bound(y2,'2e-27','Y')
    print('Y errors on successive intervals <=',*(say(t) for t in (y0,y1,y2)))
    Y = dec('2e-27')
    z0 = k0+dec('0.935')*Y+14*eh+2*B*H*7
    # First derivatives of K=W*p and F=Y_even*h.
    k1 = P0*lw1+3*lp0+2*(wb*P0+W*(p0+47*B))+2*jw*P0
    f1 = 2*H*Y+2*B*L*7+6*lh1+6*eh+6*jh
    z1 = k1+f1
    Y1 = (w1+z1+dec('3.884e-27')+ea*40)/a0
    bound(Y1,'3e-26','Y prime')
    # Second derivatives. Take the other derivative on the other factor,
    # including both traces and both sets of jumps.
    Y1 = dec('3e-26')
    k2 = (47*lw1+3*lp1 + 2*(wb*47+W*(p1+4000*B))
          +pb*7+P0*(w1+1000*B)+H**2*w1+2*H*eh*3+2*jw*25+3*jp)
    f2 = (2*H*Y1+L*12*B*(140+40)+40*lh1+40*eh
          +2*((Y+140*B)*L+6*(h1+9*B))+2*jy*L+40*jh)
    z2 = k2+f2
    Y2 = (w2+z2+dec('1.70e-23')+ea*160)/a0
    # Check every allowance separately, including the sharper targets of Appendix I.
    for x,t,k in ((z0,'2.714e-25',0),(z1,'7.310e-25',1),(z2,'4.969e-24',2)):
        bound(x,t,'zeta derivative '+str(k))
    bound(Y2,'2.738e-23','Y second derivative')
    width=16*B
    bound(p2+width*(21295+1500),'8.028e-28','strip p')
    bound(Y2+width*(3008000+100000),'3.329e-23','strip Y')
    for x,t,k in ((y0,'4.20e-28',0),(y1,'7.72e-28',1),(y2,'1.30e-27',2),
                  (z0,'2.00e-27',3),(z1,'7.38e-27',4),(z2,'1.20e-25',5)):
        need(x<dec(t),'sharper transfer bound '+str(k))
    print('p second, Y second, zeta orders 0/1/2 <=',*(say(t) for t in (p2,Y2,z0,z1,z2)))

def main():
    start = time.monotonic()
    a,b,h,w,p = r.load(r.DATA)
    polynomials(a,b,h,w,p)
    transfer(a)
    print(f'RESPONSE OK elapsed={time.monotonic()-start:.2f} s')


if __name__ == '__main__':
    try:
        main()
    except (ValueError,TypeError,ArithmeticError,OSError) as exc:
        sys.exit('RESPONSE FAIL '+str(exc))
