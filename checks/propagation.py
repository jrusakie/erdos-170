#!/usr/bin/env python3
"""Check derivative and extension bounds in Appendices A and I by rational arithmetic.

Run after checks/reference.py. extension.json supplies only knots and
the dyadic coefficients of an untrusted candidate. Verify the bounds by
the truncated-power formula of checks/reference.py, without importing
the original polynomial arithmetic. See extension.py for regeneration.
"""
import json
from pathlib import Path
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import reference as r
from reference import Q,P,S,bound,dec,need,ranges,deriv,say


def coefficients():
    """Each pair [m,e] denotes the exact coefficient m * 2^e."""
    source = json.loads(r.HERE.joinpath('extension.json').read_text('ascii'))
    need(set(source)=={'knots','coefficients'},'extension fields')
    knots = [Q(t)*S for t in source['knots']]
    rows = source['coefficients']
    need(len(knots)==60 and len(rows)==59 and knots[0]==S and knots[-1]==5*S and
         all(l<u for l,u in zip(knots,knots[1:])),'extension knots')
    polynomials = []
    for l,u,row in zip(knots,knots[1:],rows):
        need(len(row)==24 and all(type(m) is int and type(e) is int and
             abs(e)<=512 and abs(m)<2**512 for m,e in row),'extension coefficients')
        f = P([Q(m)*Q(2)**e for m,e in row])
        polynomials.append(f(P([(-l-u)/(u-l),2/(u-l)])))
    return r.pieces(knots,polynomials)


def extension(a,h,w):
    ext = coefficients()
    W = w+ext
    # On [1,5], x-y >= 0. Reflect h to obtain the ordinary convolution.
    mirror = [(-u,-l,q(P([0,-1]))) for l,u,q in reversed(h)]
    integral = r.corr(mirror,W,S,5*S)
    res = [(l,u,a*f+g-1) for l,u,(f,g) in r.refine(S,5*S,ext,integral)]
    er = [r.cheb(f) for f in (res,deriv(res),deriv(deriv(res)))]
    print('extension residuals <=',*(say(x) for x in er),flush=True)
    j = r.variation(W)
    print('internal jumps on the positive side <=',say(j),flush=True)
    for f,t in ((W,'1.30'),(deriv(W),'2.93'),(deriv(deriv(W)),'13'),
                (deriv(deriv(h)),'8.8')):
        ranges(f,-dec(t),t,'piecewise range '+t)
    return er,j

def propagation(a,b,er,j):
    # All quantities in this function are exact rationals. A prior successful
    # run of reference.py proves the inputs ea,eb,eh,ew, the first two
    # residual derivative estimates, the bounds on the direction and R.
    for i,(v,t) in enumerate(zip(er,('5.43e-36','2.69e-32','6.69e-29'))):
        bound(v,t,'extension residual order '+str(i))
    bound(j,'1.79e-33','jump sum positive side')
    ea,eb,eh,ew = map(dec,('8.47303e-34','1.46225e-33','4.47864e-33','9.40798e-32'))
    jh,jw = dec('1.415e-43'),dec('1.79e-33')
    H,L,W,T,D = map(dec,('1.596','3.455','1.301','3.1918251','2.93'))
    a0 = a-ea
    need(a0>0 and 1/a0<H and b-eb>dec('0.16') and b+eb<dec('0.161'),'initial constants')
    need(1/a0*(H+H)*W<7,'first derivative in displaced strips')
    et = (eh+jh+(2*eh*T+ea*L+dec('1.4993e-40'))/a0+eb*(L+H*T/a0))/(1-eh/a0-eb*H/a0)
    need(0<et<dec('1e-27'),'total variation error')
    eph = 2*eh*dec('0.935')
    eph1 = eh*(2*T+et)
    eh1 = (eph1+ea*L+dec('1.4993e-40'))/a0
    need(dec('3.4543088')+eh1<L and dec('3.063')<L,'derivative range')
    l1 = dec('0.84')*eh1+L*eb
    eph2 = 2*L*l1+H*eh1+L*eh+4*L*jh
    eh2 = (eph2+ea*dec('8.8')+dec('1.3786e-36'))/a0
    need(dec('8.8')+eh2<9,'slope of h prime')
    def check(label,x,limits):
        for i,(v,t) in enumerate(zip(x,limits)):
            bound(v,t,label+' derivative '+str(i))
        print(label,'<=',*(say(v,6) for v in x),flush=True)
    check('h',(eh,eh1,eh2),('4.479e-33','5.031e-32','8.307e-31'))
    check('phi',(eph,eph1,eph2),('8.5e-33','2.860e-32','5.131e-31'))
    # Mismatch of the first derivative is confined to the actual displacement
    # intervals at +-b and +-(1+-b), length at most eb each.
    def B1(e):
        return 2*H*e+W*eh+2*L*eb*W+W*l1+2*W*jh
    def B2(e1):
        trace = (ew+7*eb)*L+W*(eh1+9*eb)
        return 2*H*e1+D*eh+60*L*eb+D*l1+2*trace+4*jw*L+2*D*jh
    ew1 = (B1(ew)+ea*D+dec('6.1304e-30'))/a0
    ew2 = (B2(ew1)+ea*13+dec('2.0333e-26'))/a0
    check('w',(ew,ew1,ew2),('9.408e-32','1.071e-29','3.254e-26'))
    H0,W0 = dec('1.5959125'),dec('1.2982751')
    eu = ew*(dec('0.9344171')+eh)+(dec('0.7805090')+eb*W0)*eh+eb*W0*H0
    check('U positive',(eu,B1(ew),B2(ew1)),('9.444e-32','5.725e-31','5.473e-29'))
    # At most .045 mass before .32. All remaining arguments translate into a region
    # at least two cells earlier. The two initial errors are both bounded by ew.
    need(L*dec('0.16')**2/2<dec('0.045') and dec('0.9344171')+eh<dec('0.935'),'cell masses')
    prev,e = ew,ew
    for _ in range(25):
        cost = dec('0.045')*e+dec('0.890')*prev+2*eb*H*W+(eh+ea)*W+dec('5.43e-36')
        prev,e = e,max(e,cost/a0)
    need(dec('1.30')+e<W,'inductive common range')
    e1 = max(ew1,(B1(e)+ea*D+dec('2.69e-32'))/a0)
    e2 = max(ew2,(B2(e1)+ea*13+dec('6.69e-29'))/a0)
    check('W',(e,e1,e2),('2.973e-27','2.271e-26','2.160e-25'))
    en = (a+ea+dec('0.935'))*e+eh*W+ea*W+2*eb*H*W
    check('U negative',(en,(a+ea)*e1+ea*D+B1(e),(a+ea)*e2+ea*13+B2(e1)),
          ('4.640e-27','3.545e-26','3.371e-25'))
    P0 = dec('5.2829045')
    gp = eb*P0*(dec('1.5959125')+2*T)+eb**2*P0*dec('3.063')
    ep = dec('6.51373')*(dec('2.6261e-43')+dec('3.1148e-44')+gp
                         +eh*(1+2*dec('2.4280919')+2*eb*P0)+ea*P0)
    need(P0+ep<dec('5.283'),'direction range')
    ep1 = (eh1+3*H*ep+2*L*eb*dec('5.283')+2*P0*l1+P0*eh+2*P0*jh
           +ea*dec('24.29')+dec('1e-36'))/a0
    check('p',(ep,ep1),('6.016e-31','5.631e-30'))
    need(e<dec('2.636e-29') and e1<dec('1.345e-28') and e2<dec('3.251e-26'),
         'sharper W bounds required in Appendix B')

def main():
    start = time.monotonic()
    a,b,h,w,p = r.load(r.DATA)
    er,j = extension(a,h,w)
    propagation(a,b,er,j)
    print(f'PROPAGATION OK elapsed={time.monotonic()-start:.2f} s')


if __name__ == '__main__':
    try:
        main()
    except (ValueError,TypeError,ArithmeticError,OSError) as exc:
        sys.exit('PROPAGATION FAIL '+str(exc))
