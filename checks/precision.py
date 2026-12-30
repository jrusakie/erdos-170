#!/usr/bin/env python3
"""A second 100-place check, with exact rationals only.

The untrusted input contains 75-place integers for one atom, 22 knots
and two piecewise polynomials. No dual direction, matrix, claimed value,
residual, solver transcript or arithmetical tolerance is read from it.
The global hypotheses of the printed arc are checked separately.
"""
import argparse
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import reference as r
import expansion
from reference import P, Q, need, dec, bound, say

S = 10**75
E = dec('1e-57')
BASE = HERE/'candidates/hundred.json'
M = '1.5610178211032992034381358678503554035819193116616322848211588752847767704832974733100177208633419958'
T = '2.4367766378020918359347398468983648734513196693862175510555666044646892105613646494239398369853095452'
A = '0.62660077361009238625512363220770380079579977094593'
B = '0.16019716051723549163002297770994088699587684208436'


def parse(path):
    raw = path.read_bytes()
    need(len(raw)<150000,'size')
    d = json.loads(raw.decode('ascii'))
    need((json.dumps(d,sort_keys=True,separators=(',',':'))+'\n').encode('ascii')==raw,'canonical JSON')
    need(set(d)=={'scale','a','knots','h','w'} and type(d['scale']) is int and d['scale']==75,'fields')
    knots = d['knots']
    def integer(x):
        return type(x) is int and abs(x)<20*S
    need(integer(d['a']) and len(knots)==22 and all(map(integer,knots)) and
         knots[-1]==S and all(l<t for l,t in zip(knots,knots[1:])),'knots')
    def convert(field):
        need(len(field)==21 and all(len(row)==28 and all(map(integer,row)) for row in field),'coefficients')
        return r.pieces(knots,[P([Q(z,S) for z in row])(P([Q(-l-u,u-l),Q(2,u-l)]))
                  for row,l,u in zip(field,knots,knots[1:])])
    return Q(d['a'],S),Q(knots[0],S),convert(d['h']),convert(d['w'])


def window(a,b,h,w):
    need(dec('0.160103')<=b<=dec('0.160297') and abs(a-dec('0.6266'))<=dec('0.001'),'trial axis')
    for x,z in [(a,A),(b,B)]:
        need(dec(z)+dec('1e-52')<x<dec(z)+dec('1e-50')-dec('1e-52'),'parameter prefix')
    # Both closed traces at the two interfaces of the printed model.
    l,u = 1602*S//10000,8398*S//10000
    poly = P([Q(z,1000) for z in [1110,928,-352,-149,50,9]])(P([Q(-3,2),Q(3,S)]))
    model = r.pieces([0,l,u,S],[P(),poly,P([dec('1.5959')])])
    err = [(x,y,p-q) for x,y,(p,q) in r.refine(0,S,h,model)]
    r.ranges(err,'-0.001','0.001','model')
    # The quintic is chosen at both endpoints, even if a trial knot
    # were to coincide with the right endpoint and use the right trace.
    for x in (l,u):
        bound(abs(r.value(h,x)-poly(x)),'0.001','model at interface')
    r.ranges(w,'-1.4','1.4','multiplier')
    bound(abs(r.value(h,int(S*b))),E,'boundary')
    e5 = bound(abs(1-r.inner(w,h)),E,'moment')
    print('window and endpoint OK, third residual <=',say(e5),flush=True)


def primal(a,b,h):
    start = int(S*b)
    phi = r.corr(h,h,start,S)
    y = [(l,u,a*f+g-1) for l,u,(f,g) in r.refine(start,S,h,phi)]
    e1 = bound(r.cheb(y),E,'primal residual')
    print('primal residual <=',say(e1),len(y),'pieces',flush=True)
    return y


def transpose(a,b,h,w):
    start = int(S*b)
    rev = P([0,-1])
    even = [(-u,-l,q(rev)) for l,u,q in reversed(w)] + w
    dual = r.corr(even,h,start,S)
    y = [(l,u,a*f+g-1) for l,u,(f,g) in r.refine(start,S,w,dual)]
    e3 = bound(r.cheb(y),E,'adjoint residual')
    print('adjoint residual <=',say(e3),len(y),'pieces',flush=True)


def digits(corrected):
    z = dec(M+'372')
    bound(abs(corrected-z),'1e-104','corrected mass')
    need(len(M)==len(T)==102 and len(A)==len(B)==52,'length')
    for end in (z-dec('2e-104'),z+dec('2e-104')):
        need(dec(M)<end<dec(M)+dec('1e-100') and dec(T)<end**2<dec(T)+dec('1e-100'),'digit test')
    print('100-place prefixes',M,T,flush=True)
    print('50-place prefixes',A,B,flush=True)


def verify(path,first,controls):
    # Work in units of 10^-75. This script runs in a private interpreter.
    r.S = S
    a,b,h,w = parse(path)
    window(a,b,h,w)
    r1 = primal(a,b,h)
    if first:
        print('FIRST TEST OK, transpose and conclusion unchecked')
        return
    transpose(a,b,h,w)
    raw = a+r.integral(h)
    correction = r.inner(w,r1)
    digits(raw-correction)
    expansion.certify(M,T,A,B,controls)
    if controls:
        r.reject(lambda: window(a,b,h,[(l,u,q+dec('1e-46')) for l,u,q in w]),'moment')
        r.reject(lambda: primal(a+dec('1e-47'),b,h),'primal residual')
        r.reject(lambda: transpose(a+dec('1e-47'),b,h,w),'adjoint residual')
        r.reject(lambda: digits(raw),'corrected mass')
        r.reject(lambda: digits(raw+correction),'corrected mass')
    print('PRECISION OK controls='+('5' if controls else '0'),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data',type=Path,default=BASE)
    part = parser.add_mutually_exclusive_group()
    part.add_argument('--first',action='store_true')
    part.add_argument('--controls',action='store_true')
    args = parser.parse_args()
    verify(args.data,args.first,args.controls)


if __name__ == '__main__':
    try:
        main()
    except (ValueError,TypeError,ArithmeticError,OSError) as exc:
        sys.exit('PRECISION FAIL '+str(exc))
