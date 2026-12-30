#!/usr/bin/env python3
"""Check the seven affine envelopes in ClusterRows.lean against the input
bounds of Appendices E and G. No samples, stored cluster outputs or floats.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cluster import C, C0, TH, VLEG, CAPS, NAMES, PAPER, check, root, table

LEAN = PAPER.parents[1] / 'lean' / 'Ruler170'
PIECES = 'ABCGMNU'
B = Q('.006212')
R = Q('.015758')


def read():
    text = (LEAN/'ClusterRows.lean').read_text(encoding='utf-8')
    data = re.findall(r'^def row([A-Z]) : Row := ⟨([0-9.,]+)⟩$', text,re.M)
    check(''.join(i for i,s in data)==PIECES,'Lean strip names')
    rows = {i:tuple(map(Q,s.split(','))) for i,s in data}
    check(all(len(x)==6 and min(x)>=0 for x in rows.values()),'Lean strip columns')
    return rows


def envelope(V, m, s1, s2, s3, s4, tail, excess):
    # Upper bounds on the functionals at the upper endpoint. A favourable
    # term 0.741141*t2 in the negative branch can simply be dropped.
    check(min(m,s1,s2,s3,s4,tail,excess)>=0 and V>0,'nonnegative inputs')
    t2=s2+2
    t3=s3+6*s1+Q('.1')
    t4=s4+12*s2*V+Q('.005')
    up=(Q('25.663279')+Q('2.283874')*t2+Q('.024668')*t3+Q('2.337008')*s3+
        Q('6.398829')*s4+Q('2.342193')*tail)
    down=(-Q('10.353323')+Q('.661556')*t3+Q('3.681019')*s2+
          Q('.161071')*s3+Q('.441020')*s4+Q('2.342193')*tail+Q('6.200548')*excess)
    check(max(up,down)<=59,'signed linear penalty')
    check(Q('15.573540')*root(t2*V)+(Q('91.196635')*t2+Q('29.017704')*s2)*V
          <=Q('12.750070'),'negative-shift cubic')
    cost=(Q('2.301765')-(Q('58.839909')*s2+Q('1.646292')*s3)*V
          -B*(Q('12.750071')+Q('12.853570')*s2*V))
    check(cost>=Q('2.21'),'quadratic payment')
    net=(Q('2.1528')-Q('22.6')*(s2*V+Q('.05')**2/6)-Q('.155368001')*(s2+Q('2.7')*s4)
         -Q('.035017')*t3-Q('.095877')*t4-Q('.112552')*tail)
    u=root(V)
    w=root(u)
    x=m*Q('13.629989')*u
    y=m*Q('.239747')*w
    check(m*(Q('125.303391')*u+Q('48.789102')*w)<=Q('3.7'),'mixed coupling')
    check(m*Q('22.746924')<=Q('24.5'),'second coupling')
    # The next two slopes are used only on A,B,C. Write t=v/V.
    # Bound sqrt(t) by (1+t)/2 and t^(3/4) by (1+3t)/4.
    sm=(Q('22.6')*s2*V+Q('.155368001')*Q('2.7')*s4+Q('.035017')*(s3+6*s1)/2+
        Q('.095877')*(s4+12*s2*V))
    sj=x*x+Q('1.5')*x*y+y*y/2
    return net,sm,(x+y)**2/(4*R),sj/(4*R)


def leg(i,data):
    name,d,p2,c4,m,s1,s3,tail,excess=data
    check(name==NAMES[i],'Legendre order')
    v=VLEG[i]
    z=root(v/TH)
    return envelope(v,m,d*s1*z,p2/TH,d**3*s3*z/TH,c4*v,tail,excess)


def pair(v,p2,s4,m2):
    s2=p2/TH
    b=Q('.1601971605')
    tail=s4*v/((b-Q('.11'))**2*(b-Q('.1'))**4)
    excess=27*s4/(512*Q('.042642202')**3)
    return envelope(v,root(m2),root(s2*v),s2,root(s2*s4),s4,tail,excess)


def constant(row,env,loss):
    b,d,p,k,h,u=row
    net,_,j,_=env
    check(d==k==h==0 and b<=net,'constant payment')
    check(p>=j,'constant first coupling')
    check(u>=loss,'constant leakage')


def verify(rows,l,e,g):
    check(Q('2.533769')*VLEG[0]<=Q('.000042'),'energy reserve')
    check(Q('2.301765')-B*Q('12.750071')>=Q('2.22255') and
          Q('22.746924')<Q('22.747'),'point mass')
    for i,rec in enumerate(l):
        env=leg(i,rec)
        if i>=3:
            constant(rows['G'],env,C*Q(CAPS[i])/VLEG[i+1])
            continue
        b,d,p,k,h,u=rows[PIECES[i]]
        net,sm,j,sj=env
        V=VLEG[i]
        check(b<=net+sm and d*V>=sm,'affine payment '+PIECES[i])
        check(p>=j-sj and k*V>=sj,'affine first coupling '+PIECES[i])
        check(h>=C*Q(CAPS[i]) and u==0,'absolute leakage '+PIECES[i])
    check(g[0][0]==358 and g[1][0]==430 and g[-1][0]<41002,'mixture ends')
    for i,(d,_,p2,c4,m,_,_) in enumerate(g):
        check(e[i][0]==i+1 and e[i][1]==d and (i==0 or g[i-1][0]<d),'mixture interval')
        V=TH*(Q('.055')/d)**2
        constant(rows['N' if i else 'M'],pair(V,p2,c4*V,m),e[i][-1]*C/C0)
    V=TH*(Q('.055')/20000)**2
    constant(rows['U'],pair(V,Q('11.544913'),Q('3.8e-5'),Q('1.1158')),Q('7.46e-6')*C/C0)


def print_match(rows):
    got=table('P-cluster.tex','tab:cluster-affine',7,7)
    check([tuple(rec) for rec in got]==[(j+1,)+rows[key] for j,key in enumerate(PIECES)],
          'printed strip values')


def negative(f,why):
    try:
        f()
    except ArithmeticError as exc:
        if str(exc)==why:
            print('REJECT',why)
            return
        raise
    raise ArithmeticError('accepted '+why)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    rows=read()
    l=table('G-cluster.tex','tab:cluster-legendre',9,5)
    e=table('E-kernels.tex','tab:kernels-two',8,26)
    g=table('G-cluster.tex','tab:cluster-two',7,26)
    verify(rows,l,e,g)
    print_match(rows)
    print('AFFINE CLUSTER OK, 7 Lean rows, 5 Legendre, 26 mixtures, uniform and point mass')
    if args.controls:
        for i,col,value,reason in (
            ('A',0,'.47563','affine payment A'),('B',3,'4760','affine first coupling B'),
            ('C',4,'.000000146','absolute leakage C'),('M',5,'.04437','constant leakage'),
            ('U',2,'.00000325','constant first coupling')):
            r=list(rows[i])
            r[col]=Q(value)
            negative(lambda:verify({**rows,i:tuple(r)},l,e,g),reason)
        r=list(rows['U'])
        r[0]-=Q('1e-10')
        negative(lambda:print_match({**rows,'U':tuple(r)}),'printed strip values')
        print('AFFINE CLUSTER CONTROLS PASS')


if __name__=='__main__':
    main()
