#!/usr/bin/env python3
"""Endpoint proof of Section 8(b), using printed inequalities and arithmetic
on integers alone. Inputs are TeX tables and five strip caps. No JSON, no
floating endpoints, no data from the earlier interval evaluation.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parents[1] / 'paper' / 'sections'
TH = Q('.95')
CUT = Q('.05')
V0 = Q('1.63e-5')
NAMES = ('A','B','C','G43','G80c')
CAPS = ('1.888e-6','8.395e-7','2.627e-7','2.027e-8','5.187e-10')
VLEG = [V0, Q('1.122e-5'), Q('6.51e-6'), Q('1.5e-6'), Q('4.49e-7'), TH*(Q('.055')/358)**2]
C = Q('.556406')
C0 = Q('.6303')*Q('.8833')


def check(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def root(x):
    k = isqrt((x.numerator<<160)//x.denominator)
    u = Q(k+1, 1<<80)
    check(x>=0 and u*u>x,'root')
    return u


def evaluate(V,s1,s2,s3,s4,tK,tE,M,loss):
    # All inputs are upper bounds. M denotes M_eff^2. The loss is already
    # the whole contribution 0.556406 L/V.
    t2,t3,t4 = s2+2,s3+6*s1+2*CUT,s4+12*s2*V+2*CUT**2
    r = Q('.0158')-Q('2.533769')*V
    check(s2>=1 and r>0 and V>0 and min(s1,s3,s4,tK,tE,M,loss)>=0,'domain')
    v = root(V)
    w = root(v)
    nl = Q('13.629989')*v+Q('.239747')*w
    nA = Q('125.303391')*v+Q('48.789102')*w
    nD = Q('22.746924')
    h = M/(4*r)
    d1 = 2*h*nl*nA
    d2 = h*(V*nA**2+2*v*nl*nD)
    d3 = 2*h*v*nA*nD
    d4 = h*nD**2
    b = Q('2.342193')*tK+d1
    # Upper bounds on -c_1.
    up = (Q('25.663279')+Q('2.283874')*t2+Q('.024668')*t3+Q('2.337008')*s3+
          Q('6.398829')*s4+b)
    um = (-Q('10.353323')-Q('.741141')*t2+Q('.661556')*t3+Q('3.681019')*s2+
          Q('.161071')*s3+Q('.441020')*s4+b+Q('6.200548')*tE)
    u = Q('.006212')
    a = Q('.004679')
    base = Q('58.839909')*s2-Q('.824952')*t2
    correction = Q('23.978665')*t2-Q('12.853570')*s2
    check(base > u*correction > 0,'coefficient in c2+')
    both = Q('2.301765')-base*V-d2
    cp = both-u*u*d4-Q('1.646292')*s3*V-u*max(0,Q('12.750071')-correction*V+d3)
    cm = both-a*a*d4-a*max(0,-Q('12.750070')+Q('15.573540')*root(t2*V)+
                            (Q('91.196635')*t2+Q('29.017704')*s2)*V+d3)
    check(cp>=Q('1.594') and cm>=Q('1.885'),'quadratic reserve')
    terms = (Q('2.1528')-Q('22.6')*(s2*V+CUT**2/6)-Q('.155368001')*(s2+Q('2.7')*s4),
             -Q('.035017')*t3-Q('.095877')*t4-Q('.112552')*tK,
             -loss, -h*nl**2, -V*max(max(0,up)**2/(4*cp),max(0,um)**2/(4*cm)))
    return sum(terms),cp,cm,terms


def pair(V,p2,s4,M,loss):
    s2 = p2/TH
    b = Q('.1601971605')
    tK = s4*V/((b-Q('.11'))**2*(b-Q('.1'))**4)
    tE = 27*s4/(512*Q('.042642202')**3)
    return evaluate(V,root(s2*V),s2,root(s2*s4),s4,tK,tE,M,loss)


def leg(V,g,k):
    d,p2,c4,m,s1,s3,tK,tE = g
    z = root(V/TH)
    return evaluate(V,d*s1*z,p2/TH,d**3*s3*z/TH,c4*V,tK,tE,m*m,C*Q(CAPS[k])/V)


def table(file,label,size,n):
    t = (PAPER/file).read_text().split(r'\label{'+label+'}')[0].rsplit(r'\midrule',1)[1]
    def parse(v):
        return Q(re.sub(r'\\cdot10\^\{([+-]?\d+)\}',r'e\1',v.strip().strip('$')))
    rows = []
    for line in t.splitlines():
        if '&' not in line:
            continue
        row = line.removesuffix(r'\\').split('&')
        check(len(row)==size,'row '+label)
        rows.append([s.strip() if i==0 and s.strip() in NAMES else parse(s)
                     for i,s in enumerate(row)])
    check(len(rows)==n,'rows '+label)
    return rows


def show(x,n=8):
    k = x*10**n
    t = k.numerator//k.denominator
    return ('-' if t<0 else '')+str(abs(t)//10**n)+'.'+str(abs(t)%10**n).zfill(n)


def core(l,e,g):
    check(len(l)==5 and len(g)==len(e)==26 and e[0][1]==358,'profile partition')
    ends = [row[1] for row in e]+[Q(41002)]
    check(all(0<x<y for x,y in zip(ends,ends[1:])) and VLEG[-1]==TH*(Q('.055')/ends[0])**2 and
          all(y<x for x,y in zip(VLEG,VLEG[1:])) and ends[-1]>=20000,'profile partition')
    cases = []
    summary = []
    for i,(name,*gg) in enumerate(l):
        check(name==NAMES[i],'order of columns')
        low,high = VLEG[i+1],VLEG[i]
        a,b = leg(low,gg,i),leg(high,gg,i)
        check(min(a[0],b[0])>=Q('.30611'),'Legendre endpoint')
        cases.extend([a,b])
        summary.append((name,'lower' if a[0]<b[0] else 'upper',min(a,b)))
    for i,(d,_,p2,c4,m,_,target) in enumerate(g):
        check(e[i][0]==i+1 and e[i][1]==d,'two-component profile')
        V = TH*(Q('.055')/d)**2
        k = pair(V,p2,c4*V,m,e[i][-1]*C/C0)
        check(k[0]>=max(target,Q('.21382')),'mixture endpoint')
        cases.append(k)
    for begin,end in ((0,1),(1,4),(4,26)):
        name = f'{ends[begin]}' if begin+1==end else f'{ends[begin]}--{ends[end-1]}'
        value,where = min((cases[10+j],j) for j in range(begin,end))
        summary.append((name,'$V_{'+str(where+1)+'}$',value))
    uni = pair(TH*(Q('.055')/20000)**2,Q('11.544913'),Q('3.8e-5'),Q('1.1158'),Q('7.46e-6')*C/C0)
    check(uni[0]>=Q('.250501'),'uniform endpoint')
    cases.append(uni)
    summary.append(('uniform','upper',uni))
    return summary,cases


def render(summary):
    lines=[]
    for name,pos,row in summary:
        entries = [name,pos]+['$'+show(t,5)+'$' for t in row[3]]+['$'+show(row[0],6)+'$']
        lines.append(' & '.join(entries)+r'\\')
    return '\n'.join(lines)


def controls(l,e,g):
    def reject(k,v,s):
        try:
            a,b,c = [[row[:] for row in block] for block in (l,e,g)]
            k(a,b,c,v)
            core(a,b,c)
        except ArithmeticError as err:
            check(str(err)==s,'wrong control reason '+str(err))
        else:
            raise ArithmeticError('accepted '+s)
        print('REJECT',s)
    reject(lambda a,b,c,v:b[0].__setitem__(1,v),357,'profile partition')
    reject(lambda a,b,c,v:a[0].__setitem__(4,v),Q('1.1'),'quadratic reserve')
    reject(lambda a,b,c,v:a[0].__setitem__(7,v),Q('.3'),'Legendre endpoint')
    reject(lambda a,b,c,v:b[0].__setitem__(-1,v),Q('.06'),'mixture endpoint')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table',action='store_true',help='show the endpoint table only')
    parser.add_argument('--controls',action='store_true')
    opt = parser.parse_args()
    l = table('G-cluster.tex','tab:cluster-legendre',9,5)
    e = table('E-kernels.tex','tab:kernels-two',8,26)
    g = table('G-cluster.tex','tab:cluster-two',7,26)
    summary,cases=core(l,e,g)
    if opt.table:
        print(render(summary))
        return
    section = (PAPER/'08-cluster.tex').read_text()
    check(render(summary) in section,'printed endpoint table')
    strip = (PAPER/'E-kernels.tex').read_text().split(r'\label{cert:kernels-legendre-leakage}')[1]
    nums = re.findall(r'(\d+\.\d+)\\cdot10\^\{(-?\d+)\}',strip.split(r'\certfield{Arithmetic}')[0])
    check([Q(x+'e'+n) for x,n in nums]==list(map(Q,CAPS)),'strip constants')
    if opt.controls:
        controls(l,e,g)
    print('c2',show(min(row[1] for row in cases)),show(min(row[2] for row in cases)))
    print('beta',*[show(min(y[0] for y in group)) for group in (cases[:10],cases[10:36],cases[-1:])])
    print('CLUSTER OK 37 endpoints 26 fixed mixtures 5 Legendre profiles 1 uniform family')


if __name__=='__main__':
    main()
