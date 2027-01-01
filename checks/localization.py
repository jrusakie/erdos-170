#!/usr/bin/env python3
"""Check the implications between the Arb trees and printed inequalities.

The default reads the supplied replay reports. Supply --work DIR to read
regenerated outputs under DIR/tree instead. This is a check on the logical
joins, certified objectives, exact arithmetic and transcription. It does not
replace the ball verifier for the individual certificates.
"""
from argparse import ArgumentParser
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction as Q
import hashlib
import math
from pathlib import Path
import re
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'certificates/code/lib'))
from dataio import load

def need(ok,key):
    if not ok:
        raise ValueError(key)

def reject(fn,reason):
    try:
        fn()
    except ValueError as exc:
        if str(exc)==reason:
            print('REJECTED',reason)
            return
        raise
    raise ValueError('control accepted '+reason)

def rows(s,tag,n):
    before,marker,_ = s.partition(r'\label{tab:loc-'+tag+'}')
    need(marker and s.count(marker)==1,'missing or duplicate table '+tag)
    block = before.rsplit(r'\begin{tabular}',1)[1].split(r'\bottomrule')[0]
    out = []
    for line in block.splitlines():
        if re.match(r'\d+ & ',line):
            x = [Q(t) for t in re.findall(r'-?\d+(?:\.\d+)?',line)]
            need(x[0]==len(out)+1 and len(x)==n+1,'shape '+tag)
            out.append(x[1:])
    need(len(out)==12,'rows '+tag)
    return out

def chain(lines,hyp):
    # All endpoint indices represent multiples of 1/4000. The comparison
    # constants in program hypotheses, in contrast, are exact binary64.
    need(len(lines)==6,'six initial trees')
    count,proved = 0,set()
    for i,line in enumerate(lines):
        match = re.fullmatch(r'(\S+) K (\d+) nodes (\d+) leaves (.+) HYP (.+) lobes (\d+) CONCLUSION (.+) min margins (.+) OK',line)
        need(match is not None,'old tree record')
        f,k,n,leaves,req,lobes,con,end = match.groups()
        leaves,req,con,end = map(literal_eval,(leaves,req,con,end))
        need(set(req)<=proved,'unproved tree premise')
        need((int(k),int(lobes))==((12,0) if not i else (18,32)),'tree parameters')
        need(int(n)==(3027,495,821,1017,227,513)[i] and leaves['inf']==(1843,306,473,560,112,299)[i],
             'tree count')
        need(set(leaves)==set(end)==set(con)|{'inf'} and min(end.values())>1e-6,'leaf margin')
        count += sum(leaves.values())
        if not i:
            need(not req and con=={'left':(('mu',0,0.1,1.),0.5),'right':(('mu',0.9,1,1.),0.5)},'reflection')
            proved.add(('low',.1,.5))
        else:
            need(set(con)=={'ok'},'uncovered outcome')
            (kind,l,u,c),v=con['ok']
            need(kind=='mu' and (c==-1 or (c==1 and l==0)),'objective sign')
            proved.add(('low',u,v) if c==1 else ('up',l,u,-v))
    need(count==3881 and set(hyp)<=proved and len(set(hyp))==4,'stage 6 premises')
    return count

def cuts(parts):
    need(len(parts)==16,'stage 8 pieces')
    edges = parts[0]['ed']
    need(len(edges)==17 and all(l<r for l,r in zip(edges,edges[1:])),'stage 8 cut order')
    for i,d in enumerate(parts):
        need(d['ed']==edges,'stage 8 common partition')
        need((d['st'] is None)==(i>=6),'stage 8 survivors')

def check_stats(group,count):
    st = [row for d in group for row in d['stats']]
    need(len(st)==count and all(math.isfinite(x['v']) and Q(float(x['v']))>Q(float(x['val'])) for x in st),
         'certificate margins '+str(count))

def traverse(records):
    children = defaultdict(list)
    for k,d in records.items():
        children[d['parent']].append(k)
    todo,visited,leaves = [f'chain_16_{i}' for i in range(6)],set(),[]
    while todo:
        k = todo.pop()
        need(k not in visited,'duplicate node')
        visited.add(k)
        ch=children.get(k,[])
        if k in records and records[k]['st'] is None:
            need(not ch,'dead subtree')
        elif not ch:
            leaves.append(k)
        else:
            parts = [records[v]['cut'] for v in ch]
            need(all(a is not None and a[:2]==parts[0][:2] for a in parts)
                 and sorted(a[2] for a in parts)==list(range(len(parts[0][1])-1)),'refinement coverage')
            need(all(a<b for a,b in zip(parts[0][1],parts[0][1][1:])),'refinement arc order')
            todo.extend(ch)
    need(set(records)<=visited and len(leaves)==12,'twelve leaves')
    return sorted(leaves)

def arc_inputs(data,records):
    """Bound intermediate representatives used in intersections, not just final arcs."""
    fin=data/'l1fin'
    old=fin/'bak_K40'
    files=[old/'chain_root.npz']+[old/f'chain_16_{i}.npz' for i in range(16)]
    files += [fin/'deep80'/(k+'.npz') for k in sorted(records)]
    need(len(files)==45,'arc files')
    steps,directions=0,0
    def small(v):
        need(all(abs(float(x)) < 100 for x in v),'input angle')
    alive=load(data/'l1audit/st_engine.npz')['alive']
    for lo,hi in alive:
        small(lo)
        small(hi)
    for p in files:
        d=load(p)
        if d.get('cut') is not None:
            small(d['cut'][1])
        if 'ed' in d:
            small(d['ed'])
        for e in d['log']:
            if e[0]=='root':
                small(e[2])
                small(e[3])
            if e[0]!='step':
                continue
            steps+=1
            small(e[3])
            small(e[4])
            for obj,*_ in e[2]:
                if obj[0]=='tr':
                    x,y=map(float,obj[2:])
                    need(1e-100<max(abs(x),abs(y))<1e100,'direction length')
                    directions+=1
        del d
    need(0<steps<100000 and 0<directions<100000,'arc operations')
    print(f'Arc inputs OK {len(files)} files, {steps} steps, {directions} directions')

def replay(data,controls):
    old,fin = data/'l1audit',data/'l1fin'
    lines=(old/'log_old.txt').read_text('ascii').splitlines()
    eng=load(old/'st_engine.npz')
    hyp=eng['know'][:4]
    first = chain(lines,hyp)
    need(len(eng['alive'])==125 and len(eng['know'])==20,'stage 6 result')
    root=load(old/'st_root.npz')
    parts=[load(old/f'st_piece_{i}.npz') for i in range(16)]
    cuts(parts)
    for i,d in enumerate(parts):
        need(d['sha']==hashlib.sha256((fin/'bak_K40'/f'chain_16_{i}.npz').read_bytes()).hexdigest(),'stage 8 source')
    check_stats([eng,root]+parts,22711-first)
    sub=fin/'arb80'
    records={p.stem[3:]:load(p) for p in sub.glob('st_*.npz')}
    for k,d in records.items():
        need(d['sha']==hashlib.sha256((fin/'deep80'/(k+'.npz')).read_bytes()).hexdigest(),'stage 9 source')
    arc_inputs(data,records)
    leaves=traverse(records)
    check_stats(records.values(),32019)
    final={p.stem[4:]:load(p) for p in sub.glob('fin_*.npz')}
    need(sorted(final)==leaves,'final files')
    check_stats(final.values(),2832)
    if controls:
        reject(lambda: chain(lines[:1]+lines[2:3]+lines[1:2]+lines[3:],hyp),'unproved tree premise')
        altered = [dict(x) for x in parts]
        altered[1]['ed']=list(parts[1]['ed'])
        altered[1]['ed'][1]=math.nextafter(altered[1]['ed'][1],math.inf)
        reject(lambda: cuts(altered),'stage 8 common partition')
        reject(lambda: traverse({k:d for k,d in records.items() if k!=leaves[-1]}),'refinement coverage')
    table=load(fin/'table_K80.npz')
    names=table['leaves']
    need([Path(n).stem for n in names]==leaves,'leaf order')
    end=None
    for name,l in zip(names,leaves):
        s=records[l]['st']
        lo,hi=map(Q,s['arc'][14])
        need(lo<hi and (end is None or lo==end),'twelve adjacent arcs')
        end=hi
        need(abs(Q(s['xis'][14])-Q(15,2)*Q(5059129290065581,2**50)) < Q('1.4e-15'),'frequency 15')
        U={tuple(x['cl']):Q(float(x['v'])) for x in final[l]['stats']}
        C={k:Q(float(v[name])) for k,v in table['claims'].items() if name in v}
        need(len(U)==len(final[l]['stats']) and set(C)==set(U) and all(C[k]<=U[k] for k in C),
             'ball bounds dominate all table inputs')
        yield lo,hi,C

def index(x):
    # The verifier's endpoint convention specifies grid indices exactly.
    j=round(4000*Q(float(x)))
    need(0<=j<=4000 and abs(4000*Q(float(x))-j)<Q('1e-9'),'grid')
    return Q(j,4000)

def bound(actual,allowed,key):
    need(len(actual)==len(allowed),key+' columns')
    for j,(x,y) in enumerate(zip(actual,allowed),1):
        need(x<=y,f'{key} column {j} needs {float(x):.13g} not {float(y):.13g}')

LEAN = ROOT/'lean/Ruler170'

def lean_row(k, raw, coeff, A, windows, g20, waste):
    """Check all the numerical premises of Leaf.Holds and Common.

    raw follows the order of Leaf in Intervals.lean. The upper and lower
    step certificates include the exact binary64 factors. The prescribed
    centre, unlike the inequalities, has to agree exactly.
    """
    schema = (LEAN/'Intervals.lean').read_text('utf-8')
    fields = schema.split('structure Leaf where\n')[1].split('namespace Leaf')[0].split()
    order = 'low pos sq fst f30 g16 g18 top l18 l20 u18 u20 u22'.split()
    need(fields==[w for x in order for w in (x,':','ℝ')], 'Lean leaf fields')
    factors = re.findall(r'^def c[₁₂₃] : ℝ := (\d+) / (\d+)$', schema, re.M)
    need(coeff==[Q(int(n),int(d)) for n,d in factors], 'Lean step factors')
    text = (LEAN/'LocalRows.lean').read_text('utf-8')
    leaves = re.findall(r'^def leaf(\d+) : Leaf :=\s*⟨([-., \n0-9]+)⟩$', text,re.M)
    need([int(t[0]) for t in leaves]==list(range(1,13)), 'Lean leaf numbering')
    r = list(map(Q,leaves[k-1][1].split(',')))
    need(len(r)==len(raw)==len(order), 'Lean leaf entries')
    for j,(x,y) in enumerate(zip(r,raw)):
        ok = x==y if j==1 else x<=y if j in (0,8,9) else y<=x
        need(ok, f'Lean leaf {k} field {order[j]}')
    a, _, _, m1, _, g, g18 = raw[:7]
    e, d, z = waste
    need(e<=2*r[0]*Q('.00059053') and d<=2*r[0]*Q('.00024125'),f'Lean leaf {k} slack')
    bound([A,m1]+[x/a for x in windows[:6]]+[g,g18,g20]+windows[6:]+[e,d,z],
          list(map(Q,('.63028717','.004616','.109788','.050249','.029782','.019933',
                      '.014121','.010457','.004008','.004031','.007665','.002731',
                      '.001507','.000956','.000679','.000645','.000735','.000301','.000095'))),
          f'Lean common {k}')
    return r

def verify(k,item,box,inputs,close,derived,*,controls=False):
    lo,hi,C=item
    prefix='box '+str(k)
    need(box[0]+Q('4e-6')<lo<hi<box[1]-Q('4e-6'),prefix+' arc')
    center=box[2]
    m=Q('1.5610178219')  # upper bound on the mass from M alone
    need(m*m>Q('2.43677664'),'mass')
    W=[(c[0],index(c[1]),index(c[2]),c[3],v) for c,v in C.items() if c[0] in ('mu','sb')]
    def upper(l,r,kind='mu'):
        # l,r are in units of .001
        return min(-v for tag,x,y,sgn,v in W if tag==kind and sgn==-1 and x<=Q(l,1000) and y>=Q(r,1000))
    a=max(v for tag,x,y,sgn,v in W if tag=='mu' and sgn==1 and x==0 and y<=Q(1,20))
    A=upper(0,50)
    need(Q('0.621922')<=a<=A<=Q('0.630288'),prefix+' D1')
    need(a-Q('0.62660077362')>=Q('-0.0046781') and A-Q('0.62660077360')<=Q('0.0036864'),prefix+' D1 alpha')
    quad=[(Q(float(c[3])),Q(float(c[4])),Q(float(c[5])),v,index(c[2]))
          for c,v in C.items() if c[0]=='p2' and index(c[1])==0 and index(c[2])>=Q(1,20)]
    # For -x^2 + c1*x + c0, add the maximum possible *positive*
    # difference from -(x-centre)^2 over the entire certified interval.
    # This includes the linear coefficient and the rounding of the printed centre.
    m2=min(-v + m*max(0,c0+center**2+max(0,(c1-2*center)*r))
           for c0,c1,c2,v,r in quad if c2==-1)
    m1=min(-v for c0,c1,c2,v,_ in quad if (c0,c1,c2)==(0,-1,0))
    V,mean=m2/a,m1/a
    g,g18,g20=(upper(50,j) for j in (160,180,200))
    e,d,z=(upper(j,1000,'sb') for j in (160,200,400))
    bound([-a,A,V*10**5,mean*1000,g*1000,g18*1000,e*10000,d*10000],[-box[3]]+box[4:],prefix+' principal')
    windows=[upper(j,160) for j in (15,20,25,30,35,40,60,80,100,120,140)]
    bound([m2*10**6,m1*1000]+[v*1000 for v in windows]+[g20*1000,z*10**5],inputs,prefix+' inputs')
    coeff=list(map(float,('1.1007549319579923','1.1944809842385218','1.2796089798632337')))
    top=upper(0,160)
    c,lower,higher=[],[],[]
    for x,coef in zip((.18,.2,.22),coeff):
        obj=((0,x,1.),(0,.16,-coef))
        c.append(Q(coef))
        lower.append(C['steps',obj,1.])
        higher.append(-C['steps',obj,-1.])
    need(c[0]<c[1]<c[2] and all(x<=y for x,y in zip(lower,higher)),prefix+' coefficients')
    bound([top]+[v*1000 for i in range(3) for v in (-lower[i],higher[i])],
          [close[0]]+[x if i%2==0 else -x for i,x in enumerate(close) if i],prefix+' joint bounds')
    # Only use the two windows and the single base interval stated in Appendix C.
    b=Q('0.1601971606')
    need(center<Q('.18')-b and mean<Q('.03'),prefix+' nonzero denominators')
    p1=min(windows[0]/a,V/(Q('.18')-b-center)**2)
    p2=min(windows[4]/a,V/(Q('.2')-b-center)**2)
    d1,d2=[(c[i+1]-c[i])*top+higher[i+1]-lower[i] for i in range(2)]
    need(min(d1,d2,p1,p2,g18,g,V,mean)>0,prefix+' signs')
    first=c[0]*top+higher[0]
    cost=p1*d1+p2*d2
    gamma,total=g18+cost,first+cost
    excess,tail=e/(2*a),d/(2*a)
    factor=g/(Q('.03')-mean)**2
    absolute=windows[3]*g/a
    bound([p1,d1*1000,p2,d2*1000,gamma*1000,first,total,excess*10000,tail*10000,factor,absolute*10**5],
          derived,prefix+' derived')
    bound([V,m1,mean]+[x/a for x in windows[:6]]+[g,g18,g20]+windows[6:]+
          [e,d,z,gamma,total,excess,tail,factor,absolute],list(map(Q,(
          '1.62117e-5','.004616','.00738147','.109788','.050249','.029782','.01993229','.014121','.010457',
          '.004008','.004031','.007665','.002731','.001507','.000956','.000679','.000645',
          '.000735','.000301','.000095','.0044156486','.6328124467','5.90529e-4','2.41244e-4','5.6981','7.91126e-5'))),
          prefix+' D2-D10')
    raw=[a,center,m2,m1,windows[3],g,g18,top]+lower[:2]+higher
    r=lean_row(k,raw,c,A,windows,g20,(e,d,z))
    if controls and k==5:
        for j in (0,1,2,8,12):
            altered=list(raw)
            altered[j]=r[j]+(-1 if j in (0,8) else 1)*Q('1e-14')
            reject(lambda: lean_row(k,altered,c,A,windows,g20,(e,d,z)),
                   'Lean leaf 5 field '+{0:'low',1:'pos',2:'sq',8:'l18',12:'u22'}[j])
        reject(lambda: lean_row(k,raw,[*c[:2],c[2]+Q('1e-20')],A,windows,g20,(e,d,z)),
               'Lean step factors')
    return total

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path)
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    start=time.monotonic()
    data=(args.work/'tree' if args.work else ROOT/'certificates')/'data'
    paper=ROOT/'paper/sections'
    body=(paper/'04-localization.tex').read_text('ascii')
    app=(paper/'C-localization.tex').read_text('ascii')
    tables=[rows(body,'boxes',11),rows(app,'inputs',15),rows(app,'closeness',7),rows(app,'derived',11)]
    boxes=list(replay(data,args.controls))
    print('Ball replay joins OK (6 trees, 16 pieces, 12 leaves, 22711 + 32019 + 2832 certificates)')
    totals=[verify(i+1,t,*data,controls=args.controls) for i,(t,data) in enumerate(zip(boxes,zip(*tables)))]
    need(len(totals)==12 and totals.index(max(totals))==4,'maximum at box 5')
    if args.controls:
        b,inputs,c,d=[t[4] for t in tables]
        d=list(d)
        d[6]=Q('.63281244')
        reject(lambda: verify(5,boxes[4],b,inputs,c,d),'box 5 derived column 7 needs %.13g not 0.63281244'%float(totals[4]))
    print('LEAN LEAVES OK, 12 rows and 3 exact step factors')
    print('D1-D10 OK, a1+gamma <= 0.6328124467, reserve vs 81/128 >= 5.33e-8')
    need(Q(81,128)-max(totals)>=Q('5.33e-8'),'reserve')
    print(f'LOCALIZATION OK elapsed={time.monotonic()-start:.2f} s')

if __name__=='__main__':
    try:
        main()
    except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,OSError) as exc:
        sys.exit('LOCALIZATION FAIL '+str(exc))
