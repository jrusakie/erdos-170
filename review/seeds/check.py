#!/usr/bin/env python3
"""Reconstruct seed and packed lanes from the fixed rational panels."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb,lcm
from bisect import bisect_right
from flint import fmpz_mat
import argparse, hashlib, sys, json
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/'supplement')]
import seed, witness
from execute import Runner, need, sha, write_json

def record(raw):
    a,b=Q(raw['a']),Q(raw['b'])
    points=[Q(int(p),int(q)) for p,q in raw['breaks']]
    need(len(points)==14 and points[0]==b and points[-1]==1 and all(l<r for l,r in zip(points,points[1:])),'knots')
    jumps=[];last=[]
    area=Q(0);polynomials=[]
    for l,r,row in zip(points[:-1],points[1:],raw['h'],strict=True):
        c=list(map(Q,row)) if l<1-b else [1/a]
        slope=2/(r-l);offset=-(l+r)/(r-l)
        # Compare an affine binomial expansion with the Horner construction.
        poly=[slope**j*sum(c[i]*comb(i,j)*offset**(i-j) for i in range(j,len(c))) for j in range(len(c))]
        polynomials.append(c)
        area+=sum((r**(i+1)-l**(i+1))*v/(i+1) for i,v in enumerate(poly))
        n=max(len(poly),len(last))
        z=[x-y for x,y in zip(poly+[0]*(n-len(poly)),last+[0]*(n-len(last)))]
        while z and z[-1]==0:z.pop()
        den=lcm(*(q.denominator for q in z))
        jumps.append([str(l),True,str(den),[str(int(q*den)) for q in z]])
        last=poly
    jumps.append(['1',False,str(a.numerator),[str(-a.denominator)]])
    def h(t):
        if t<b or t>1:return Q(0)
        k=min(bisect_right(points,t)-1,len(points)-2)
        l,r=points[k:k+2]
        s=(2*t-l-r)/(r-l)
        out=Q(0)
        for e in reversed(polynomials[k]):out=e+out*s
        return out
    n=400;step=(1-b)/n;unit=1<<40
    def snap(x):
        k=(x*unit)//1
        need(0<=x-Q(k,unit)<=Q(1,2*10**10),'sample rounding')
        return k
    proposal=dict(denominator=unit,scalar=snap(a),matrix=json.loads((HERE/'inverse.json').read_bytes()),
           plus=[snap(step*h(2*b+i*step)) for i in range(1,2*n)],
           minus=[snap(step*h(i*step)) for i in range(n)])
    return dict(a=str(a),b=str(b),h=jumps,integrals={'areaH':{'value':str(area)}},samples={'proposal':proposal})

def matrices(d):
    n=400;s=d['denominator']
    need(s==1<<40 and d['minus'][0]==0,'entry convention')
    M=fmpz_mat(n,n,[d['minus'][max(0,j-i)]+d['plus'][j+i] for i in range(n) for j in range(n)])
    A=M+fmpz_mat(n,n,[d['scalar']*int(i==j) for i in range(n) for j in range(n)])
    W=fmpz_mat(n,n,d['matrix'])
    def norm(C):return max(sum(abs(int(e)) for e in row) for row in C.tolist())
    def check(m,a,w,cap):
        prod=m*s-w*a
        defect=Q(norm(prod),s*s);cost=Q(norm(w),s)
        need(defect<=Q(1,10**7) and cost<=cap and
            defect+n*(1+2*cap)*Q(1,10**10)<=Q(1,10**6),'matrix bound')
        return {'row_norm':str(cost),'residual':str(defect)}
    result=[check(M,A,W,Q(276899,100000)),check(M.transpose(),A.transpose(),W.transpose(),Q(163849,100000))]
    bad=fmpz_mat(W);bad[0,0]+=s//1000
    for f in [bad,W.transpose()]:
        try:check(M,A,f,Q(276899,100000))
        except ValueError as exc:need(str(exc)=='matrix bound','matrix rejection')
        else:raise ValueError('incorrect proposal accepted')
    return result

def reconstruct(project,fixed):
    need(sha(fixed)=='67fc2f91fb9c1d513a611ca17922f8104d920e2fe886c5136e57f05cd04282b8','fixed input')
    seed.SOURCE=project/'Ruler170/ExactInput.lean'
    raw=json.loads(fixed.read_bytes())
    trial=record(raw)
    expected=seed.expected(raw,trial)
    need(seed.digest(expected)==seed.DIGEST.read_bytes(),'independent seed digest')
    seed.controls(raw,trial,expected)
    result=matrices(trial['samples']['proposal'])
    witness.main()
    return expected,result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('work','project','vendor','fixed','toolchain'):
        parser.add_argument('--'+name,required=True,type=Path)
    p=parser.parse_args()
    output=p.work.resolve()
    output.mkdir(parents=True,exist_ok=False)
    expected,rows=reconstruct(p.project.resolve(),p.fixed.resolve())
    runner=Runner(p.project.resolve(),p.vendor.resolve(),p.toolchain.resolve(),output)
    f,err=runner.run('seed',[p.toolchain.resolve()/'bin/lean','-j1','-DElab.async=false','--run',HERE/'ReadSeed.lean'])
    need(err.stat().st_size==0 and f.read_bytes()==expected,'Lean readout')
    report=dict(schema='erdos-170-seed-1',lines=len(expected.splitlines()),bytes=len(expected),matrices=rows,
                sha256=sha(f),controls={'input':11,'output':5,'matrix':2},result='passed')
    write_json(output/'report.json',report)
    print('SEED PASS',json.dumps(report,sort_keys=True))
if __name__=='__main__':main()
