#!/usr/bin/env python3
"""Prove the localization bounds from the input multipliers alone.

No stored outcome, floating-point optimization, BLAS product or vendor
trigonometric routine is used. See Appendix C for the dual inequalities.
"""
import argparse
from collections import Counter
import copy
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from flint import arb, ctx
from bernstein_dual import (Minima, System, Fourier, GRID, index, need,
                            real, pos, down, up)
import localization as tables
from localization import ROOT, load

FIN=ROOT/"certificates/data/l1fin"
TREES=FIN/"bak_K40"
DEEP=FIN/"deep80"
BASE=("stage1_K12","p_test1","p_test4","q1","q2","q3")
J=14
COUNTS=Counter()


def cut(edges, size):
    z=list(map(float,edges))
    need(len(z)==size+1 and all(math.isfinite(x) for x in z)
         and all(x<y for x,y in zip(z,z[1:])), "incomplete partition")
    return z


class Windows:
    """Every bound has the strong endpoint convention of Lemma C."""
    def __init__(self):
        self.items={}

    def add(self,obj,value):
        k,l,r,s=obj
        l,r=index(l),index(r)
        need(k in ("mu","sb") and s in (-1,1) and l<r, "window objective")
        if s==1:
            # At 1 there is no right trace. Never turn a lower bound
            # for the entire mass into one that omits an atom at 1.
            if k!="mu" or l!=0 or r==GRID:
                return
            tag="low"
        else:
            tag="up" if k=="mu" else "sup"
        key=tag,l,r
        self.items[key]=max(self.items.get(key,-math.inf),float(value))

    def implies(self,q):
        k=q[0]
        if k=="lobe":
            return self.implies(("low",q[2],q[1]))
        if k=="low":
            r=index(q[1])
            return any(a=="low" and j<=r and v>=float(q[2]) for (a,i,j),v in self.items.items())
        if k in ("up","sup"):
            l,r=map(index,q[1:3])
            return any(a==k and i<=l and j>=r and v>=-float(q[3]) for (a,i,j),v in self.items.items())
        need(k=="cone","bad hypothesis")
        e,l,r=map(index,q[2:5])
        need(q[1] in (0,1) and 0<e and l<r and r+e<=GRID, "cone ranges")
        # v = -B, with sigma([1-e-r,1]) <= B. Multiply by 2*GRID.
        return any(a=="sup" and i<=GRID-e-r and j==GRID and
                   pos(q[5])*(2*(e+r-l)-GRID*real(v))<=2*e
                   for (a,i,j),v in self.items.items())

    def check(self,previous):
        for p in previous:
            if not self.implies(p):
                raise ValueError("unproved premise "+str(p))


def orientation(t):
    need(Q(t)==Q(5059129290065581,2**51),"orientation frequency")


def initial(sys0):
    """Stages 0--5. Test the coverage and all leaves before adding a fact."""
    known=Windows()
    goals=[dict(left=(("mu",0,.1,1),.5),right=(("mu",.9,1,1),.5)),
           dict(ok=(("mu",0,.1,1),.55)),dict(ok=(("mu",0,.1,1),.58)),
           dict(ok=(("mu",0,.08,1),.55)),dict(ok=(("mu",0,.1,-1),-.655)),
           dict(ok=(("mu",.1,.16,-1),-.06))]
    for stage,name in enumerate(BASE):
        raw=load(TREES/(name+".npz"))
        T=Fourier(sys0,raw["xis"])
        hints=[]
        if stage in (1,2):
            A=(.5,.55)[stage-1]
            hints=[("low",.1,A)]+[("lobe",A,.1,h/20,z/20)
                  for h in (4,2) for z in range(20,h+1,-1)]
        if stage>=3:
            hints=raw["meta"]["ineqs"]
        known.check(hints)
        tree=raw["nodes"] if stage==0 else raw["r"]["nodes"]
        # The tiny difference between machine pi and pi is covered by
        # the 2^-40 enlargement in evaluate. Reflection at the first
        # stage lets us take a nonpositive argument of c_1.
        hi=[math.pi]*T.n
        if stage==0:
            orientation(T.x[0])
            hi[0]=0
        need(list(tree[0]["lo"])==[-math.pi]*T.n and list(tree[0]["hi"])==hi,
             "initial full angles")
        stack=[0]
        seen=set()
        count=Counter()
        margin=math.inf
        while stack:
            i=stack.pop()
            need(i not in seen and 0<=i<len(tree),"bad tree")
            seen.add(i)
            row=tree[i]
            lo,hi=row["lo"],row["hi"]
            need(len(lo)==len(hi)==T.n and all(x<=y for x,y in zip(lo,hi)), "tree ranges")
            tag=row["kind"]
            if tag=="split":
                j,ch=row["j"],row["ch"]
                endpoints=cut(row["ed"],len(ch))
                need(0<=j<T.n and ch and endpoints[0]<=lo[j] and endpoints[-1]>=hi[j],"split range")
                for k,child in enumerate(ch):
                    q=tree[child]
                    need(all(q["lo"][t]<=(endpoints[k] if t==j else lo[t])
                             and q["hi"][t]>=(endpoints[k+1] if t==j else hi[t])
                             for t in range(T.n)),"initial child")
                    stack.append(child)
                continue
            obj,val=(None,sys0.S) if tag=="inf" else goals[stage][tag]
            b=T.evaluate(lo,hi,T.nl,T.nh,raw["corner"],hints,row["mult"],obj)
            need(b>val,"tree certificate "+name+"/"+str(i))
            margin=min(margin,down(b-val))
            count[tag]+=1
        need(len(seen)==len(tree) and set(count)==set(goals[stage])|{"inf"},"tree outcomes")
        # At stage 0 the conclusion may first hold on the right, in
        # which case we reflect again before passing to stage 1.
        known.add(*goals[stage]["left" if stage==0 else "ok"])
        COUNTS["initial"]+=sum(count.values())
        print("Tree",stage,dict(count),"margin %.8g"%margin,flush=True)
    need(COUNTS["initial"]==3881,"tree totals")
    return known


def split_range(x,edges,k):
    lo,hi=x
    l=edges[k] if k else min(lo,edges[0])
    h=edges[k+1] if k<len(edges)-2 else max(hi,edges[-1])
    return l,h


def engine(sys0,known):
    """Stage 6 retains exactly those boxes not ruled out."""
    record=load(TREES/"run1.npz")
    T=Fourier(sys0,record["xis"])
    p=up(arb.pi())
    alive={0:([-p]*T.n,[p]*T.n)}
    used={0}
    claims=0
    for event in record["log"]:
        tag=event[0]
        if tag=="hyp0":
            known.check(event[1])
        elif tag=="split":
            _,i,j,raw,ids=event
            need(0<=j<T.n and len(ids)>0,"branch index")
            lo,hi=alive.pop(i)
            edges=cut(raw,len(ids))
            for k,ident in enumerate(ids):
                need(ident not in used,"repeated child")
                used.add(ident)
                a,b=lo[:],hi[:]
                a[j],b[j]=split_range((lo[j],hi[j]),edges,k)
                alive[ident]=(a,b)
        elif tag=="inf":
            _,i,hints,t=event
            known.check(hints)
            b=T.evaluate(*alive.pop(i),T.nl,T.nh,record["corner"],hints,t,None)
            need(b>sys0.S,"excluded node")
            COUNTS["engine"]+=1
        else:
            need(tag=="claim","stage 6 operation")
            _,obj,val,hints,multipliers=event
            known.check(hints)
            need(alive and set(multipliers)==set(alive),"all live boxes")
            for i,(l,h) in alive.items():
                b=T.evaluate(l,h,T.nl,T.nh,record["corner"],hints,multipliers[i],obj)
                need(b>=real(val),"simultaneous claim")
                COUNTS["engine"]+=1
            known.add(obj,val)
            claims+=1
    need(len(alive)==125 and claims==16,"stage 6 outcome")
    print("Stage 6 OK",len(alive),"boxes,",claims,"common bounds,",COUNTS["engine"],"certificates",flush=True)
    return T,list(alive.values())

def translate(pair,target):
    """Shift by an arbitrary integer turn. Rounding the chosen integer is harmless."""
    a,b=pair
    k=round((target-(a+b)/2)/math.tau)
    if not k:
        return pair
    shift=2*k*arb.pi()
    return down(real(a)+shift),up(real(b)+shift)


def intersect(old,theta,D):
    """None is the full circle. An empty tuple means the empty intersection."""
    if old is None:
        return down(theta-D),up(theta+D)
    a,b=old
    tau=2*arb.pi()
    first=math.floor(down((real(a)-theta-D)/tau))
    last=math.ceil(up((real(b)-theta+D)/tau))
    need(0<=last-first<=32,"arc translate count")
    result=[]
    for k in range(first,last+1):
        m=theta+k*tau
        l=max(a,down(m-D))
        r=min(b,up(m+D))
        if l<=r:
            result.append((l,r))
    if not result:
        return ()
    return min(l for l,r in result),max(r for l,r in result)


def project(old,obj,lower,nl,nh):
    """lower <= X Re c + Y Im c, nl <= abs(c)^2 <= nh."""
    x,y=map(real,obj[2:4])
    length=(x*x+y*y).sqrt()
    need(length>0 and 0<=nl<=nh,"projection inputs")
    d=nh if lower>0 else nl
    if d==0:
        return () if lower>0 else old
    bound=down(real(lower)/(length*real(d).sqrt()))
    if bound>1:
        return ()
    if bound<=-1:
        return old
    return intersect(old,arb.atan2(y,x),arb(bound).acos())


class Box:
    def __init__(self,T,live,hints,known):
        self.T=T
        self.win=known
        self.nl,self.nh=list(T.nl),list(T.nh)
        self.arcs=[]
        need(hints[0]=="root" and tuple(hints[1])==T.x, "initial frequencies")
        self.win.check(hints[6])
        for j in range(T.n):
            # The logged box selects an angular origin only. Include a
            # representative for every surviving node, even across a seam.
            ref=(float(hints[2][j])+float(hints[3][j]))/2
            boxes=[translate((a[j],b[j]),ref) for a,b in live]
            l,h=min(x[0] for x in boxes),max(x[1] for x in boxes)
            self.arcs.append(None if h-l>=math.tau else (l,h))

    def branch(self,j,edges,k):
        need(0<=j<self.T.n and 0<=k<len(edges)-1 and self.arcs[j] is not None, "cut axis")
        nxt=copy.copy(self)
        nxt.arcs=self.arcs[:]
        nxt.nl,nxt.nh=self.nl[:],self.nh[:]
        nxt.win=copy.deepcopy(self.win)
        x=translate(self.arcs[j],(edges[0]+edges[-1])/2)
        nxt.arcs[j]=split_range(x,edges,k)
        return nxt

    def angles(self):
        p=up(arb.pi())
        return tuple(zip(*[a if a is not None else (-p,p) for a in self.arcs]))

    def grow(self,x):
        j=self.T.n
        need(tuple(x[:j])==self.T.x and len(x)>j,"frequency extension")
        self.T=Fourier(self.T.sys,x)
        self.arcs.extend([None]*(len(x)-j))
        self.nl.extend(self.T.nl[j:])
        self.nh.extend(self.T.nh[j:])

    def step(self,event,ends):
        if event[0]=="grow":
            self.grow(event[1])
            return True
        T=self.T
        need(event[0] in ("dead","step"),"unproved deletion")
        hints=event[1]
        self.win.check(hints)
        args=(*self.angles(),self.nl,self.nh,ends,hints)
        if event[0]=="dead":
            need(T.evaluate(*args,event[3],None)>T.sys.S,"claimed dead node")
            COUNTS["contractions"]+=1
            return False
        nl,nh,arc=self.nl[:],self.nh[:],self.arcs[:]
        # Derive fresh bounds, ignoring all claimed objective values.
        for obj,_,witness in event[2]:
            beta=T.evaluate(*args,witness,obj)
            COUNTS["contractions"]+=1
            if obj[0] in ("mu","sb"):
                self.win.add(obj,down(beta))
                continue
            j=T.x.index(float(obj[1]))
            if obj[0]=="N":
                need(obj[2] in (-1,1),"squared modulus sign")
                if obj[2]==1:
                    nl[j]=max(nl[j],down(T.k[j]+beta))
                else:
                    nh[j]=min(nh[j],up(T.k[j]-beta))
                if nl[j]>nh[j]:
                    return False
            else:
                need(obj[0]=="tr","contraction type")
                arc[j]=project(arc[j],obj,down(beta),self.nl[j],self.nh[j])
                if arc[j]==():
                    return False
        # The dual variables were chosen for particular secants and arc
        # centres. A smaller sector may give a weaker dual certificate with
        # those same multipliers. Include the suggested box by taking a
        # HULL, never by intersecting with it or using it as a premise.
        for j in range(T.n):
            lo,hi=float(event[3][j]),float(event[4][j])
            if arc[j] is not None and hi-lo < math.tau-1e-11:
                a,b=translate(arc[j],(lo+hi)/2)
                arc[j]=(min(lo,a),max(hi,b))
            nl[j]=max(0.,min(nl[j],float(event[5][j])))
            nh[j]=max(nh[j],float(event[6][j]))
        self.arcs,self.nl,self.nh=arc,nl,nh
        self.win.check(event[7])
        return True

    def run(self,d,name):
        for i,event in enumerate(d["log"]):
            if i==0 and event[0]=="root":
                need(tuple(event[1])==self.T.x,"piece frequencies")
                self.win.check(event[6])
                continue
            try:
                if not self.step(event,d["corner"]):
                    return None
            except ValueError as err:
                raise ValueError(f"{name}, event {i}, {err}") from err
        return self

    def final(self,d):
        rows={}
        arcs=self.angles()
        for obj,_,witness,hints in d["claims"]:
            self.win.check(hints)
            b=self.T.evaluate(*arcs,self.nl,self.nh,d["corner"],hints,witness,obj)
            need(obj not in rows,"duplicate final objective")
            rows[obj]=Q(down(b))
        need(len(rows)==236,"final objective count")
        need(self.arcs[J] is not None,"last sector")
        COUNTS["final"]+=len(rows)
        return *map(Q,self.arcs[J]),rows


def root_box(T,live,known):
    d=load(TREES/"chain_root.npz")
    box=Box(T,live,d["log"][0],known)
    need(box.run(d,"root") is box,"stage 7 outcome")
    print("Root OK",COUNTS["contractions"],"contractions",flush=True)
    return box


def partition(root):
    edges=None
    for i in range(16):
        d=load(TREES/f"chain_16_{i}.npz")
        z=cut(d["ed"],16)
        if edges is None:
            edges=z
        need(z==edges and d["q"]==i and d["n"]==16,"stage 8 common partition")
        name=f"chain_16_{i}"
        box=root.branch(J,edges,i).run(d,name)
        need((box is not None)==(i<6),"stage 8 survival "+name)
        if box is not None:
            yield name,box
    print("Shared partition OK, 16 pieces and 6 survivors",flush=True)


def refine(states):
    # Derive the entire partition internally. Each active parent may
    # either split exhaustively or yield a final leaf.
    pending={p.stem for p in DEEP.glob("*.npz")}
    need(len(pending)==28,"refinement file count")
    cuts={}
    for k in sorted(pending):
        d=load(DEEP/(k+".npz"))
        parent=Path(d["parent"]).stem
        cuts.setdefault(parent,[]).append((k,d["cut"]))
    leaves={}
    stack=list(states)
    while stack:
        parent,state=stack.pop()
        if parent not in cuts:
            leaves[parent]=state
            continue
        nodes=cuts[parent]
        axis,raw,_=nodes[0][1]
        edges=cut(raw,len(nodes))
        need(sorted(q[2] for k,q in nodes)==list(range(len(nodes))) and
             all(q[0]==axis and list(q[1])==edges for k,q in nodes),"refinement coverage")
        for k,(_,_,i) in nodes:
            pending.remove(k)
            child=state.branch(axis,edges,i)
            child=child.run(load(DEEP/(k+".npz")),k)
            if child is not None:
                stack.append((k,child))
        print("Parent",parent,"checked, remaining",len(pending),flush=True)
    need(not pending and len(leaves)==12,"reached all leaves")
    return leaves


def finish(leaves, controls):
    files=sorted(p.stem for p in (DEEP/"fin").glob("*.npz"))
    need(files==sorted(leaves),"uncovered final leaf")
    path=ROOT/"paper/sections"
    chapter=(path/"04-localization.tex").read_text("ascii")
    appendix=(path/"C-localization.tex").read_text("ascii")
    rows=[tables.rows(chapter,"boxes",11),tables.rows(appendix,"inputs",15),
          tables.rows(appendix,"closeness",7),tables.rows(appendix,"derived",11)]
    total=[]
    for i,(name,limits) in enumerate(zip(files,zip(*rows),strict=True)):
        box=leaves[name]
        need(abs(Q(box.T.x[J])-Q(15,2)*Q(5059129290065581,2**50)) < Q("1.4e-15"),
             "sector frequency")
        need(real(box.T.nl[J])>arb(".59")**2, "nonzero sector")
        need((arb("1.4e-15")*box.T.sys.m1/(2*arb(".59"))).asin() < arb("2e-15"),
             "sector displacement")
        item=box.final(load(DEEP/"fin"/(name+".npz")))
        upper=tables.verify(i+1,item,*limits,controls=controls)
        total.append(upper)
        print(f"Leaf {name}, 236 objectives, total upper bound {float(upper):.13g}",flush=True)
        if controls and i==4:
            lo,hi,bounds=item
            wrong={k:(Q(0) if k[0]=="mu" and k[3]==1 else v) for k,v in bounds.items()}
            tables.reject(lambda: tables.verify(i+1,(lo,hi,wrong),*limits),"box 5 D1")
    reserve=Q(81,128)-max(total)
    need(COUNTS["final"]==2832 and reserve>=Q("5.33e-8"),"D1-D10")
    print("LEAN LEAVES OK, 12 rows and 3 exact step factors")
    print("All four tables and D1-D10 OK, reserve %.12g"%float(reserve))


def budget(t,u,v,chi,B):
    need(0<t<=1 and 0<=u<v<=1-t and B>=0 and chi>0 and
         chi*(t+v-u+B/2)==t,"exact cone budget")


def probe_bound(data):
    # Unique probe labels suffice. Multipliers and budgets are not
    # arguments of the test functions. Tests may coincide across families.
    widths={Q(t) for t in data["ends"]}
    windows=set()
    bells=set()
    roofs=set()
    for cone in data["cones"]:
        t,u,v=map(Q,(cone["t"],cone["u"],cone["v"]))
        widths.add(t)
        windows.update(((u,v),(1-v,1-u),(1-t-v,Q(1))))
    for arch in data["arches"]:
        a,g,z=map(Q,(arch["a"],arch["g"],arch["z"]))
        need(2*g*Q(arch["w_over_pi"])==1,"arch period")
        widths.add(a)
        bells.add((g,z))
        roofs.add((g,z,a))
    # Readout has at most 4+21+12 functions. No extra probe for the mass.
    f=len(data["tones"])
    labels=tuple(map(len,(widths,windows,bells,roofs)))
    n=37+3*f+2*len(widths)+len(windows)+len(bells)+len(roofs)
    print("Probe counts",f,"frequencies and",labels,"widths, windows, bells, roofs",n,"tests")
    return n+1


def schedule(system):
    """Serialize a single Schedule. Interpret w_over_pi as a multiple of pi."""
    grid=lambda i: Q(i,GRID)
    data=dict(tones=[str(Q(f)) for f in sorted(system.tones)],
              ends=[str(grid(e)) for e in sorted(system.ends)],cones=[],arches=[])
    need(str(Q(5059129290065581,2**51)) in data["tones"],"missing first frequency")
    for e,l,r,k in sorted(system.cones):
        t,u,v=map(grid,(e,l,r))
        chi=Q(k)
        B=2*(t/chi-(t+v-u))
        budget(t,u,v,chi,B)
        data["cones"].append(dict(t=str(t),u=str(u),v=str(v),chi=str(chi),B=str(B)))
    for dl,h,z,A in sorted(system.arches):
        data["arches"].append(dict(w_over_pi=str(Q(GRID,2*h)),g=str(grid(h)),
                                   a=str(grid(dl)),z=str(grid(z)),A=str(Q(A))))
    f,e,c,l=map(len,(data["tones"],data["ends"],data["cones"],data["arches"]))
    bound=probe_bound(data)
    need(bound<=1062,"schedule size")
    buf=(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")
    print("SCHEDULE OK",f,"tones",e,"ends",c,"cones",l,"arches",
          "atoms per measure at most",bound,"SHA-256",hashlib.sha256(buf).hexdigest())
    return buf


def tests(core,system):
    core.sample()
    tables.reject(lambda: orientation(math.nextafter(5059129290065581/2**51,0.)),
                  "orientation frequency")
    budget(Q(1,10),Q(1,5),Q(3,10),Q(2,5),Q(1,10))
    tables.reject(lambda: budget(Q(1,10),Q(1,5),Q(3,10),Q(2,5),Q(1,10)+Q(1,10**18)),
                  "exact cone budget")
    # Independent seam test. Both signs of pi represent the same phase.
    result=intersect((3.0,3.3),-arb.pi(),arb(".012"))
    need(result and real(result[0])<arb.pi()-arb(".012") and
         arb.pi()+arb(".012")<real(result[1]), "seam interval")
    need(intersect((-1.,1.),arb.pi(),arb(".5"))==(),"disjoint arc")
    need(project((-.1,.1),("tr",0,1,0),-.1,0.,1.)==(-.1,.1),"zero magnitude")
    need(project(None,("tr",0,1,0),.1,0.,0.)==(),"positive with zero magnitude")
    tables.reject(lambda: pos(-1e-80), "nonnegative finite multiplier")
    tables.reject(lambda: cut([0,.1,.1],2), "incomplete partition")
    tables.reject(lambda: index(.00001), "endpoint index")
    tables.reject(lambda: system.arch(.5,400,200,600),"arch support")
    empty=Windows()
    empty.add(("mu",0,1,1.),.58)
    need(not empty.implies(("low",1,.58)),"closed endpoint cannot prove an open lower bound")
    lob=("lobe",.58,.1,.2,.4)
    tables.reject(lambda: empty.check([lob]),"unproved premise "+str(lob))
    empty.add(("mu",0,.1,1.),.58)
    empty.check([lob])
    cone=("cone",0,.1,.2,.3,.75)
    empty.add(("sb",.6,1,-1.),-.1)
    need(empty.implies(cone[:-1]+(.39,)),"positive cone test")
    tables.reject(lambda: empty.check([cone]),"unproved premise "+str(cone))


def full(program,replay,controls,first):
    COUNTS.clear()
    core=Minima(program,replay)
    try:
        system=System(core)
        need(abs(arb(math.pi)-arb.pi())<arb(2)**-40,"initial pi enlargement")
        if controls or first:
            tests(core,system)
        if first:
            core.report()
            return None
        known=initial(system)
        T,live=engine(system,known)
        root=root_box(T,live,known)
        leaves=refine(partition(root))
        finish(leaves,controls)
        need(COUNTS==Counter(initial=3881,engine=3162,contractions=47687,final=2832),
             "complete coverage count")
        print("Counts",dict(COUNTS),"total",sum(COUNTS.values()),
              "integer kernel calls",core.count,"basis columns",core.rows)
        core.report()
        return schedule(system)
    finally:
        core.close()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls",action="store_true")
    parser.add_argument("--schedule",type=Path,metavar="NEW.json",
                        help="also export the exact finite schedule, without overwriting")
    parser.add_argument("--first",action="store_true",help="test both integer programs and exit")
    args=parser.parse_args()
    need(not args.first or args.schedule is None,"sample has no schedule")
    if args.schedule is not None:
        need(not args.schedule.exists(),"existing schedule output")
    ctx.prec=106
    start=time.monotonic()
    source=Path(__file__).with_name("bernstein_min.c")
    check=source.with_name("bernstein_verify.c")
    for item in (source,check):
        print(item.name,"SHA-256",hashlib.sha256(item.read_bytes()).hexdigest(),flush=True)
    with tempfile.TemporaryDirectory(prefix="bernstein170-") as tmp:
        exe=Path(tmp)/"minimum"
        subprocess.run(["cc","-std=c11","-O3","-Wall","-Wextra","-Werror",
                        str(source),"-o",str(exe)],check=True)
        verifier=Path(tmp)/"verify"
        subprocess.run(["cc","-std=c11","-O2","-Wall","-Wextra","-Werror",
                        str(check),"-o",str(verifier)],check=True)
        buf=full(exe,verifier,args.controls,args.first)
    if args.first:
        print("FIRST TEST OK, localization not checked")
        return
    if args.schedule is not None:
        with args.schedule.open("xb") as file:
            file.write(buf)
    print("BERNSTEIN LOCALIZATION OK elapsed=%.2f s"%(time.monotonic()-start))


if __name__=="__main__":
    main()
