#!/usr/bin/env python3
"""A shorter Lean build for the first seven digits of the earlier series.

This checks the old digit problem separately. For the proof of the integral
characterization, run the full project following REPRODUCIBILITY.md.
"""
from pathlib import Path
from collections import Counter
import argparse, concurrent.futures as cf, graphlib, os, shutil, subprocess as sp, sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import edition as ed
from edition import ROOT, SPEC, require, sha

FIRST = 'Ruler170.FastSigns'
AXIOMS = "'Ruler170.Balanced.seven' depends on axioms: [propext, Classical.choice, Quot.sound]"
ENDS = ('Hundred','Expansion','Centre','FastSigns','Availability','Limit','FinitePairs','Rate')
NOTATION = 'FormalConjecturesForMathlib.Computability.TuringMachine.Notation'
def closure(plan):
    src=plan['sources']
    remaining=['Ruler170.'+n for n in ENDS]
    selected=set()
    while remaining:
        n=remaining.pop()
        if n not in selected:
            selected.add(n)
            remaining.extend(src[n]['own'])
    require(len(selected)==394,'reader module closure')
    names=[n for n in plan['order'] if n in selected]
    return {n:src[n]['own'] for n in names}
def srcfile(n):
    return n.replace('.','/')+'.lean'
def previous(root=None):
    info=ed.read(SPEC/'previous-digits.json')
    require(info['commit']=='c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac' and
            info['paths']=='Short170/Short170','historical reference')
    markers={'Algorithm.lean':(b'namespace Ruler170',b'end Ruler170'),
             'Arithmetic.lean':(b'namespace Ruler170.Arithmetic',b'theorem bit_eq')}
    require(set(markers)==info['files'].keys(),'historical definitions')
    import hashlib
    for name,(start,end) in markers.items():
        rec=info['files'][name]
        buf=(ROOT/'lean/Ruler170'/name).read_bytes()
        block=buf[buf.index(start):buf.index(end)]
        require(hashlib.sha256(block).hexdigest()==rec['section'],('changed definitions',name))
        if root is not None:
            f=root/info['paths']/name
            require(sha(f)==rec['full_file'],('earlier source',name))
            lines=f.read_bytes().splitlines(keepends=True)
            require(b''.join(lines[rec['from_line']-1:rec['to_line']])==block,('old and new definitions',name))
    print('DEFINITIONS OK',info['commit'],'original files compared' if root is not None else 'recorded digests')
def checked_inputs():
    plan,src,_=ed.spec()
    graph=closure(plan)
    hashes={srcfile(n):src[srcfile(n)] for n in graph}
    for path,h in hashes.items():
        f=ROOT/'lean'/path
        require(f.resolve()==f and sha(f)==h,('source hash',path))
    require(sha(ROOT/'lean/upstream/170.lean.txt')==plan['statement'],'original question')
    print('READER SOURCES OK',len(graph),ed.digest(sorted(hashes.items())),flush=True)
    return graph,hashes
def check_statement(t,proj,env,log):
    # This is a separate statement of the expected result. The checker has to
    # elaborate a term of this exact type using the compiled theorem.
    numerators=[2,3,6,12,25,50,100,200]
    signs=[-1,0,0,1,0,0,0]
    require([b-2*a for a,b in zip(numerators,numerators[1:])]==signs,'signed-digit convention')
    def confirms(deltas,accept,name):
        terms=[f'Ruler170.Arithmetic.{key} {i} = {k}' for key,row in [('u',numerators),('delta',deltas)]
               for i,k in enumerate(row)]
        text=('module\nimport '+FIRST+'\n\n/-! Read the seven signed digits independently from their theorem. -/\n\nexample : '+' ∧ '.join(terms)+' := by\n  exact Ruler170.Balanced.seven\n'
              '#print axioms Ruler170.Balanced.seven\n')
        (log/(name+'.input')).write_text(text,encoding='utf-8')
        p=sp.run([t/'bin/lean','-DautoImplicit=false','--stdin'],input=text.encode(),env=env,cwd=proj,capture_output=True)
        (log/(name+'.out')).write_bytes(p.stdout)
        (log/(name+'.err')).write_bytes(p.stderr)
        out=p.stdout.decode()
        require(not p.stderr and out.strip().endswith(AXIOMS),('unexpected statement output',name))
        if accept:
            require(p.returncode==0 and out.strip()==AXIOMS,name)
        else:
            require(p.returncode==1 and out.count('error:')==1 and 'Type mismatch' in out and
                    'Ruler170.Balanced.seven' in out and 'Ruler170.Arithmetic.delta 0' in out,
                    'changed first sign must fail for a type mismatch')
    confirms(signs,True,'correct')
    confirms([1]+signs[1:],False,'changed-first-sign')
    print(AXIOMS)
    print('u =',', '.join(map(str,numerators)))
    print('delta =',', '.join(map(str,signs)))
    print('REJECTED changed first sign')
def compute(w,t,cache,jobs):
    graph,sources=checked_inputs()
    ed.distribution(t)
    require(not w.is_relative_to(ROOT) and not ROOT.is_relative_to(w) and not any(q in str(w) for q in ':\n\r'),'work path')
    w.mkdir(parents=True,exist_ok=False)
    for k in ('home','tmp','log','project'):(w/k).mkdir()
    if cache is None:
        cache=w/'dependencies'
        ed.fetch(cache)
    vendor=ed.unpack(t,cache,w)
    proj=w/'project'
    for k in sources:
        f=proj/k
        f.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(ROOT/'lean'/k,f)
    ed.verify_tree(proj,sources)
    out=proj/'.lake/build/lib/lean'
    out.mkdir(parents=True)
    env=dict(PATH=str(t/'bin')+':/usr/bin:/bin:/usr/sbin:/sbin',HOME=str(w/'home'),TMPDIR=str(w/'tmp'),
             LEAN_SYSROOT=str(t),LEAN_PATH=os.pathsep.join(map(str,[out,t/'lib/lean',w/'vendor'])),
             LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1',LANG='en_US.UTF-8')
    expected=ed.read(SPEC/'objects.json.gz')
    diagnostics=ed.read(SPEC/'warnings.json')
    def execute(label,args):
        q=sp.run(args,cwd=proj,env=env,stdin=sp.DEVNULL,capture_output=True)
        (w/'log'/(label+'.log')).write_bytes(q.stdout)
        (w/'log'/(label+'.err')).write_bytes(q.stderr)
        text=q.stdout.decode()
        require(q.returncode==0 and not q.stderr and
                not any(k in text for k in ('sorryAx','error:','PANIC','[fatal]','uses `sorry`','Lean.ofReduceBool','Lean.ofReduceNat')),label)
        return text
    def compile_one(n):
        file=Path(srcfile(n))
        obj=out/file.with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        args=['-Dpp.unicode.fun=true'] if n==NOTATION else []
        text=execute(n,[t/'bin/lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',*args,
                        '-o',obj.relative_to(proj),file])
        warnings=Counter(l for l in text.splitlines() if 'warning:' in l)
        require(warnings==Counter(l for key,l,_ in diagnostics if key==n+'.log'),('diagnostics',n))
        for key,digest in expected[n].items():
            require(sha(obj.parent/key)==digest,('object',n,key))
        if n==FIRST:require(text.strip()==AXIOMS,'seven-digit axiom report')
    sorter=graphlib.TopologicalSorter(graph)
    sorter.prepare()
    completed=0
    pending={}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            for n in sorted(sorter.get_ready()):
                pending[pool.submit(compile_one,n)]=n
            require(pending,'dependency order')
            done,_=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
            for future in done:
                future.result()
                sorter.done(pending.pop(future))
                completed+=1
                if completed%50==0:print('Compiled',completed,'of',len(graph),flush=True)
    require(completed==len(graph),'build count')
    objects={str(Path(srcfile(n)).parent/k):v for n in graph for k,v in expected[n].items()}
    digest=ed.verify_tree(out,objects)
    require(len(objects)==1970,'object count')
    print('READER BUILD OK',completed,len(objects),digest,flush=True)
    for k in sources:require(sha(proj/k)==sources[k],('input changed',k))
    replay=execute('ordinary',[t/'bin/leanchecker','-v',FIRST])
    require(replay=='replaying '+FIRST+'\n','ordinary check of the top module')
    print('ORDINARY REPLAY OK',FIRST)
    check_statement(t,proj,env,w/'log')
    print('FIRST SEVEN PASS')
    ed.write(w/'seven.json',dict(inputs=ed.digest(sorted(sources.items())),modules=completed,
              root=FIRST,objects=digest,vendor=vendor,axioms=AXIOMS,ordinary=replay))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',action='store_true',help='check only the file hashes of the selected project modules')
    parser.add_argument('--previous',type=Path,help='optional path to an extraction of the earlier Git tree')
    parser.add_argument('--toolchain',type=Path)
    parser.add_argument('--work',type=Path)
    parser.add_argument('--cache',type=Path,help='directory of pre-fetched dependency archives')
    parser.add_argument('--jobs',type=int,default=min(os.cpu_count() or 1,4))
    a=parser.parse_args()
    require(sys.version_info>=(3,12) and __debug__ and 1<=a.jobs<=256,'Python and worker settings')
    previous(a.previous)
    if a.inputs:
        require(not (a.work or a.toolchain or a.cache),'input mode takes no paths')
        checked_inputs()
    else:
        require(a.toolchain and a.work,'supply --toolchain and --work')
        compute(a.work.resolve(),a.toolchain.resolve(),a.cache.resolve() if a.cache else None,a.jobs)
if __name__=='__main__':main()
