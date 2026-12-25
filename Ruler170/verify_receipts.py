#!/usr/bin/env python3
"""Verify the integrity and internal agreement of the retained evidence.

This is a quick offline inspection. It does not check proofs. For real proof
reconstruction use verify.py, verify_profiles.py and verify_dual.py in separate work folders.
"""
import argparse, hashlib, re, subprocess, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode=True
home=Path(__file__).resolve().parent
receipts=home/'evidence'
def need(ok,msg):
    if not ok: raise ValueError(msg)
def read(p): return p.read_text(encoding='utf-8')
def sha(b): return hashlib.sha256(b).hexdigest()
def pairs(s):
    out={}
    for line in s.splitlines():
        item=re.fullmatch(r'([0-9a-f]{64})  (.+)',line)
        need(item,'bad checksum row')
        h,k=item.groups()
        need(k not in out and not Path(k).is_absolute() and '..' not in Path(k).parts,
             'unsafe or duplicate entry '+k)
        out[k]=h
    need(out,'empty checksum file')
    return out
def manifest():
    recorded=pairs(read(home/'SHA256SUMS'))
    entries=list(home.rglob('*'))
    need(not any(p.is_symlink() for p in entries),'links are not part of this release')
    actual={p.relative_to(home).as_posix():p for p in entries if p.is_file() and p!=home/'SHA256SUMS'}
    need(recorded.keys()==actual.keys(),'release inventory difference '+str(recorded.keys()^actual.keys()))
    for name,p in actual.items():
        need(sha(p.read_bytes())==recorded[name],'changed file '+name)
    print('MANIFEST PASS',len(recorded),'files')
def reject(fn,*args):
    try: fn(*args)
    except ValueError: return
    raise ValueError('negative control accepted')
def spec(work,edition):
    import external, native_audit, verify_profiles, verify_dual
    pretty=list(external.printNames)
    source=home/'checks'
    if edition!='424':
        source=work/edition
        native_audit.generate(source)
        if edition in ('profiles','dual'):
            try:
                (verify_profiles if edition=='profiles' else verify_dual).branch(source)
                heads=list(external.printNames)
            finally: external.printNames[:]=pretty
            pretty=heads
    return source,pretty
def receipt(work,edition,expected):
    import graph, external
    p=receipts/edition
    source,pretty=spec(work,edition)
    for name in ('modules.txt','roots.tsv'):
        need((p/name).read_bytes()==(source/name).read_bytes(),edition+' changed '+name)
    graph.mods=read(p/'modules.txt').splitlines()
    graph.roots[:]=[tuple(s.split('\t')) for s in read(p/'roots.tsv').splitlines()]
    log=read(p/'replay.log')
    nr,nm=len(graph.roots),len(graph.mods)
    local,n,e=graph.validate(log,0)
    need((nm,local,nr,n,e)==expected,edition+' wrong counts')
    for bad,code in [('',0),(log,1),(log.replace('REPLAYED thm Erdos170.erdos170\n',''),0),
                     (log+'PANIC\n',0),(log.replace('propext','otherAx'),0)]:
        reject(graph.validate,bad,code)
    run=read(p/'audit.log')
    need(f'GRAPH {n} {e} LOCAL {local} ROOTS {nr}\n' in run and
         f'NANODA PASS {n} {nr}\nAUDIT DRIVER PASS\n' in run and
         f"['AUDIT PASS {nr} {local} {n}']" in run and 'END replay exit 0 ' in run and
         'GRAPH PASS\n' in run and
         run.rstrip().endswith('PROFILE CHECK PASS' if edition=='profiles'
                            else 'DUAL CHECK PASS' if edition=='dual'
                            else 'CHECK PASS '+edition+' Nanoda'),edition+' incomplete audit')
    for item in ('empty','exit','missing','spurious','postulate'):
        need('LOG rejected '+item+'\n' in run,'missing log control '+item)
    for name in ('local.txt','axioms.tsv','roots-axioms.tsv'):
        need('SHA256 '+name+' '+sha((p/name).read_bytes())+'\n' in run,'no hash for '+name)
    locals_=read(p/'local.txt').splitlines()
    rows=[s.split('\t') for s in read(p/'axioms.tsv').splitlines()]
    axioms=dict(rows)
    need(len(axioms)==len(rows)==len(locals_)==local and set(axioms)==set(locals_),'local mismatch')
    for name,value in axioms.items():
        need(value=='-' or set(value.split(','))<=graph.allowed,'axiom at '+name)
    wanted=[name+'\t'+kind+'\t'+axioms[name] for kind,name in graph.roots]
    need(read(p/'roots-axioms.tsv').splitlines()==wanted,'root axioms')
    for name,error in [('taint','disallowed postulate Audit170.untrusted'),
                       ('missing','missing declaration Erdos170.erdos170.intentionallyMissing')]:
        need('END '+name+' exit 1 ' in run and read(p/name/(name+'.log')).strip()==
             'uncaught exception: '+error,edition+' '+name)
    nd=p/'independent'
    for tag,count,headers in [('main',n,pretty),('positive',394 if edition=='424' else 518,external.initial)]:
        txt=read(nd/(tag+'.pp'))
        external.validate_headers(txt,headers)
        for bad in ['',txt+txt,txt.replace(headers[0],'NotTheSameName',1),
                    txt[txt.index('\n')+1:]]:
            reject(external.validate_headers,bad,headers)
        success=f'Checked {count} declarations with no errors'
        need(read(nd/(tag+'.log')).strip()==success and tag+' exit 0 ' in run and
             success in run,'missing checker output '+tag)
    for tag in ('wrongtype','wrongproof'):
        need('assertion failed: self.def_eq(u, v)' in read(nd/(tag+'.log')) and
             'CONTROL Ruler170.Example.packedRight '+tag+' ' in run and
             re.search('^'+tag+r' exit [1-9][0-9]* ',run,re.M),'missing rejection '+tag)
    print('RECORDS PASS',edition,nm,'modules,',nr,'roots,',n,'declarations,',e,'references')
def check_reference(work):
    import port
    d=receipts/'436'
    p=d/'reference'
    result=read(d/'compare.log')
    t=work/'bridge'
    cmd=[sys.executable,'-B',str(home/'checks/upstream.py'),str(t)]
    out=subprocess.run(cmd,capture_output=True,check=True,timeout=60)
    need(out.stdout==(p/'bridge.log').read_bytes() and not out.stderr,'source comparison')
    for name in ('OfficialCheck.lean','AlteredCheck.lean'):
        need((p/(name+'.txt')).read_bytes()==(t/name).read_bytes(),'changed comparison '+name)
    need((t/'FormalConjectures/ErdosProblems/170.lean').read_bytes()==
         (home/'upstream/170.lean.txt').read_bytes(),'upstream source drift')
    actual=port.patch(port.FC,port.convert(port.FC,port.complete()))
    need(actual==read(d/'170.lean.txt'),'solved file drift')
    need(pairs(read(d/'assembly.sha256'))['solution/src/FormalConjectures/ErdosProblems/170.lean']
         ==sha(actual.encode()),'solved source digest')
    need(read(p/'170.log').count('declaration uses ')==3 and read(p/'OfficialCheck.log').count('sorryAx')==4,
         'wrong external controls')
    need(result.count('BRIDGE UpstreamCheck.')==8 and
         result.rstrip().endswith('COMPARISON PASS 8 identities 4 external controls 4 changes'),
         'reference receipts')
    for test in ('domain','edge','squared','subsequence'):
        need('BRIDGE rejected '+test+'_mutation\n' in result,'mutation '+test)
    print('REFERENCE RECORDS PASS, including generated source and four mutations')
def locations(sources=None):
    import recover
    pages=read(receipts/'listing-pages.tsv').splitlines()[1:]
    files=dict(s.split('\t') for s in pages)
    need(len(pages)==50 and files.keys()==recover.expected().keys() and
         all(27<=int(k)<=164 for k in files.values()),'listing page index')
    loc=read(receipts/'locations.tsv').splitlines()[1:]
    expected=[]
    for ed in ('424','436','profiles','dual'):
        expected.extend(ed+'\t'+r for r in read(receipts/ed/'roots-axioms.tsv').splitlines())
    need([s.rsplit('\t',3)[0] for s in loc]==expected,'source index roots')
    if sources is not None:
        for s in loc:
            ed,n,kind,ax,path,num,short=s.split('\t')
            lines=sources[path].splitlines()
            need(0<int(num)<=len(lines) and (n==short or n.endswith('.'+short)) and
                 re.search(r'(?:^| )(?:theorem|lemma|def|abbrev|structure|inductive)\s+'+
                           re.escape(short)+r'(?=[\s:({\[]|$)',lines[int(num)-1]),'bad location for '+n)
        print('LOCATIONS PASS',len(loc),'declaration lines')
def check_sources(work,src):
    import verify, recover, port, verify_profiles as v
    tree=work/'source'
    recover.materialize(src.resolve(strict=True),tree)
    sources={}
    def compare(ed,items):
        sources.update({ed+'/'+k:s for k,s in items.items()})
        want={k:h for k,h in pairs(read(receipts/ed/'assembly.sha256')).items() if k.endswith('.lean')}
        got={k:sha(s.encode()) for k,s in items.items()}
        need(got==want,ed+' source mismatch '+str(set(got.items())^set(want.items())))
        print('REGENERATED',ed,len(got),'source files, byte-identical to the build inventory')
    compare('424',{'project/'+k:t for k,t in verify.math_inputs('424',tree).items()})
    out=work/'solution'
    port.generate(tree,out)
    compare('436',{f.relative_to(work).as_posix():read(f) for f in (out/'src').rglob('*.lean')})
    results={}
    for name in v.sources():
        path=v.src/(name+'.lean')
        if not path.is_file():path=path.with_suffix('.lean.in')
        results['src/Profiles/'+name+'.lean']=v.extend.splice(name,read(path),out/'src')
    need(results['src/Profiles/IndependentDigits.lean']==read(receipts/'profiles/IndependentDigits.lean.txt'),
         'arithmetic specialization')
    compare('profiles',results)
    compare('dual',{'src/Capacity.lean':read(home/'dual/Capacity.lean')})
    locations(sources)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,help='also regenerate every source from this listings tree or PDF')
    a=parser.parse_args()
    manifest()
    import verify_profiles, verify_dual
    verify_dual.controls()
    need('DUAL BUILD PASS' in read(receipts/'dual/build.log') and
         read(receipts/'dual/Capacity.log').count('depends on axioms:')==3,'dual compilation')
    with tempfile.TemporaryDirectory(prefix='ruler170-') as w:
        work=Path(w)
        receipt(work,'424',(55,1398,143,50826,1780984))
        receipt(work,'436',(48,1242,171,57285,1988531))
        receipt(work,'profiles',(96,1827,351,59036,2094811))
        receipt(work,'dual',(49,1287,203,57367,1992595))
        check_reference(work)
        locations()
        if a.sources: check_sources(work,a.sources)
    print('RECEIPTS PASS. This is an evidence check, not a proof replay.')
if __name__=='__main__':main()
