#!/usr/bin/env python3
"""Offline check of the unmodified package and saved local observations.

This checks consistency only. For a live build and replay follow README.md.
No network, Lean, external binary, or third-party Python library is needed.
"""
import contextlib, io, json, os, re, sys
from pathlib import Path
sys.dont_write_bytecode=True
from spec import check, read, require, sha, official, segment
import graph, external, witness

base=Path(__file__).resolve().parents[1]
here=base/'checks'
ev=base/'evidence'
audit=ev/'audit'
main='Erdos170.erdos170'

def entries(text):
    rows=text.splitlines()
    out={}
    for line in rows:
        digest,name=line.split('  ',1)
        require(re.fullmatch('[0-9a-f]{64}',digest) and name not in out and
                Path(name).as_posix()==name and not Path(name).is_absolute() and
                '..' not in Path(name).parts,'invalid manifest line')
        out[name]=digest
    return out

def integrity():
    expected=entries(read(base/'SHA256SUMS'))
    actual=set()
    for folder,dirs,files in os.walk(base):
        if Path(folder)==base:
            dirs[:]=[d for d in dirs if d not in ('.lake','.git')]
        dirs[:]=[d for d in dirs if d!='__pycache__']
        for d in dirs:
            require(not (Path(folder)/d).is_symlink(),'unexpected symlink')
        for n in files:
            p=Path(folder)/n
            require(not p.is_symlink() and p.is_file(),'nonregular file')
            k=p.relative_to(base).as_posix()
            if k!='SHA256SUMS': actual.add(k)
    require(set(expected)==actual,'package inventory difference')
    for n,h in expected.items():
        require(sha(base/n)==h,'changed file '+n)
    print('MANIFEST PASS',len(expected),'files')
    check(base)
    marks=entries(read(ev/'inventory.sha256'))
    inputs=entries(read(here/'sources.sha256'))
    wanted={'.lake/build/lib/lean/'+n.replace('.','/')+'.olean'+extra
            for n in graph.mods for extra in ('','.server','.private')}
    require(set(marks)==set(inputs)|wanted and len(inputs)==30 and len(wanted)==81
            and all(marks[n]==h for n,h in inputs.items()),'inventoried build')
    require('SEALED '+sha(ev/'inventory.sha256')+'\n' in read(ev/'seal.log'),'seal mismatch')
    pins=json.loads(read(base/'lake-manifest.json'))['packages']
    require(read(ev/'fetch.log')==''.join(p['name']+' '+p['rev']+'\n' for p in pins),
            'dependency log')
    for phase in ('seal','compare','kernel','external'):
        data=read(ev/(phase+'.log'))
        require(data.endswith('CHECK PASS '+phase+'\n') and
                all(x+'\n' in data for x in ('REFERENCE PASS '+official,
                'SOURCES PASS 27 modules 223 roots','DEPENDENCIES PASS 11',
                'ASSEMBLY PASS 27 modules 81 objects')),'phase not complete '+phase)
    build=read(ev/'build.log')
    built=re.findall(r' Built (\S+) \(',build)
    require(len(built)==27 and set(built)==set(graph.mods) and
            build.endswith('Build completed successfully (18905 jobs).\n') and
            read(ev/'closed.log').endswith('All targets up-to-date (18905 jobs).\n'),
            'build records')
    print('BUILD RECORDS PASS 11 pins, 30 inputs, 81 objects')

def comparison():
    ref=base/'reference/170.lean.txt'
    require(sha(ref)==official,'changed reference')
    question=read(ref)
    m=read(base/'Short170/Model.lean')
    goal=read(base/'Short170.lean')
    require(segment(question,'open scoped Topology','def erdos170.answer')==
            segment(m,'open scoped Topology','end Erdos170'),'model')
    for s in ('lemma erdos170 : Filter.Tendsto','lemma erdos170.existing_bounds :'):
        require(segment(question,s,' := by sorry')==segment(goal,s,' := by\n'),'statement')
    for b in ('lower_bound','upper_bound'):
        s='noncomputable abbrev '+b+' := '
        require(segment(question,s,'\n')==segment(goal,s,'\n'),'bound')
    require('noncomputable def erdos170.answer : ℝ := Ruler170.value\n' in goal,'wrong value')
    log=read(ev/'compare.log')
    names='coverage domains trivial minimum target lower upper existing instantiated'.split()
    require(re.findall(r'^IDENTITY UpstreamCheck\.(\w+) rfl$',log,re.M)==names,'identities')
    require(re.findall(r'^BRIDGE rejected (.+?)_mutation$',log,re.M)==
            ['domain','edge','squared','subsequence'],'mutations')
    positive=read(ev/'comparison/OfficialCheck.log')
    bad=read(ev/'comparison/AlteredCheck.log')
    require(all("'UpstreamCheck."+n+"' depends on axioms:" in positive for n in names)
            and bad.count(': error:')==7 and
            bad.count('is not definitionally equal to the right-hand side')==4,
            'comparison diagnostics')
    print('COMPARISON RECORDS PASS 9 identities 4 rejections')

def logical():
    log=read(audit/'replay.log')
    require(graph.validate(log,0)==(1044,75487,2903217),'wrong closure size')
    for altered,status in [('',0),(log,1),(log.replace('REPLAYED thm '+main+'\n',''),0),
                           (log+'PANIC\n',0),(log.replace('propext','wrong'),0)]:
        try: graph.validate(altered,status)
        except ValueError: continue
        raise ValueError('mutation accepted')
    kernel=read(ev/'kernel.log')
    need=['LOG rejected '+s for s in ('empty','exit','missing','spurious','postulate')]
    need+=['GRAPH PASS','KERNEL PASS','GRAPH 75487 2903217 LOCAL 1044 ROOTS 223']
    require(all(n in kernel.splitlines() for n in need),'kernel records')
    for n in ('local.txt','axioms.tsv','roots-axioms.tsv'):
        require('SHA256 '+n+' '+sha(audit/n)+'\n' in kernel,'digest '+n)
    for folder,what in [('missing','missing declaration '+main+'.intentionallyMissing'),
                        ('taint','disallowed postulate Audit170.untrusted')]:
        require(read(audit/folder/(folder+'.log')).strip()=='uncaught exception: '+what,
                'unexpected negative test')
    local=read(audit/'local.txt').splitlines()
    axes=dict(s.split('\t') for s in read(audit/'axioms.tsv').splitlines())
    require(len(axes)==len(local)==1044 and set(axes)==set(local),'local inventory')
    require(all(a=='-' or set(a.split(','))<=graph.allowed for a in axes.values()),
            'unknown axiom')
    require(axes[main]==','.join(sorted(graph.allowed)),'main axioms')
    require(read(audit/'roots-axioms.tsv')==''.join(n+'\t'+k+'\t'+axes[n]+'\n'
                     for k,n in graph.roots),'roots and axioms')
    print('REPLAY RECORDS PASS 223 roots, 1044 local, 75487 declarations, 5 failed-log tests')

def independent():
    log=read(ev/'external.log')
    sel=audit/'independent'
    require('IDENTICAL inventories 75487 223 roots\n' in log and
            'NANODA PASS 75487 223\nAUDIT DRIVER PASS\n' in log,'external inventory')
    digest=re.search(r'^nanoda_bin ([0-9a-f]{64})$',read(ev/'nanoda-build-extract.log'),re.M)
    require(digest and 'NANODA '+digest[1]+'\n' in log,'checker identity')
    for tag in ('positive','wrongproof','wrongtype','main'):
        cfg=json.loads(read(sel/(tag+'.json')))
        hdr=external.printNames if tag=='main' else external.initial
        require(cfg['unpermitted_axiom_hard_error'] and cfg['permitted_axioms']==sorted(graph.allowed)
                and cfg['pp_declars']==hdr and cfg['export_file_path']==tag+'.ndjson','checker options')
        output=read(sel/(tag+'.log'))
        if tag.startswith('wrong'):
            require('assertion failed: self.def_eq(u, v)' in output and
                    re.search('^'+tag+r' exit [1-9]\d* ',log,re.M),'rejection '+tag)
        else:
            count=75487 if tag=='main' else 4307
            require(output.strip()==f'Checked {count} declarations with no errors' and
                    tag+' exit 0 ' in log,'wrong independent result')
            external.validate_headers(read(sel/(tag+'.pp')),hdr)
    print('NANODA RECORDS PASS 75487 declarations, 4307 prefix, 2 failed mutations')

def run():
    integrity()
    comparison()
    logical()
    independent()
    out=io.StringIO()
    with contextlib.redirect_stdout(out):witness.run()
    require(out.getvalue()==read(ev/'witness.log'),'optional threshold calculation')
    print(out.getvalue(),end='')
    print('RECORDS PASS. These observations do not replace a fresh replay.')

if __name__=='__main__':run()
