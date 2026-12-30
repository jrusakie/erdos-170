#!/usr/bin/env python3
"""Bind a measured Lean run to inputs and issue a self-checking report.

finish SOURCE REPORTS                finish the three review.sh commands
collect SOURCE BUILT LOGS REPORTS    bind an already measured local Lean run
check REPORTS                        recheck an extracted report offline
bind SOURCE REPORTS                  recheck records and compare an unbuilt source tree

This checks consistency and recorded evidence. Only a new run executes Lean.
"""
from datetime import datetime
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
from facts import (need,save,enc,COMMIT,KIT,LIB,NANODA,OFFICIAL,UPSTREAM,OLD,OLD_TREE,
                   digest,package_revisions,snapshot)

NEW = ('clean sources scan prepare build axioms statement comparator leanchecker kernel nanoda '
       'external controls fresh-Ruler170.Limit fresh-Ruler170.Attainment').split()
R2 = ('sources prepare build axioms statement leanchecker kernel nanoda external controls fresh-Short170').split()
ANALYTIC = 'Erdos170.erdos170.analytic_value'
SERIES = 'Erdos170.erdos170.series_by_equations'
MARK = 'IDENTITY KERNEL PASS P -> P accepted and P -> Q rejected by definitional equality'
APPROVED = ['Classical.choice','Quot.sound','propext']


def load(p):
    return json.loads(p.read_bytes())


def metadata(folder):
    meta=load(folder/'start.json')
    meta['input_utc']=meta.pop('utc_start')
    return meta


def describe_bytes(p):
    return {'bytes':p.stat().st_size,'sha256':digest(p)}


def files(folder,exclude=()):
    result={}
    for p in sorted(folder.rglob('*')):
        name=p.relative_to(folder).as_posix()
        need(not p.is_symlink(),'symlink '+name)
        if p.is_file() and name not in exclude:
            need(p.stat().st_size>0,'empty file '+name)
            result[name]=describe_bytes(p)
    return result


def timestamp(s):
    t=datetime.fromisoformat(s)
    need(s.endswith('Z') and t.utcoffset().total_seconds()==0,'UTC timestamp')
    return t


def retain_historical(folder):
    old=folder.parent/'work/legacy'
    for f in ('comparison/OfficialCheck.log','comparison/AlteredCheck.log',
              'audit/independent/main.log','audit/independent/positive.log',
              'audit/independent/wrongtype.log','audit/independent/wrongproof.log',
              'audit/independent/main.pp','audit/independent/nanoda-names.tsv'):
        dst=folder/'historical'/f
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(old/f,dst)


def historical(folder,measurements,expected,local,total):
    raw=folder/'historical/audit/independent'
    def read(base,name):return (base/name).read_text(encoding='utf-8').splitlines()
    need(read(raw,'main.log')==[f'Checked {total} declarations with no errors'] and
         read(raw,'positive.log')==['Checked 4307 declarations with no errors'],'historical positive exports')
    for key in ('wrongtype','wrongproof'):
        need('assertion failed: self.def_eq(u, v)' in read(raw,key+'.log'),'historical '+key)
    inventory=read(raw,'nanoda-names.tsv')
    names={line.split('\t')[0] for line in inventory}
    need(len(inventory)==len(names)==total,'historical Nanoda inventory')
    full=read(measurements,'axioms.tsv')
    table=dict(x.split('\t') for x in full)
    roots=[x.split('\t') for x in read(measurements,'roots-axioms.tsv')]
    need(len(full)==len(table)==local and len({n for n,_,_ in roots})==len(roots)==expected and
         all(name in names and table[name]==uses for name,_,uses in roots) and
         all(v=='-' or set(v.split(','))<=set(APPROVED) for v in table.values()),'historical axioms')
    for suffix in ('','.answer','.effective','.explicit','.rationals','.existing_bounds'):
        need(table['Erdos170.erdos170'+suffix]==','.join(APPROVED),'historical main axioms '+suffix)
    need(read(measurements,'replay.log')[-4:]==['POSITIVE theorem','REJECTED type declTypeMismatch',
         'REJECTED proof declTypeMismatch',f'AUDIT PASS {expected} {local} {total}'],'historical replay controls')


def examine(folder,meta):
    current=meta['sources']['project']=='lean'
    order=NEW if current else R2
    measured=folder/'lean'
    lines=(measured/'status.tsv').read_text(encoding='utf-8').splitlines()
    need([s.split('\t')[0] for s in lines]==order,'phase sequence')
    system=None
    reference=meta['sources']['source_manifest'] if current else meta['measurement_kit']
    data={}
    logs={}
    previous=None
    for name,row in zip(order,lines,strict=True):
        info=load(measured/(name+'.json'))
        t=measured/(name+'.log')
        need(info['log']==t.name and name==info['phase'],'label '+name)
        need(info['exit_status']==0 and info['source_list_sha256']==reference,'status or source '+name)
        need(all(math.isfinite(info[x]) and info[x]>=0 for x in
                 ['elapsed','user_seconds','sys_seconds','max_rss_kb']),'resources '+name)
        need(info['max_rss_kb']>0 and info['elapsed']>0,'measurement '+name)
        a,b=timestamp(info['utc_start']),timestamp(info['utc_end'])
        need(a<=b and abs((b-a).total_seconds()-info['elapsed'])<5,'phase clock '+name)
        need(previous is None or previous<=a,'overlapping phases '+name)
        previous=b
        system=system or (info['system'],info['machine'])
        need(system==(info['system'],info['machine']),'machine '+name)
        need(row.split('\t')==[name,info['utc_start'],f"{info['elapsed']:.1f}",
             f"{info['max_rss_kb']/1024:.0f}",'0'],'row '+name)
        text=t.read_text(encoding='utf-8')
        need(text and text.endswith('END PASS '+name+'\n') and
             sum(s.startswith('END PASS ') for s in text.splitlines())==1,'incomplete log '+name)
        need(describe_bytes(t)=={k:info[k] for k in ('bytes','sha256')},'changed log '+name)
        if name.startswith('fresh-'):
            m=name.removeprefix('fresh-')
            need(text.splitlines()==['COMMAND lake env leanchecker -v --fresh '+m,
                'replaying '+m+' with --fresh','FRESH PASS '+m,'END PASS '+name],'fresh invocation '+m)
        logs[name]=text
        data[name]=info
    def has(stage,*markers):
        for m in markers:need(m in logs[stage],stage+' missing '+m)
    has('prepare','MATHLIB CACHE files present before the download: 0',LIB,'PREPARE PASS')
    arrivals=re.findall(r'^MATHLIB CACHE origin (https://cache\.mathlib\.org), files after the download: ([1-9]\d*)$',
                        logs['prepare'],re.M)
    need(len(arrivals)==1,'official Mathlib cache')
    c=int(arrivals[0][1])
    n=len(meta['modules'])
    has('build',f'LEAN PROJECT Built={n}, Replayed=0, Fetched=0, Unpacked=0','BUILD PASS')
    has('leanchecker',f'LEANCHECKER PASS {n} modules, one process each')
    names=re.findall('^replaying (.+)$',logs['leanchecker'],re.M)
    if not current:
        parts=re.findall(r'^IDENTICAL ROOT Short170(\.olean(?:\.(?:private|server))?) '
                         r'ReplayRoot170\1 [0-9a-f]{64}$',logs['leanchecker'],re.M)
        need(parts==['.olean','.olean.server','.olean.private'] and names.count('ReplayRoot170')==1,
             'ordinary Short170 alias')
        names=['Short170' if x=='ReplayRoot170' else x for x in names]
    need(names==meta['modules'],'ordinary CLI module list')
    has('nanoda','NANODA BUILT '+NANODA+' binary ')
    binary=re.findall('^NANODA BUILT '+NANODA+' binary ([0-9a-f]{64})$',logs['nanoda'],re.M)
    need(len(binary)==1,'Nanoda binary')
    has('external',MARK,binary[0])
    if current:
        src=meta['sources']['lean']
        has('sources','LISTINGS PASS 50 files','RECOVER PASS 25 modules',
            'LEAN SOURCES OK '+str(src['count'])+' '+src['sha256'])
        has('scan',f'SCAN PASS {n} files','32 planted words found')
        has('prepare','TEXT PASS '+OFFICIAL)
        has('axioms','STATEMENTS PASS','READ PAIRS PASS 318 states and 452 individual readings','AXIOM AUDIT PASS','CLOSURE Ruler170.Stationary.number ',
            'CLOSURE Ruler170.Stationary.Series.expansion ','CLOSURE '+SERIES+' ','CLOSURE '+ANALYTIC+' ')
        has('statement','IDENTITIES PASS 8 identities, 4 external controls, 4 altered statements rejected')
        has('comparator','COMPARATOR PASS 3 theorems and 1 answer, 2 altered originals rejected')
        has('kernel','REPLAY PASS ')
        has('external','NANODA PASS ','10 selected theorems, 20 altered inputs rejected')
        has('controls','8 alterations rejected','Ruler170.Borel.BlockTests →')
        graph=re.findall(r'^GRAPH PASS (\d+) (\d+) (\d+)$',logs['axioms'],re.M)
        counts=re.findall(r'^LEAN MODULES OK (\d+) ([0-9a-f]{64})$',logs['sources'],re.M)
        need(counts and len(set(counts))==1 and int(counts[0][0])==n,'module digest')
        module_digest=counts[0][1]
        sumdata=load(measured/'summary.json')
        need(sumdata['complete'] and sumdata['phases']==data and sumdata['controls'],'summary and phases')
        checks=['50 listings verified, 25 sources recovered','Source scanner with 32 planted markers',
                'Pinned question, eight identities, four wrong statements and two comparator mutations',
                '43 dependency checks, including independent number, digit and block definitions',
                'Replay into a new kernel environment, with type and proof mutations on ten declarations',
                'Nanoda accepted the complete export and rejected twenty altered exports',
                'Eight damaged-input tests, including deletion of the global block hypothesis',
                'Positive and negative minimal Nanoda inputs',sumdata['controls']]
    else:
        has('sources','RECORDS PASS.','RECEIPTS PASS.','NO COMPILED FILES')
        has('statement','REFERENCE PASS '+OFFICIAL,'COMPARISON PASS 9 identities 4 changes')
        has('axioms','AXIOMS PASS three named theorems')
        has('kernel','missing declaration Erdos170.erdos170.intentionallyMissing',
            'disallowed postulate Audit170.untrusted','GRAPH PASS','KERNEL PASS')
        has('external','NANODA PASS 75487 223','AUDIT DRIVER PASS')
        has('controls','CONTROLS PASS false digest, empty and truncated replay')
        graph=[(z,x,y) for y,x,z in re.findall(r'^GRAPH (\d+) \d+ LOCAL (\d+) ROOTS (\d+)$',
                                               logs['kernel'],re.M)]
        module_digest=None
        checks=['Three inventories, including prior evidence','Pinned question, nine identities and four changes',
                'Ordinary replay of Short170 alone via its three identical object files named ReplayRoot170. '
                'The fresh replay uses Short170 directly.',
                'Missing declaration and untrusted postulate','Replay into a new kernel environment',
                'Complete Short170 export and two altered Nanoda inputs',
                'Positive and negative minimal Nanoda inputs','False digest and incomplete replay logs']
    need(len(graph)==1,'closure record')
    expected,local,total=map(int,graph[0])
    need(0<expected<=local<=total,'nonempty closure')
    if not current:historical(folder,measured,expected,local,total)
    need(len(set(meta['modules']))==n and n==(191 if current else 27),'project size')
    if current:
        has('kernel',f'REPLAY PASS {expected} {local} {total}')
        has('external',f'NANODA PASS {total} declarations')
        need(logs['axioms'].count('\nCLOSURE ')-logs['axioms'].count(
             '\nCLOSURE '+str(total)+' declarations ')==43,'dependency tests')
    return dict(order=order,phases=data,controls=checks,utc_start=data[order[0]]['utc_start'],
                utc_end=data[order[-1]]['utc_end'],system=system[0],machine=system[1],
                github_build_cache=dict(restores=0,saves=0,enabled=False),
                mathlib=dict(origin=arrivals[0][0],files_before=0,files_after=c),
                build=dict(built=n,replayed=0,fetched=0,unpacked=0,modules_digest=module_digest),
                kernel=dict(requested=expected,local=local,closure=total,permitted_axioms=APPROVED,
                            nanoda_revision=NANODA,nanoda_binary=binary[0]),
                lean_version=next(l for l in logs['prepare'].splitlines() if l.startswith('Lean (version ')),
                comparator_sandbox=('not applicable' if not current else 'disabled for locally generated exports'))

def validate(folder,root,build):
    meta=metadata(folder)
    current=meta['sources']['project']=='lean'
    need(snapshot(root,root==build.parent)==meta['sources'],'source tree changed')
    need(digest(KIT/'ci/review.sh')==meta['script_sha256'],'review wrapper changed')
    pins=package_revisions(build)
    need(pins==load(folder/'pins-before-build.json'),'dependency heads changed')
    modules=(build/'checks/modules.txt').read_text(encoding='utf-8').splitlines()
    need(modules==(root/meta['sources']['project']/'checks/modules.txt').read_text().splitlines(),'module inputs')
    meta.update(modules=modules,pins=pins,measurement_kit=digest(KIT/'lean/checks/sources.sha256'))
    if current:
        need(digest(build/'checks/sources.sha256')==meta['sources']['source_manifest'],'tested source manifest')
        subprocess.run([sys.executable,'-B',build/'checks/inventory.py',build],check=True)
        subprocess.run([sys.executable,'-B',build/'checks/summary.py',folder/'lean','--check-only'],check=True)
    env=(folder/'environment.txt').read_text(encoding='utf-8')
    need('GITHUB BUILD CACHE disabled. Restored 0, saved 0.' in env and
         'NO COMPILED FILES' in env,'empty-checkout or cache evidence')
    info=examine(folder,meta)
    return dict(schema=1,complete=True,**meta,**info,question=dict(revision=UPSTREAM,sha256=OFFICIAL))


def merged_logs(folder,info):
    sub=folder/'lean'
    def collect(names):
        return b''.join(('----- '+n+' -----\n').encode()+(sub/(n+'.log')).read_bytes() for n in names)
    targets=['statement']
    if 'comparator' in info['order']:targets+=['comparator']
    yield 'sources.log',(sub/'sources.log').read_bytes()
    yield 'upstream-compare.log',collect(targets)
    yield 'verify.log',collect(info['order'])
    for name in info['order']:
        if name.startswith('fresh-'):
            yield 'leanchecker-'+name+'.log',(sub/(name+'.log')).read_bytes()


def copy_logs(folder,info):
    for name,raw in merged_logs(folder,info):
        with (folder/name).open('xb') as f:f.write(raw)


def report_md(r):
    s=r['sources']
    current=s['project']=='lean'
    k=r['kernel']
    m=r['mathlib']
    b=r['build']
    title='Edition 3.1.0' if current else 'Historical Short170'
    rows=['# '+title+' verification','',
          ('Every Lean phase passed. The global analytic inputs still require the paper and the arithmetic checks.'
           if current else 'Every Short170 phase passed. Ruler170 and R1 provide archived evidence only.'),
          '',f"Run {r['run_url'] or 'local only'}  ",
          f"Target `{s['commit'] or 'no commit assigned'}`  ",
          f"Tree `{s['tree']}` ({s['tree_kind']})  ",
          f"Workflow commit `{r['workflow_commit'] or 'local only'}`  ",
          f"Measured from {r['utc_start']} to {r['utc_end']}  ",
          f"{r['system']} {r['machine']}  ",r['lean_version'],'']
    if s['tree']==OLD_TREE:
        rows+=[f'The complete source tree matches the published commit `{OLD}`.','']
    if not current:
        rows+=['In each phase the source-list field identifies the measurement tools. '
               'The three historical inventories below and the Git tree identify Short170 and its archive.','']
    if r.get('collected'):
        rows+=['The measured Lean run preceded packaging. The recorded Lean inputs match the distributed files.',
               'The tree identifier covers the subsequent documentation and packaging as well.','']
    rows+=['## Inputs','',
           f"`LEAN SOURCES OK {s['lean']['count']} {s['lean']['sha256']}`",
           '',f"Paths in this digest are relative to `{s['project']}/`. All distributed Lean sources in the tree, "
           f"including other historical packages if present, give {s['all_lean']['count']} files and "
           f"`{s['all_lean']['sha256']}` with repository-relative paths.",'']
    if b['modules_digest']:
        rows+=[f"`LEAN MODULES OK {b['built']} {b['modules_digest']}` after source recovery.",'']
    rows+=['| File | Entries | SHA-256 |','|---|---:|---|']
    for mf in s['manifests']:
        rows+=[f"| `{mf['name']}` | {mf['entries']} | `{mf['sha256']}` |"]
    for name,h in s['paper'].items():
        if '/sections/' not in name:rows+=[f'| `{name}` | 1 | `{h}` |']
    rows+=['','The per-section TeX hashes are in `report.json`.','',
           '## Coverage','',
           f"Build cache on GitHub Actions was disabled. Zero restores and zero saves. "
           f"The private official Mathlib cache at {m['origin']} went from {m['files_before']} to {m['files_after']} archives.",
           f"Project `Built={b['built']}, Replayed=0, Fetched=0, Unpacked=0`. "
           'The ordinary checker ran separately on each project module. Each fresh replay ran alone with one thread.','',
           f"Transitive audit of {k['requested']} specified entries, {k['local']} local declarations and "
           f"{k['closure']} declarations in the closure. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.",
           '',f"Formal Conjectures `{UPSTREAM}`, source SHA-256 `{OFFICIAL}`.  ",
           f"Nanoda `{NANODA}`, executable SHA-256 `{k['nanoda_binary']}`.  ",
           f"Comparator sandbox {r['comparator_sandbox']}.",'']
    if current:
        rows+=['The comparator checks two exports generated from source in this run.',
               'Its sandbox warning is retained. The separate kernel replays and mutations are required.','']
    rows+=['- '+v for v in r['controls']]
    rows+=['','## Measured commands','',
           '| Phase | Elapsed s | User s | System s | Peak MiB | Exit |',
           '|---|---:|---:|---:|---:|---:|']
    for key in r['order']:
        v=r['phases'][key]
        rows+=[f"| [{key}](lean/{key}.log) | {v['elapsed']:.2f} | {v['user_seconds']:.2f} | "
               f"{v['sys_seconds']:.2f} | {v['max_rss_kb']/1024:.1f} | {v['exit_status']} |"]
    rows+=['','Peak RSS is the largest individual process measured in each phase.','',
           '## Lake dependencies','',
           '| Name | Manifest revision | Actual HEAD |','|---|---|---|']
    for p in r['pins']:
        rows+=[f"| [{p['name']}]({p['url']}) | `{p['revision']}` | `{p['head']}` |"]
    rows+=['','The report checks consistency of the records. Reproduction requires a new run.','']
    return '\n'.join(rows)


def check(folder):
    info=load(folder/'report.json')
    need(info['schema']==1 and info['complete'],'incomplete report')
    # For Short170 the recorded kit list belongs to the instrumentation,
    # separate from the historical sources pinned by tree and manifest.
    need(info['measurement_kit']==digest(folder/'measurement-sources.sha256') and
         info['script_sha256']==digest(KIT/'ci/review.sh'),'use the matching verification kit')
    if info['sources']['project']=='lean':
        need(info['measurement_kit']==digest(KIT/'lean/checks/sources.sha256')==
             info['sources']['source_manifest'],'matching current source list')
    else:
        need(info['sources']['project']=='Short170','historical layout')
    need((folder/'report.json').read_text()==enc(info),'noncanonical report')
    need((folder/'REPORT.md').read_text()==report_md(info),'changed Markdown')
    need(files(folder,('report.json','REPORT.md'))==info['evidence'],'changed evidence')
    meta=metadata(folder)
    derived=examine(folder,info)
    for name,raw in merged_logs(folder,derived):
        need((folder/name).read_bytes()==raw,'merged log '+name)
    if info['sources']['project']=='lean':
        subprocess.run([sys.executable,'-IB',KIT/'lean/checks/summary.py',
                        folder/'lean','--check-only'],check=True)
    need(timestamp(info['input_utc'])<=timestamp(derived['utc_start']),'start order')
    for k,v in {**meta,**derived}.items():
        need(k in info and info[k]==v,'report discrepancy '+k)
    need(load(folder/'pins-before-build.json')==info['pins'] and
         all(p['revision']==p['head'] and COMMIT.fullmatch(p['head']) for p in info['pins'])
         and len(info['pins'])==11,'pinned revisions')
    need(info['question']==dict(revision=UPSTREAM,sha256=OFFICIAL),'question')
    expected=set(meta)|set(derived)|{'modules','pins','measurement_kit','schema','complete','question','evidence'}
    need(set(info)==expected,'report schema')
    if info['run_url']:
        need(info['requested']==info['sources']['commit'] and COMMIT.fullmatch(info['workflow_commit']),
             'workflow attribution')
    print('REPORT PASS',info['sources']['tree'],len(info['order']),'measured phases')


def collect(root,built,records,folder):
    need(project_is_new(root,built),'collect is only for a separately built copy of this edition')
    need(not folder.exists() and root not in folder.parents and built not in folder.parents,'output path')
    sources=snapshot(root)
    need((records/'summary.json').is_file(),'complete Lean summary required')
    log=load(records/'summary.json')
    folder.mkdir(parents=True)
    shutil.copytree(records,folder/'lean')
    save(folder/'start.json',dict(utc_start=log['utc_start'],sources=sources,requested=None,
         workflow_commit=None,run_url=None,collected=True,script_sha256=digest(KIT/'ci/review.sh')))
    # Use the pins recorded during prepare, then read all eleven working copies again.
    before=(records/'prepare.log').read_text(encoding='utf-8')
    after=package_revisions(built)
    need(all('PACKAGE '+p['name']+' '+p['revision']+' '+p['url']+' ' in before for p in after),'pins at prepare')
    save(folder/'pins-before-build.json',after)
    clean=(records/'clean.log').read_text(encoding='utf-8')
    need('NO COMPILED FILES' in clean,'checkout')
    environment=[log['system']+' '+log['machine'],'GITHUB BUILD CACHE disabled. Restored 0, saved 0.',
                 'Local run with the pinned toolchain and a new build tree.',clean.strip()]
    environment+=[s for s in before.splitlines() if s.startswith(('Lean (version','Lake version','TOOL ','MATHLIB CACHE '))]
    save(folder/'environment.txt','\n'.join(environment)+'\n')


def project_is_new(root,built):
    return (root/'lean/checks/sources.sha256').is_file() and (built/'checks/sources.sha256').is_file()


def main():
    mode=sys.argv[1]
    args=[Path(s).resolve() for s in sys.argv[2:]]
    if mode=='check':
        folder,=args
        check(folder)
        return
    if mode=='bind':
        root,folder=args
        check(folder)
        info=load(folder/'report.json')
        actual=snapshot(root)
        saved=info['sources']
        if saved['commit'] and actual['commit']:
            need(saved['commit']==actual['commit'],'different commit')
        def content(s):return {k:v for k,v in s.items() if k not in ('commit','tree_kind')}
        need(content(actual)==content(saved),'report does not match the extracted tree')
        path=root/actual['project']/'checks/modules.txt'
        need(info['modules']==path.read_text().splitlines(),'different module list')
        print('BIND PASS',actual['tree'],actual['files'],'files')
        return
    if mode=='collect':
        root,built,records,folder=args
        collect(root,built,records,folder)
    elif mode=='finish':
        root,folder=args
        built=root/load(folder/'start.json')['sources']['project']
        need(built in (root/'lean',root/'Short170'),'invalid build path')
    else:raise ValueError('unknown report mode')
    if built.name=='Short170':retain_historical(folder)
    info=validate(folder,root,built)
    copy_logs(folder,info)
    shutil.copyfile(KIT/'lean/checks/sources.sha256',folder/'measurement-sources.sha256')
    info['evidence']=files(folder)
    save(folder/'report.json',info)
    save(folder/'REPORT.md',report_md(info))
    check(folder)


if __name__=='__main__':
    try:main()
    except (ValueError,TypeError,OSError,KeyError,IndexError,StopIteration,subprocess.CalledProcessError) as e:
        sys.exit('REPORT FAIL '+str(e))

