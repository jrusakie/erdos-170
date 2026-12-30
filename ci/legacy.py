#!/usr/bin/env python3
"""Additional controls for the previously reviewed Short170 checkout.

This driver leaves the historical sources untouched. It supplements the
author's three verification phases with full source accounting, per-module
replay, CLI --fresh, a minimal kernel experiment and damaged-input tests.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
import shutil
from facts import (need, digest, git, package_revisions, verify_manifest, source_files,
                   KIT, NANODA, LOCK, LIB)

SUB = Path.cwd()
PY = sys.executable
WORK = Path(sys.argv[2]).resolve()
OUT = WORK/'legacy'
RPT = WORK.parent/'reports/lean'
PROGRAM = WORK/'nanoda/target/release/nanoda_bin'
MODS = (SUB/'checks/modules.txt').read_text().splitlines()


def run(*cmd,cwd=SUB,markers=(),capture=False,env=None):
    cmd=list(map(str,cmd))
    print('COMMAND',' '.join(cmd),flush=True)
    if not markers and not capture:
        subprocess.run(cmd,cwd=cwd,check=True,env=env)
        return ''
    p=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
    print(p.stdout,end='',flush=True)
    need(p.returncode==0,'exit '+str(p.returncode)+' from '+cmd[0])
    need(p.stdout.strip(),'no output from '+cmd[0])
    for m in markers:need(m in p.stdout,'missing '+m)
    return p.stdout


def check(phase,*opts):
    return run(PY,'-Bu','checks/verify.py',OUT,'--phase',phase,*opts,
               markers=['ASSEMBLY PASS 27 modules 81 objects','DEPENDENCIES PASS 11',
                        'CHECK PASS '+phase])


def sources():
    need(not (SUB/'.lake').exists(),'nonempty historical project')
    run(PY,'-B','checks/records.py',markers=['RECORDS PASS.', 'SOURCES PASS 27 modules 223 roots'])
    run(PY,'-B','verify_receipts.py',cwd=SUB.parent/'Ruler170',markers=['RECEIPTS PASS.'])
    print('NO COMPILED FILES in Short170')
    print('SOURCES PASS historical inventory and prior evidence only')


def prepare():
    need(not (SUB/'.lake').exists(),'pre-existing .lake')
    cache=WORK/'mathlib-cache'
    cache.mkdir()
    run('lean','--version',markers=['4.36.0',LIB])
    run('lake','--version')
    run(PY,'-B','checks/fetch.py','.')
    print('MATHLIB CACHE files present before the download: 0',flush=True)
    run('lake','exe','cache','get','Mathlib',env={**os.environ,'MATHLIB_CACHE_DIR':str(cache)})
    n=sum(1 for _ in cache.rglob('*.ltar'))
    need(n>0 and not (SUB/'.lake/build').exists(),'empty download or project built')
    print('MATHLIB CACHE origin https://cache.mathlib.org, files after the download:',n)
    for pin in package_revisions(SUB):print('PACKAGE',pin['name'],pin['head'],pin['url'])
    print('PREPARE PASS')


def build():
    need(not (SUB/'.lake/build').exists(),'compiled project before build')
    log=run('lake','--no-ansi','build','+FormalConjecturesUtil',capture=True)
    log+=run('lake','--no-ansi','build','Short170',capture=True)
    run('lake','--no-ansi','--no-build','build','Short170')
    built=re.findall(r'\] Built ([\w.«»]+)(?=\s|$)',log)
    other=re.findall(r'\] (?:Replayed|Fetched|Unpacked) ([\w.«»]+)(?=\s|$)',log)
    need(all(built.count(m)==1 and m not in other for m in MODS),'historical module reused or absent')
    check('seal')
    print('LEAN PROJECT Built=27, Replayed=0, Fetched=0, Unpacked=0')
    print('BUILD PASS')


def statement():
    text=check('compare')
    need('COMPARISON PASS 9 identities 4 changes' in text,'statement identities')


def axioms():
    name='Erdos170.erdos170'
    p=WORK/'OldAxioms.lean'
    p.write_text('import Short170\n/-! Historical theorem and axiom check. -/\n'+
                 ''.join('#print axioms '+name+suffix+'\n' for suffix in ('','.effective','.explicit')))
    text=run('lake','env','lean',p,capture=True)
    rows=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.M)
    need([n for n,_ in rows]==[name,name+'.effective',name+'.explicit'] and
         all(set(v.split(', '))=={'propext','Quot.sound','Classical.choice'} for _,v in rows),
         'axiom output')
    print('AXIOMS PASS three named theorems')


def single_root():
    # In 4.36 checkOlean selects a whole prefix in ordinary mode. An alias
    # without children selects the root alone. The three data parts contain
    # the original imports and declarations. The --fresh phase has no alias.
    alias='ReplayRoot170'
    folder=WORK/'root-only'
    folder.mkdir()
    for ext in ('.olean','.olean.server','.olean.private'):
        src=SUB/'.lake/build/lib/lean'/('Short170'+ext)
        dst=folder/(alias+ext)
        shutil.copyfile(src,dst)
        need(src.stat().st_size>0 and digest(src)==digest(dst),'alias mismatch '+ext)
        print('IDENTICAL ROOT',src.name,dst.name,digest(dst),flush=True)
    text=run('lake','env','bash','-c','export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker -v "$2"',
             'replay',folder,alias,capture=True)
    need(text.splitlines()==['replaying '+alias],'isolated replay of Short170')


def leanchecker():
    for m in MODS:
        if m=='Short170':
            single_root()
        else:
            text=run('lake','env','leanchecker','-v',m,capture=True)
            need(text.splitlines()==['replaying '+m],'replay '+m)
    print('LEANCHECKER PASS 27 modules, one process each')


def kernel():
    text=check('kernel')
    for s in ('missing declaration Erdos170.erdos170.intentionallyMissing',
              'disallowed postulate Audit170.untrusted','GRAPH PASS','KERNEL PASS'):
        need(s in text,'historical replay '+s)
    for path in ('replay.log','axioms.tsv','roots-axioms.tsv'):
        src=OUT/'audit'/path
        shutil.copyfile(src,RPT/path)


def nanoda():
    source=WORK/'nanoda'
    source.mkdir()
    run('git','init','-q',cwd=source)
    run('git','fetch','--no-tags','--depth=1','https://github.com/ammkrn/nanoda_lib.git',NANODA,cwd=source)
    run('git','-c','advice.detachedHead=false','checkout','-q','--detach',NANODA,cwd=source)
    need(git(source,'rev-parse','HEAD')==NANODA and digest(source/'Cargo.lock')==LOCK,'Nanoda pin')
    run('cargo','--version')
    run('rustc','--version')
    run('cargo','build','--release','--locked','--jobs','1',cwd=source)
    need(not git(source,'status','--porcelain','--untracked-files=no'),'checker sources')
    print('NANODA BUILT',NANODA,'binary',digest(PROGRAM))


def external():
    d=WORK/'identity'
    d.mkdir()
    (d/'Identity.lean').write_text('module\nprelude\npublic theorem kernelIdentity (P _Q : Prop) : P → P := fun p => p\n')
    env={**os.environ,'LEAN_PATH':''}
    run('lean','-j1','-o','Identity.olean','Identity.lean',cwd=d,env=env)
    with (d/'Identity.ndjson').open('xb') as f:
        subprocess.run(['leanexport','Identity','--','kernelIdentity'],cwd=d,check=True,
                       stdout=f,env={**env,'LEAN_PATH':str(d)})
    run(PY,'-B',KIT/'lean/checks/identity.py',d,PROGRAM,markers=['IDENTITY KERNEL PASS'])
    shutil.copyfile(d/'identity.log',RPT/'P-to-P.txt')
    shutil.copyfile(d/'identity-wrong.log',RPT/'P-to-Q.txt')
    text=check('external','--nanoda',PROGRAM)
    for m in ('NANODA '+digest(PROGRAM),'NANODA PASS 75487 223','AUDIT DRIVER PASS'):
        need(m in text,'historical export '+m)


def controls():
    # The two inventory checks already accepted the undamaged originals.
    p=SUB.parent
    _,files=source_files(p,True)
    key='Short170/Short170.lean'
    need(key in files,'source input')
    verify_manifest(p,files,'Short170/')
    changed=dict(files)
    changed[key]=('0' if files[key][0]!='0' else '1')+files[key][1:]
    try:verify_manifest(p,changed,'Short170/')
    except ValueError as e:need(str(e)=='changed manifest entry '+key,'digest diagnostic')
    else:raise ValueError('false digest accepted')
    print('REJECTED changed manifest entry '+key)
    sys.path.insert(0,str(SUB/'checks'))
    from graph import validate
    log=(OUT/'audit/replay.log').read_text()
    validate(log,0)
    for bad,cause in (('','missing/nonzero replay result'),
                      (log[:log.rindex('AUDIT PASS ')],'missing final marker')):
        try:validate(bad,0)
        except ValueError as e:need(str(e)==cause,'wrong log diagnostic '+str(e))
        else:raise ValueError('damaged log accepted')
        print('REJECTED',cause)
    print('CONTROLS PASS false digest, empty and truncated replay')


def fresh():
    text=run('lake','env','leanchecker','-v','--fresh','Short170',capture=True)
    need(text.splitlines()==['replaying Short170 with --fresh'],'fresh replay')
    print('FRESH PASS Short170')


if __name__=='__main__':
    phase=sys.argv[1]
    actions={'sources':sources,'prepare':prepare,'build':build,'statement':statement,'axioms':axioms,
             'leanchecker':leanchecker,'kernel':kernel,'nanoda':nanoda,'external':external,
             'controls':controls,'fresh-Short170':fresh}
    try:
        need(len(MODS)==len(set(MODS))==27,'module inventory')
        actions[phase]()
        print('END PASS '+phase)
    except (OSError,ValueError,KeyError,subprocess.CalledProcessError) as e:
        sys.exit('HISTORICAL FAIL '+str(e))
