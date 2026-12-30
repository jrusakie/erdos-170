#!/usr/bin/env python3
"""Bind a complete arithmetic report to a pristine extraction and reread the evidence.

From the package root, run python3 -IB ci/recheck_arithmetic.py REPORTS --controls.
A passing report is evidence about the stated checks, not a proof of the analytic steps.
"""
from pathlib import Path
from datetime import datetime
import argparse
import copy
from hashlib import sha256
import math
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from arithmetic import read,describe,findings,sample_report,long_report
from facts import need,enc,digest,snapshot,source_files,verify_manifest,COMMIT

SHORT = {
 'quintic': ('checks/quintic.py','QUINTIC PASS 6 signs, 48 coefficients, 2 controls'),
 'regroup': ('checks/regroup.py','REGROUP PASS 318 states, 452 readings, 9 corruptions rejected, 8 boundary checks'),
 'integrity': ('verify.py','integrity: 575 files, 113.3 MB: OK'),
 'probe': ('verify.py','validate --quick: ALL REQUESTED GROUPS PASSED'),
 'mass40': ('constant.py','PROVED:'),
 'mass100': ('constant.py','PROVED:'),
 'mutations': ('constant.py','unchanged candidate: accepted'),
 'overlap': ('checks/enclosures.py','ENCLOSURES OK digits=40,100 controls=6 mutations=5 exact-rational comparisons'),
 'literature': ('checks/literature.py','COMPARISON PASS 15 bounds on c^2, 42 places of 1/m_*^2, 2 controls'),
 'fast': ('checks/fast.py','FAST NUMERICAL CHECKS PASS 18 stages'),
 'fast-replay': ('checks/fast.py','FAST RECORD OK'),
 'fast-controls': ('checks/fast_controls.py','FAST RECORD CONTROLS PASS 7 mutations')}
LONG = {
 'long': ('verify.py','validate --full: ALL REQUESTED GROUPS PASSED'),
 'controls': ('verify.py','controls: ALL ALTERED COPIES REJECTED'),
 'regenerate': ('verify.py','regenerate: ALL REQUESTED OUTPUTS REPRODUCED'),
 'recheck': ('checks/audit_certificates.py','CERTIFICATE REPORTS OK'),
 'overlay': ('checks/audit_certificates.py','CERTIFICATE REPORTS OK')}


def stamp(t):
    need(t.endswith('Z'),'UTC')
    return datetime.fromisoformat(t)


def body(s):
    return {k:v for k,v in s.items() if k not in ('commit','tree_kind')}


def inspect(r,tree,logs,hfast,hinput):
    full=r['scope']=='full'
    need(r['complete'] is True and r['scope'] in ('short','full') and
         r['findings']==findings(full),'scope')
    need(body(r['sources'])==body(tree),'source mismatch')
    if r['sources']['commit'] and tree['commit']:
        need(r['sources']['commit']==tree['commit'],'different commit')
    if r['run_url']:
        need(COMMIT.fullmatch(r['workflow_commit']) and COMMIT.fullmatch(r['sources']['commit']),
             'workflow revision')
    need(r['cache_restores']==0 and r['peak_child_rss_kb']>0 and
         r['python'].startswith('3.12.'),'run metadata')
    need(r['fast_inputs']==hinput,'stage inputs')
    first=stamp(r['utc_start'])
    last=stamp(r['utc_end'])
    expected=SHORT|LONG if full else SHORT
    need(list(expected)==[row['name'] for row in r['commands']],'missing or unordered commands')
    for row in r['commands']:
        key=row['name']
        script,marker=expected[key]
        cmd=row['command']
        need(row['exit_status']==0 and cmd[:2]==['-IBu',script],'invocation '+key)
        if key in ('mass40','mass100'):
            need(cmd[2:4]==['--digits',key[4:]],'precision '+key)
            need(cmd[4:]==['--claim','1.5610178211032992034381358678503554035819193','3.2e-43'],
                 'stated interval '+key)
        if key=='long':
            need(cmd[2:5]==['validate','--full','--clean'] and '--resume' not in cmd,'clean mode')
        u,v=stamp(row['utc_start']),stamp(row['utc_end'])
        t=row['elapsed']
        need(first<=u<=v<=last and math.isfinite(t) and t>0 and
             abs((v-u).total_seconds()-t)<5,'time '+key)
        first=v
        raw=logs[key]
        need(raw and raw.endswith(b'\n') and row['bytes']==len(raw),'empty or truncated log '+key)
        need(row['sha256']==sha256(raw).hexdigest(),'log hash '+key)
        text=raw.decode()
        need(marker in text,'missing marker '+key)
        if key in ('fast','fast-replay'):
            need(text.splitlines()[-1]=='FAST RECORD OK '+hfast,'fast report '+key)
        if key in ('mass40','mass100'):
            need(text.splitlines()[-1].startswith('processor time '),'incomplete transcript '+key)


def controls(r,tree,logs,hfast,hinput):
    cases=('source mismatch','missing or unordered commands','invocation probe',
           'precision mass100','empty or truncated log fast','log hash regroup',
           'missing marker overlap','incomplete transcript mass100','stage inputs','stated interval mass40')
    for why in cases:
        altered=copy.deepcopy(r)
        raw=logs.copy()
        idx={z['name']:z for z in altered['commands']}
        if why==cases[0]:altered['sources']['tree']='0'*40
        if why==cases[1]:altered['commands'].pop(1)
        if why==cases[2]:idx['probe']['exit_status']=1
        if why==cases[3]:idx['mass100']['command'][3]='40'
        if why==cases[4]:raw['fast']=b''
        if why==cases[5]:idx['regroup']['sha256']='f'*64
        if why in cases[6:8]:
            key='overlap' if why==cases[6] else 'mass100'
            raw[key]=b'\n'.join(raw[key].splitlines()[:-1])+b'\n'
            idx[key].update(sha256=sha256(raw[key]).hexdigest(),bytes=len(raw[key]))
        if why==cases[8]:altered['fast_inputs']='0'*64
        if why==cases[9]:idx['mass40']['command'].pop()
        try:inspect(altered,tree,raw,hfast,hinput)
        except ValueError as exc:
            need(str(exc)==why,'unexpected rejection '+str(exc))
            print('REJECTED',why)
        else:raise ValueError('mutation accepted '+why)
    print('ARITHMETIC RECORD CONTROLS PASS',len(cases))


def check(folder,negative):
    root=Path.cwd().resolve()
    tree=snapshot(root)
    _,files=source_files(folder)
    verify_manifest(folder,files)
    r=read(folder/'report.json')
    need((folder/'report.json').read_bytes()==enc(r).encode(),'canonical report')
    need((folder/'REPORT.md').read_bytes()==describe(r).encode(),'descriptive report')
    expected=SHORT|LONG if r['scope']=='full' else SHORT
    need({p.stem for p in folder.glob('*.log')}==set(expected),'log inventory')
    logs={key:(folder/(key+'.log')).read_bytes() for key in expected}
    f=folder/'fast'
    data=(tree,logs,digest(f/'report.json'),digest(f/'inputs.json'))
    inspect(r,*data)
    sample_report(folder/'sample.json')
    if negative:controls(r,*data)
    def repeat(script,*args):
        subprocess.run([sys.executable,'-IB',root/'checks'/script,*args],check=True)
    repeat('enclosures.py',folder/'mass40.log',folder/'mass100.log',folder/'mutations.log',
           '--paper',root/'paper/sections')
    repeat('literature.py',folder/'mass100.log')
    repeat('fast.py','--check-report',f)
    if r['scope']=='full':
        long_report(folder/'report-validate-full.json')
        repeat('audit_certificates.py',folder,'--self-test')
    print('ARITHMETIC RECORD PASS',r['scope'],len(expected),'commands',tree['tree'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('--controls',action='store_true')
    args=parser.parse_args()
    try:check(args.folder.resolve(strict=True),args.controls)
    except (OSError,ValueError,TypeError,KeyError,IndexError,subprocess.CalledProcessError) as e:
        sys.exit('ARITHMETIC RECORD FAIL '+str(e))
