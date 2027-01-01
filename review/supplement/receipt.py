#!/usr/bin/env python3
"""Read the supplement record. With --work, also reread its local evidence.

The compact record is a consistency check. Its origin is authenticated
separately by the release process.
"""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import catalog
import identity
import separate
from execute import need,sha

MODES=('intact','type','value','full')
CHILDREN=['capture','export','cross']+['nanoda-'+name for name in MODES]
BLOCKS=('names','levels','expressions','extra','strings','decls','mutated')
TOTALS=dict(catalogue=911,previous=682,primary_roots=170,supplementary_roots=195,primary_closure=117738,
            supplementary_closure=67271,shared=65380,union=119629,kernel_acceptances=137,kernel_rejections=274)
EMPTY=hashlib.sha256(b'').hexdigest()

def checksum(value):
    return type(value) is str and re.fullmatch('[a-f0-9]{64}',value) is not None

def encoded(value):
    return hashlib.sha256((json.dumps(value,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False)
                           +'\n').encode()).hexdigest()

def unique(pairs):
    out={}
    for k,v in pairs:
        need(k not in out,'duplicate JSON field')
        out[k]=v
    return out

def read(path):
    return json.loads(path.read_bytes(),object_pairs_hook=unique)

def paths():
    result={'products.sha256','inputs.json','inventory.json','types.txt','index/index.json'}
    result.update({'claims.ndjson','core.tsv','extra.tsv','terms.ndjson','checked-signatures.tsv'})
    result.update('index/'+x+'.bin' for x in BLOCKS)
    result.update('anchor-'+x+'.ndjson' for x in MODES[:-1])
    result.update('nanoda-'+x+'.config.json' for x in MODES)
    result.update(x+ext for x in CHILDREN for ext in ('.txt','.err','.json'))
    return result

def validate(record):
    need(set(record)=={'schema','result','module','measured_seconds','inputs','inventory','packet',
                       'structural_cross','independent_kernel','commands','files_sha256'},'record fields')
    need(record['schema']=='erdos-170-supplement-1' and record['module']==separate.MODULE
         and record['result']=='pass','result')
    logs=record['files_sha256']
    need(set(logs)==paths() and all(checksum(h) for h in logs.values()),'evidence list')
    inputs=record['inputs']
    need(inputs['mathematical_sources_sha256']==catalog.SOURCE and
         inputs['products_sha256']==logs['products.sha256']==identity.OBJECTS and
         inputs['vendor_sha256']==identity.VENDOR,'input manifest')
    identity.tools(tuple(inputs['platform'].split('-')),inputs['lean_sha256'],inputs['leanexport_sha256'])
    need(inputs['code_sha256']=={p.name:sha(p) for p in HERE.iterdir() if p.suffix in ('.py','.lean','.tsv')},
         'checker sources')
    need(inputs['nanoda_revision']==identity.REVISION and checksum(inputs['nanoda_record_sha256'])
         and checksum(inputs['nanoda_sha256']),'kernel build')
    audit=record['inventory']
    need(all(audit[k]==v for k,v in TOTALS.items()),'inventory totals')
    need(audit['axioms']==sorted(catalog.AXIOMS),'core axioms')
    need(audit['checked_signatures_sha256']==logs['checked-signatures.tsv']==catalog.SIGNATURES
         and logs['core.tsv']==catalog.CORE and logs['extra.tsv']==catalog.EXTRA,'declaration tables')
    need(len(audit['inventory_rejections'])==len({r[0] for r in audit['inventory_rejections']})==7,
         'adverse inventory tests')
    packet=record['packet']
    need(packet['decls']==sum(packet['kinds'].values())==67271 and packet['kinds']['axiom']==3
         and logs['export.txt']==packet['packet_sha256'],'export')
    need(set(packet['blocks'])==set(BLOCKS) and
         all(logs['index/'+k+'.bin']==v for k,v in packet['blocks'].items()) and
         packet['blocks']['strings']!=packet['blocks']['mutated'],'index')
    cross=record['structural_cross']
    need(re.fullmatch(r'CROSS PASS 67271 %d [1-9]\d*'%packet['expressions'],cross['pass_line'])
         and re.fullmatch(r'ALTERED NUMERAL REJECTED \S+ %d'%packet['altered_numeral'],cross['rejection']),
         'structural comparison')
    commands=record['commands']
    need(set(commands)==set(CHILDREN),'process list')
    for child in CHILDREN:
        result=commands[child]
        error=child in ('nanoda-type','nanoda-value')
        need(result['exit_code']==(101 if error else 0),'process result')
        need(logs[child+'.txt']==result['stdout_sha256'] and
             logs[child+'.err']==result['stderr_sha256'] and
             (logs[child+'.err']!=EMPTY)==error and logs[child+'.json']==encoded(result),'transcript')
    external=record['independent_kernel']
    need(external['binary_sha256']==inputs['nanoda_sha256'],'kernel identity')
    probe=packet['nanoda_probe']
    need(external['anchor']==probe['name'] and probe['type']!=probe['value'],'control theorem')
    for mode in MODES:
        reading=external[mode]
        supplied=packet['decls'] if mode=='full' else probe['count']
        path='export.txt' if mode=='full' else 'anchor-'+mode+'.ndjson'
        need(reading['rejection'] is (mode in ('type','value')) and
             reading['declarations_supplied']==supplied and reading['packet_sha256']==logs[path]
             and reading['config_sha256']==logs['nanoda-'+mode+'.config.json'],'kernel test')
        if not reading['rejection']:
            expected=hashlib.sha256(f'Checked {supplied} declarations with no errors\n'.encode()).hexdigest()
            need(logs['nanoda-'+mode+'.txt']==expected,'accepted transcript')
    need(len({external[m]['packet_sha256'] for m in MODES})==4,'distinct streams')
    need(len({external[m]['config_sha256'] for m in MODES[:-1]})==1,'same control settings')
    full=external['full']
    need(full['pp_roots']==195 and full['pp_axioms']==sorted(catalog.AXIOMS)
         and full['pp_sha256']==logs['types.txt'],'printed roots')
    need(logs['inputs.json']==encoded(inputs) and logs['inventory.json']==encoded(audit)
         and logs['index/index.json']==encoded(packet),'embedded summaries')

def controls(record):
    changes=[
        ('result','pass with warnings','result'),
        ('inputs.vendor_sha256',EMPTY,'input manifest'),
        ('inputs.leanexport_sha256',EMPTY,'tool identity'),
        ('inventory.catalogue',910,'inventory totals'),
        ('inventory.primary_closure',117737,'inventory totals'),
        ('inventory.union',119628,'inventory totals'),
        ('inventory.axioms',['propext','Quot.sound','Classical.choice','sorryAx'],'core axioms'),
        ('inventory.checked_signatures_sha256',EMPTY,'declaration tables'),
        ('packet.packet_sha256',EMPTY,'export'),
        ('structural_cross.rejection','unrelated exception','structural comparison'),
        ('commands.nanoda-full.exit_code',101,'process result'),
        ('commands.nanoda-type.exit_code',0,'process result'),
        ('independent_kernel.value.rejection',False,'kernel test'),
        ('independent_kernel.full.pp_roots',194,'printed roots'),
        ('independent_kernel.binary_sha256',EMPTY,'kernel identity'),
        ('files_sha256',{},'evidence list')
    ]
    tested=[]
    for field,replacement,reason in changes:
        mutated=deepcopy(record)
        parts=field.split('.')
        d=mutated
        for key in parts[:-1]:d=d[key]
        d[parts[-1]]=replacement
        try:validate(mutated)
        except ValueError as exc:
            need(str(exc)==reason,'unexpected rejection '+field)
            tested.append(field)
        else:raise ValueError('mutation accepted '+field)
    return tested

def raw(work,record):
    for name,value in record['files_sha256'].items():
        p=work/name
        need(p.resolve()==p and sha(p)==value,'evidence mismatch '+name)
    rows=(work/'cross.txt').read_text(encoding='utf-8').splitlines()
    need(rows[-1]==record['structural_cross']['pass_line'] and
         rows.count(record['structural_cross']['rejection'])==1,'rejected structural control')
    for mode in ('type','value'):
        message=(work/('nanoda-'+mode+'.err')).read_text(encoding='utf-8')
        need('assertion failed: self.def_eq(u, v)' in message,'definitional equality rejection')
    for mode in MODES:
        cfg=read(work/('nanoda-'+mode+'.config.json'))
        need(cfg['permitted_axioms']==sorted(catalog.AXIOMS) and
             cfg['unpermitted_axiom_hard_error'] is True and cfg['use_stdin'] is True,'axiom policy')
    spec=catalog.inventory()
    names=[n for n,(_,_,role,_) in spec.items() if role=='additional']
    need(cfg['pp_declars']==names,'selected roots')
    txt=(work/'types.txt').read_text(encoding='utf-8')
    need(re.findall(r'^(?:theorem|def|inductive) ([^\s{]+?)(?:\.\{[^}]*\})? ',txt,re.M)==names,
         'printed names')
    need(sorted(re.findall(r'^axiom ([^\s{]+?)(?:\.\{[^}]*\})? ',txt,re.M))==sorted(catalog.AXIOMS),
         'printed axioms')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    source=parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--work',type=Path)
    source.add_argument('--receipt',type=Path)
    args=parser.parse_args()
    file=args.receipt or (args.work/'report.json')
    report=read(file)
    validate(report)
    tested=controls(report)
    if args.work:raw(args.work.resolve(),report)
    level='with local evidence' if args.work else 'compact record only'
    print('SUPPLEMENT RECORD PASS',level,len(tested),'rejected alterations',sha(file))

if __name__=='__main__':
    main()
