#!/usr/bin/env python3
"""Check the supplementary declaration inventory in a compiled project.

The primary review separately authenticates the dependencies and Nanoda
build, checks the primary packet and replays the project from scratch.
"""
import argparse
from pathlib import Path
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import catalog
from execute import Runner,need,sha,write_json
import packet
import identity
import separate
import receipt

def bind(project,vendor,toolchain,binary,spec,output=None):
    files={f.name:sha(f) for f in HERE.iterdir() if f.suffix in ('.py','.lean','.tsv')}
    selected=identity.platform_input(toolchain,binary)
    products=identity.objects(project)
    if output is not None:
        with output.open('xb') as f:
            f.write(products)
    return dict(mathematical_sources_sha256=catalog.sources(project,spec),
                products_sha256=identity.OBJECTS,vendor_sha256=identity.vendor_digest(vendor),
                code_sha256=files,**selected)

def run(project,vendor,work,toolchain,nanoda):
    started=time.monotonic()
    need(not any(work.is_relative_to(path) for path in (project,vendor,toolchain,HERE)),
         'work directory must be separate from the inputs')
    work.mkdir(parents=True,exist_ok=True)
    need(not any(work.iterdir()),'work directory must be empty')
    spec=catalog.inventory()
    initial=bind(project,vendor,toolchain,nanoda,spec,work/'products.sha256')
    write_json(work/'inputs.json',initial)
    r=Runner(project,vendor,toolchain,work)
    out,err=r.run('capture',[toolchain/'bin/lean','-j1','-DElab.async=false','--run',HERE/'Capture.lean',
                             HERE/'targets.tsv',work])
    need(not err.stat().st_size,'unexpected capture diagnostics')
    inventory=catalog.verify_capture(work,spec)
    write_json(work/'inventory.json',inventory)
    roots=[n for n,(_,_,role,_) in spec.items() if role=='additional']
    path,err=r.run('export',[toolchain/'bin/leanexport',separate.MODULE,'--',*roots])
    need(not err.stat().st_size,'unexpected export diagnostics')
    index=packet.prepare(path,work/'index',work/'extra.tsv',spec)
    need(index['packet_sha256']==r.records['export']['stdout_sha256'],'export input')
    cross=separate.cross(r,toolchain,work/'index',index)
    checks=separate.independent(r,nanoda,path,index,spec)
    need(checks['binary_sha256']==initial['nanoda_sha256'],'unexpected checker')
    need(bind(project,vendor,toolchain,nanoda,spec)==initial,'input changed')
    need(catalog.verify_capture(work,spec)==inventory,'changed inventory')
    separate.check_index(work/'index',index)
    logs={f.relative_to(work).as_posix():sha(f) for f in work.rglob('*')
          if f.is_file() and not f.is_relative_to(r.home)}
    for tag,rec in r.records.items():
        need(logs[tag+'.txt']==rec['stdout_sha256'] and logs[tag+'.err']==rec['stderr_sha256'],
             'changed transcript '+tag)
    report=dict(schema='erdos-170-supplement-1',result='pass',module=separate.MODULE,
                measured_seconds=round(time.monotonic()-started,3),
                inputs=initial,inventory=inventory,packet=index,structural_cross=cross,
                independent_kernel=checks,commands=r.records,files_sha256=logs)
    receipt.validate(report)
    need(len(receipt.controls(report))==16,'report controls')
    receipt.raw(work,report)
    write_json(work/'report.json',report)
    print('SUPPLEMENT PASS 911 170 195 119629',sha(work/'report.json'),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('project','vendor','work','toolchain','nanoda'):
        parser.add_argument('--'+name,required=True,type=lambda s:Path(s).expanduser().resolve())
    run(**vars(parser.parse_args()))

if __name__=='__main__':
    main()
