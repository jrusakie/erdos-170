#!/usr/bin/env python3
"""Check rejection of damaged short-route records. Operate on isolated copies."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from fast import digest, encode, require, stage_files, verify


def main():
    source=Path(sys.argv[1]).resolve()
    inputs=stage_files(None)
    verify(json.loads((source/'report.json').read_bytes()),source,inputs)
    trials=[
        ('inputs','input hashes'),
        ('truncated','log hash bernstein'),
        ('rehashed','missing marker REJECTED exact cone budget'),
        ('chronology','time bernstein'),
        ('omitted','stage count'),
        ('command','command bernstein'),
        ('failed','command bernstein')]
    for mode,cause in trials:
        with tempfile.TemporaryDirectory() as where:
            target=Path(where)/'records'
            shutil.copytree(source,target)
            file=target/'report.json'
            report=json.loads(file.read_bytes())
            row=next(z for z in report['stages'] if z['name']=='bernstein')
            log=target/'bernstein.log'
            if mode=='inputs':
                modified=dict(inputs)
                modified['checks/bernstein_verify.c']='0'*64
                (target/'inputs.json').write_bytes(encode(modified))
                report['inputs_sha256']=digest(encode(modified))
            elif mode=='truncated':
                log.write_bytes(log.read_bytes()[:-1])
            elif mode=='rehashed':
                b=log.read_bytes().replace(b'REJECTED exact cone budget',b'no such test')
                log.write_bytes(b)
                row.update(sha256=digest(b),bytes=len(b))
            elif mode=='chronology':
                row['utc_start']=report['utc_start']
            elif mode=='omitted':
                report['stages'].remove(row)
            elif mode=='command':
                row['command'].remove('--controls')
            elif mode=='failed':
                row['exit']=1
            file.write_bytes(encode(report))
            try:
                verify(report,target,inputs)
            except ValueError as e:
                require(str(e)==cause,'wrong rejection '+str(e))
                print('REJECTED',mode,cause)
            else:
                raise ValueError('mutation accepted '+mode)
    print('FAST RECORD CONTROLS PASS',len(trials),'mutations')


if __name__=='__main__':
    main()
