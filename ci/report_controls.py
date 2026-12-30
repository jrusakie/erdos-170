#!/usr/bin/env python3
"""Exercise the offline report reader on a genuine record and damaged copies."""
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from facts import need,enc
from report import check,load,describe_bytes


def main():
    source=Path(sys.argv[1]).resolve()
    check(source)
    master=load(source/'report.json')
    last=master['order'][-1]
    need(last.startswith('fresh-'),'fresh phase missing')
    cases=[
        ('empty','empty file lean/'+last+'.log'),
        ('damage','changed evidence'),
        ('truncated','incomplete log '+last),
        ('aliased','fresh invocation '+last.removeprefix('fresh-')),
        ('merged','merged log verify.log'),
        ('version','use the matching verification kit'),
        ('skipped','phase sequence')]
    for mode,cause in cases:
        with tempfile.TemporaryDirectory() as where:
            target=Path(where)/'records'
            shutil.copytree(source,target)
            name=target/'report.json'
            info=load(name)
            raw=target/'lean'/(last+'.log')
            def update(path):
                info['evidence'][path.relative_to(target).as_posix()]=describe_bytes(path)
            if mode=='empty':
                raw.write_bytes(b'')
            elif mode=='damage':
                raw.write_bytes(raw.read_bytes().replace(b'COMMAND ',b'COMMAND_'))
            elif mode=='truncated':
                raw.write_bytes(raw.read_bytes().split(b'END PASS')[0])
                update(raw)
            elif mode=='aliased':
                raw.write_bytes(raw.read_bytes().replace(b'--fresh',b'--other'))
                update(raw)
                meta=raw.with_suffix('.json')
                row=load(meta)
                row.update(describe_bytes(raw))
                meta.write_text(enc(row))
                update(meta)
            elif mode=='merged':
                p=target/'verify.log'
                p.write_bytes(p.read_bytes()[:-1])
                update(p)
            elif mode=='version':
                p=target/'measurement-sources.sha256'
                p.write_bytes(p.read_bytes()+b'\n')
                update(p)
            elif mode=='skipped':
                p=target/'lean/status.tsv'
                p.write_bytes(b''.join(p.read_bytes().splitlines(keepends=True)[:-1]))
                update(p)
            name.write_text(enc(info))
            try:
                check(target)
            except ValueError as exc:
                need(str(exc)==cause,'wrong rejection '+str(exc)+' for '+mode)
                print('REJECTED',mode,cause)
            else:
                raise ValueError('damage accepted '+mode)
    print('REPORT ADVERSARIAL PASS',len(cases),'altered records')


if __name__=='__main__':
    main()
