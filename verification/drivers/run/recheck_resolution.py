"""Repeat the actual name-to-file comparison at the end on the same module inventory."""
from official_single import *
from resolution import argof,view
def main(token):
    lock=batchlock()
    prerequisite()
    binding=confirm_resolution(True)
    first=get(E/'resolution-pass.json')
    match={}
    for n,r in first['trials'].items():
        prior=verify_receipt(r['tag'])
        tag='resolution/'+token+'-'+n
        src=B/'companion/CheckResolution.lean'
        cmd=[BIN/'lean','-j1','-DElab.async=false','--run',src,E/'resolution.tsv',argof(n)]
        paths=view(n)
        run(tag,cmd,paths)
        now=verify_receipt(tag)
        for k in ('argv','cwd','environment','stdout_sha','supervisor','exit','stop'):
            same(now[k],prior[k],(n,k))
        match[n]=dict(tag=tag,sha=sha(log(tag,'json')),printed=now['stdout_sha'])
        print('MATCH',n,round(now['elapsed'],2),flush=True)
    put(E/'resolution-end.json',dict(utc=utc(),initial=binding,records=match,script=sha(__file__)))
if __name__=='__main__':main(*sys.argv[1:])
