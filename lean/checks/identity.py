#!/usr/bin/env python3
"""Check an independent one-declaration export, then mutate its codomain only."""
import json
from pathlib import Path
import sys
from audit import LEAN,need,run_checker

def main(folder,checker):
    raw=(folder/'Identity.ndjson').read_bytes().splitlines(keepends=True)
    records=[json.loads(line) for line in raw]
    need(records[0]['meta']['lean']==LEAN,'identity toolchain')
    need([x['thm'] for x in records if 'thm' in x]==[records[-1]['thm']],'one theorem')
    thm=records[-1]['thm']
    names={x['in']:x['str']['str'] for x in records if 'str' in x}
    terms={x['ie']:x for x in records if 'ie' in x}
    need(names[thm['name']]=='kernelIdentity','identity name')
    # Under P, Q, h:P, indices 2 and 1 designate P and Q.
    typ=thm['type']
    proof=thm['value']
    for name in ('P','_Q'):
        f=terms[typ]['forallE']
        lam=terms[proof]['lam']
        need(terms[f['type']]['sort']==0 and f['type']==lam['type'] and names[f['name']]==name,
             'proposition binders')
        typ,proof=f['body'],lam['body']
    arrow=terms[typ]['forallE']
    fn=terms[proof]['lam']
    need(terms[fn['body']]['bvar']==0 and terms[arrow['body']]['bvar']==2 and
         terms[arrow['type']]['bvar']==1 and fn['type']==arrow['type'],'identity type and proof')
    code,output=run_checker(checker,folder,folder,'identity',raw)
    need(code==0 and output=='Checked 1 declarations with no errors','P -> P rejected: '+output)
    # Reuse an existing reference, so the change affects just one field.
    arrow['body']=arrow['type']
    changed=[json.dumps(d,separators=(',',':')).encode()+b'\n' if d.get('ie')==typ else line
             for d,line in zip(records,raw)]
    need(sum(a!=b for a,b in zip(raw,changed))==1,'one changed line')
    (folder/'Changed.ndjson').write_bytes(b''.join(changed))
    code,output=run_checker(checker,folder,folder,'identity-wrong',changed)
    need(code!=0 and 'assertion failed: self.def_eq(u, v)' in output,'P -> Q rejection reason: '+output)
    print('IDENTITY KERNEL PASS P -> P accepted and P -> Q rejected by definitional equality')

if __name__=='__main__':
    main(Path(sys.argv[1]),sys.argv[2])
