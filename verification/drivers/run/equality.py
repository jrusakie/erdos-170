"""Private external controls only. All terms for equality are already required roots."""
from control import *
if __name__=='__main__':
    lock=batchlock()
    prerequisite()
    token,choice=sys.argv[1:]
    names={'Equality':'66231085c45a7a39dae43735d28b2061e55f5e37fc2e30fcb80289653e63fa85',
           'RejectedEquality':'ac6a6bc428aef19dcc175f7268401d78c5e18a37d364c2e7ff9e64e9911e01d5'}
    file=B/'companion'/(choice+'.lean')
    same(sha(file),names[choice],'equality control')
    tag='gates/'+token+'-'+choice
    neg=(choice=='RejectedEquality')
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false',file.name],cwd=file.parent,expect=int(neg))
    s=readlog(tag)
    if neg:
        errs=re.findall(r'^RejectedEquality\.lean:(\d+):\d+: error: (.+)$',s,re.M)
        need([int(i) for i,_ in errs]==[36,43] and all('mismatch' in a.lower() for _,a in errs)
             and 'minimizers' in s and 'ncard' in s and s.count('error:')==2 and 'warning:' not in s and 'sorryAx' not in s,('wrong rejection',errs))
    else:
        clean_text(s,'closed two by substitution')
        rows=printed_axioms(s)
        same([n for n,_ in rows],['EqualityAudit.two_minimizers','EqualityAudit.cardinal'],'equality')
        need(all(set(x)==STANDARD for _,x in rows),'equality axioms')
    put(log(tag+'.pass','json'),dict(when=utc(),which=choice,tag=tag,ledger=sha(E/'compiled.ndjson'),
         proof=sha(E/'plan.json'),verification=sha(__file__),common=sha(B/'control.py'),supervisor=sha(B/'guard.py'),
         inputs=names[choice],receipt=sha(log(tag,'json'))))
    print('PASS',choice,flush=True)
