"""Private equivalence check for the lower-storage reader, separate from the root theorem."""
from control import *
if __name__=='__main__':
    token,source=sys.argv[1:]
    lock=batchlock()
    prerequisite()
    expected={'StreamAudit':'0105f1030f04b2d202d74f1df27feabd558cae857795d59e410de39b53687fc9'}
    f=B/'companion'/(source+'.lean')
    same(sha(f),expected[source],'streaming control')
    tag='gates/'+token+'-StreamAudit'
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false',f.name],cwd=f.parent)
    s=readlog(tag);clean_text(s,'streaming')
    rows=printed_axioms(s)
    same([n for n,_ in rows],['Ruler170.Streaming.'+v for v in
       ('grouped_eq','scalar_eq','sumPairs_eq','atZero_eq','read_eq','accurate','complete','Reduced.sum_rel','Reduced.Scales.test','Reduced.reader_eq','Reduced.accurate','Reduced.complete')],'reader coverage')
    need(all(set(x)<=STANDARD for _,x in rows),'nonstandard premise')
    put(log(tag+'.pass','json'),dict(when=utc(),which='StreamAudit',tag=tag,ledger=sha(E/'compiled.ndjson'),
         proof=sha(E/'plan.json'),verification=sha(__file__),common=sha(B/'control.py'),supervisor=sha(B/'guard.py'),
         inputs=sha(f),receipt=sha(log(tag,'json')),dependency_of_limit=False,performance_measured=False))
    print('PASS',source,flush=True)
