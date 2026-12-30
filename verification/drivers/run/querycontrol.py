"""Private checks on the two implications in Note 432, outside the 2744-module proof."""
from control import *
if __name__=='__main__':
    token,source=sys.argv[1:]
    lock=batchlock()
    prerequisite()
    expected={'SecantAudit':'2a2d0df02ef20a2934abf1ffcfca8469918dfb0cce566fe87ad076b206c92857'}
    f=B/'companion'/(source+'.lean')
    same(sha(f),expected[source],'auxiliary lemmas')
    tag='gates/'+token+'-SecantAudit'
    checked(tag,[BIN/'lean','-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false',f.name],cwd=f.parent)
    s=readlog(tag);clean_text(s,'secant')
    rows=printed_axioms(s)
    same([n for n,_ in rows],['SecantAudit.'+v for v in ('down_error','chord','step','accepted_proposal')],'auxiliary coverage')
    need(all(set(x)<=STANDARD for _,x in rows),'nonstandard premise')
    put(log(tag+'.pass','json'),dict(when=utc(),which='SecantAudit',tag=tag,ledger=sha(E/'compiled.ndjson'),
         proof=sha(E/'plan.json'),verification=sha(__file__),common=sha(B/'control.py'),supervisor=sha(B/'guard.py'),
         inputs=sha(f),receipt=sha(log(tag,'json')),antecedents='expansion, enclosure and uniform errors',dependency_of_limit=False))
    print('PASS',source,flush=True)
