"""Verify the NDJSON export and both rejection controls with Nanoda.

The control prefix is an initial segment of the actual export, ending at
a complete declaration. The genuine prefix must pass. The entire export
contains every logical declaration in the project and its dependencies.
"""
from pathlib import Path
import json,os,re,subprocess,sys,hashlib,time
from graph import require,roots,allowed,digest,main
initial=['Ruler170.Arithmetic.bit_eq','Erdos170.trivial_ruler_is_perfect']
printNames=[main,main+'.answer',main+'.effective',main+'.explicit',main+'.existing_bounds',
    main+'.rationals','Erdos170.mem_exact','Erdos170.at_zero','Short170.all_spans','Short170.convergence',
    'Erdos170.finite_floor','Short170.above','Short170.below','Short170.offers','Short170.effective_offer',
    'AutocorrRulers.Tower.erdos_170_autocorrelation_bound','Short170.price','Ruler170.start',
    'Ruler170.Arithmetic.delta','Ruler170.Arithmetic.tally','Ruler170.digit','Ruler170.numerator']
def export(tool,graph,out,top='Short170'):
    first=initial
    ns=(graph/'local.txt').read_text(encoding="utf-8").splitlines()
    require(len(ns)==len(set(ns)) and set(first+[n for k,n in roots])<=set(ns),
            'incomplete export input')
    args=[tool,top,'--',*first,*sorted(set(ns)-set(first))]
    print('EXPORT INPUTS',len(ns),'TOOL',digest(tool),flush=True)
    env=dict(os.environ,LEAN_ABORT_ON_PANIC='1',LEAN_NUM_THREADS='1')
    start=time.monotonic()
    with (out/'main.ndjson').open('xb') as f, (out/'export.err').open('xb') as g:
        p=subprocess.run(args,stdout=f,stderr=g,env=env,timeout=600)
    require(p.returncode==0 and (out/'export.err').stat().st_size==0,'exporter failure')
    print('EXPORTED',round(time.monotonic()-start,1),'s',(out/'main.ndjson').stat().st_size,'bytes',flush=True)

def decls(x):
    if 'inductive' in x:
        for group,kind in [('types','ind'),('ctors','ctor'),('recs','rec')]:
            for o in x['inductive'][group]:
                yield kind,o
        return
    require(len(x)==1,'bad declaration')
    (k,v),=x.items()
    require(k in ('thm','opaque','def','axiom','quot'),'unknown format '+k)
    yield ('postulate' if k=='axiom' else k),v

def audit(graph,out):
    expected={n:k for n,m,k in [r.split('\t') for r in
                 (graph/'nodes.tsv').read_text(encoding="utf-8").splitlines()]}
    names={0:''}
    actual={}
    prior={}
    size=0
    prefixCount=0
    count=0
    sha=hashlib.sha256()
    with (out/'main.ndjson').open('rb') as f:
        for i,line in enumerate(f):
            sha.update(line)
            size+=len(line)
            if i==0:
                meta=json.loads(line)['meta']
                require(meta['format']['version']=='3.1.0' and
                    meta['lean']=={'githash':'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',
                        'version':'4.36.0'},'wrong versions')
                continue
            if b'"ie":' in line:
                count+=1
                continue
            if b'"il":' in line: continue
            x=json.loads(line)
            if 'in' in x:
                k=x.get('str',x.get('num'))
                pre=names[k['pre']]
                name=str(k.get('str',k.get('i')))
                if 'str' in x and name.isdecimal():name='«'+name+'»'
                require(x['in'] not in names,'duplicate name ID')
                names[x['in']]=pre+'.'+name if pre else name
                continue
            for kind,o in decls(x):
                n=names[o['name']]
                require(n not in actual,'duplicate declaration '+n)
                require(not o.get('isUnsafe',False) and o.get('safety','safe')=='safe','unsafe '+n)
                actual[n]=kind
                if kind=='postulate': require(n in allowed,'forbidden axiom '+n)
                if n==initial[0]:
                    require(not prior and kind=='thm','invalid initial control')
                    prior=o
                if n==initial[1]:
                    require(not prefixCount and kind=='thm' and prior,'control order')
                    prefixCount=len(actual)
                    require(size<100_000_000,'prefix larger than expected')
                    with (out/'main.ndjson').open('rb') as pre: raw=pre.read(size-len(line))
                    (out/'positive.ndjson').write_bytes(raw+line)
                    for tag,field in [('wrongtype','type'),('wrongproof','value')]:
                        bad=json.loads(line)
                        require(prior[field]!=o[field],'vacuous mutation')
                        bad['thm'][field]=prior[field]
                        last=json.dumps(bad,separators=(',',':'),sort_keys=True).encode()+b'\n'
                        (out/(tag+'.ndjson')).write_bytes(raw+last)
                        print('CONTROL',n,tag,field,o[field],'to',prior[field],initial[0])
    require(prefixCount and count,'empty or truncated export')
    (out/'nanoda-names.tsv').write_text(''.join(n+'\t'+k+'\n' for n,k in
        sorted(actual.items())),encoding="utf-8")
    print('NDJSON',sha.hexdigest(),'DECLARATIONS',len(actual),'EXPRS',count)
    require(set(actual)==set(expected),f'only in Lean {sorted(set(expected)-set(actual))[:12]}, '
             f'only in export {sorted(set(actual)-set(expected))[:12]}')
    require(expected==actual,'kind mismatch')
    require(all(actual.get(n)==k for k,n in roots),'missing theorem or definition')
    require({n for n,k in actual.items() if k=='postulate'}==allowed,'axiom mismatch')
    print('IDENTICAL inventories',len(actual),len(roots),'roots',flush=True)
    return prefixCount,len(actual)


def validate_headers(pretty,pp):
    # Nanoda also prints universe parameters as .{u_1,...}. Check the
    # declaration headers, not references inside other statements.
    pat=r'^(?:theorem|def) ([^\s{]+?)(?:\.\{[A-Za-z0-9_, ]+\})? '
    observed=re.findall(pat,pretty,re.MULTILINE)
    require(observed==pp,'wrong pretty-printed declaration sequence '+repr(observed))

def run_one(bin,out,tag,num,pp,positive):
    cfg={'export_file_path':tag+'.ndjson','use_stdin':False,'num_threads':1,
         'stack_size_bytes':536870912,'permitted_axioms':sorted(allowed),
         'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
         'print_success_message':True,'pp_output_path':tag+'.pp','pp_declars':pp,
         'pp_to_stdout':False,'pp_options':{'all':False,'explicit':False,'universes':False,
         'notation':True,'proofs':False,'indent':2,'width':140,'declar_sep':'\n\n'}}
    data=out/(tag+'.json')
    data.write_text(json.dumps(cfg,sort_keys=True,indent=2)+'\n',encoding="utf-8")
    ppfile=out/(tag+'.pp')
    ppfile.write_text('',encoding="utf-8")
    print('START',tag,num,flush=True)
    t=time.monotonic()
    p=subprocess.run([bin.resolve(),data.name],cwd=out,env=dict(os.environ,RUST_BACKTRACE='0'),
                     text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    (out/(tag+'.log')).write_text(p.stdout,encoding="utf-8")
    print(tag,'exit',p.returncode,round(time.monotonic()-t,1),'s',p.stdout[:350].strip(),flush=True)
    if positive:
        require(p.returncode==0 and p.stdout.strip()==f'Checked {num} declarations with no errors',
                'unexpected checker output '+tag)
        pretty=ppfile.read_text(encoding="utf-8")
        validate_headers(pretty,pp)
    else:
        require(p.returncode!=0 and 'assertion failed: self.def_eq(u, v)' in p.stdout,
                'failed to reject altered declaration '+tag)

def check(bin,graph,out):
    print('NANODA',digest(bin))
    small,n=audit(graph,out)
    run_one(bin,out,'positive',small,initial,True)
    for t in ('wrongtype','wrongproof'): run_one(bin,out,t,small,initial,False)
    run_one(bin,out,'main',n,printNames,True)
    print('NANODA PASS',n,len(roots))

def verify(bin,graph,out,exporter):
    out.mkdir(parents=True,exist_ok=False)
    export(exporter,graph,out)
    check(bin,graph,out)
