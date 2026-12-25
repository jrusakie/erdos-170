"""Generate and compile a separate Lean 4.36 solution from the verified 4.24 inputs.

The original official file is not imported. Its three placeholders are replaced,
and supporting statements and proofs are inserted. No change to either upstream
tree. See the accompanying reproducibility guide.
"""
from pathlib import Path
import json,os,sys,subprocess,re,hashlib,time
from recover import expected,sha,need,base
FC='FormalConjectures.ErdosProblems.170'
quoted='FormalConjectures.ErdosProblems.«170»'
def once(s,a,b):
    need(s.count(a)==1,'not a unique replacement '+a[:120])
    return s.replace(a,b)
def local(module):
    return (base/'Ruler170'/(module+'.lean')).read_text(encoding="utf-8")
def section(name,start):
    s=local(name)
    return s[s.index(start):].split('\n#print axioms')[0].strip()
def complete():
    src=(base/'upstream/170.lean.txt').read_bytes()
    need(sha(src)=='83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011','reference')
    src=src.decode()
    s=once(src,'module\n','''-- Changes for this edition: fill the three holes, add supporting lemmas and imports.
-- Proofs use the verified anonymous transfer theorem and the signed integer formula.
module
''')
    s=once(s,'public import FormalConjecturesUtil','''public import FormalConjecturesUtil
public import Ruler170.Digits
public import Ruler170.Refine
public import Ruler170.Witness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc''')
    slot=section('Statement','/-- The upstream question')
    identify=section('Identification','namespace Erdos170')
    answer=section('Answer','noncomputable def erdos170.answer')
    main='lemma erdos170 : Filter.Tendsto'
    # Keep the original question header verbatim.
    header,body=answer[answer.index(main):].split(' := by\n',1)
    need(header+' := by sorry' in src,'main statement')
    s=once(s,'def erdos170.answer : ℝ := sorry',slot+'\n\n'+identify+
        '\n\nnamespace Erdos170\n\n'+answer[:answer.index(main)].strip())
    s=once(s,header+' := by sorry',header+' := by\n'+body+'\n\n'+
        section('Comparison','namespace Ruler170.Example')+'\n\n'+
        section('Leech','namespace Ruler170.Leech').split('\nnamespace Erdos170')[0].strip()+
        '\n\nnamespace Erdos170')
    leech=section('Leech','theorem erdos170.in_bounds')
    marker='lemma erdos170.existing_bounds'
    s=once(s,'/-- The existence of the limit',leech[:leech.index(marker)].strip()+
           '\n\n/-- The existence of the limit')
    hdr,proof=leech[leech.index(marker):].split(' :=\n',1)
    need(hdr+' := by sorry' in src,'existing bounds')
    s=once(s,hdr+' := by sorry\n\nend Erdos170',hdr+' :=\n'+proof)
    need('sorry' not in s and s.count('namespace Erdos170')==s.count('end Erdos170'),'holes')
    for decl in ['Erdos170.erdos170','Erdos170.erdos170.answer','Erdos170.erdos170.effective',
                 'Erdos170.minimum_eq','Erdos170.erdos170.existing_bounds',
                 'Erdos170.erdos170.variational','Ruler170.Unrestricted.exclusion']:
        s+='\n#print axioms '+decl
    return s+'\n'

def convert(name,s):
    if name in (FC,'Ruler170.Attainment','Ruler170.RateSteps','Ruler170.Rate'):return s
    imports=list(re.finditer(r'^import \S+.*$',s,re.M))
    need(imports,'no imports '+name)
    cut=imports[-1].end()
    h=re.sub(r'^import ',r'public import ',s[:cut],flags=re.M)
    h=once(h,'public import '+imports[0].group()[7:],
      'module\n\npublic import '+imports[0].group()[7:])
    s=h+'\n\n@[expose] public section'+s[cut:]
    s=re.sub(r'^private (?=(?:noncomputable )?(?:def|abbrev|structure) )','',s,flags=re.M)
    s=re.sub(r'\b(integrable|integral|continuous)_finset_sum\b',r'\1_finsetSum',s)
    # The unqualified order lemmas now name the argument that changes.
    s=re.sub(r'(?<!\.)\badd_le_add_(left|right)\b',
             lambda m:'add_le_add_'+('left' if m[1]=='right' else 'right'),s)
    s=s.replace('Measure.finset_sum_apply','Measure.finsetSum_apply')
    s=s.replace('Polynomial.finset_sum_coeff','Polynomial.finsetSum_coeff')
    s=s.replace('Finsupp.finset_sum_apply','Finsupp.finsetSum_apply')
    s=s.replace("mul_le_mul_left'",'mul_le_mul_right')
    if name=='OccupancyPolynomial':
        s=s.replace('derivative ℝ (','derivative (')
    if name=='Ruler170.Packed':
        s=s.replace('      dsimp only at he\n','').replace('    dsimp only at hh\n','')
    if name.startswith('Ruler170.') or name=='Ruler170':
        s=s.replace('public import Ruler170.Answer','public import '+quoted)
        s=s.replace('public import Ruler170.Leech','public import '+quoted)
    return s

def patch(name,s):
    # Local, exact replacements. No proof step is deferred.
    fixes=json.loads((base/'checks/port-fixes.json').read_text(encoding="utf-8"))
    for a,b in fixes.get(name,[]):s=once(s,a,b)
    return s

def rate_steps(tree):
    """Reuse the two mathematical arguments after the existential choices.
    Keep the displayed block and threshold as explicit inputs to the conclusions.
    """
    s=(base/'native/RateSteps.lean.in').read_text(encoding="utf-8")
    a=tree['DensePeriods'].split('theorem dense_periods',1)[1]
    a=a[a.index('  have jpos :'):a.index('/-- Ordinary representatives')].strip('\n')
    a=once(a,'  filter_upwards [eventually_ge_atTop ((2*(j^8+2))^2*b^m)] with X hX',
        '''  have hbx : b ≤ (j+1)^16 := by
    have hu := (mem_range.mp hpR).le
    exact (Nat.mul_le_mul ((Nat.sub_le ..).trans hu) hu).trans_eq (by ring)
  have hX' : (2*(j^8+2))^2*b^m ≤ X :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbx m)).trans hX''')
    a=once(a,'coarse_factor (b^m) j X (pow_pos bp _) hX',"coarse_factor (b^m) j X (pow_pos bp _) hX'")
    b=tree['AllSpans'].split('theorem eventually_product',1)[1]
    b=b[b.index('  have hlarge :='):b.index('private def seedCosts')].strip('\n')
    s=once(s,'  -- INSERT DENSE TAIL',a)
    return once(s,'  -- INSERT ALL-SPANS TAIL',b)

def inputs(tree):
    table={}
    for file,h in expected().items():
        if not file.endswith('.lean'):continue
        raw=(tree/file).read_bytes()
        need(sha(raw)==h,'4.24 input '+file)
        name=file.removeprefix('exact-constant/').removesuffix('.lean').replace('/','.')
        table[name]=raw.decode()
    for module in ('Algorithm','Arithmetic','Beginning','Bounds','Digits','Packed','Witness','Refine','Polynomial','Controls'):
        table['Ruler170.'+module]=local(module)
    table[FC]=complete()
    table['Ruler170.RateSteps']=rate_steps(table)
    table['Ruler170.Rate']=(base/'native/Rate.lean').read_text(encoding="utf-8")
    table['Ruler170.Attainment']=(base/'native/Attainment.lean').read_text(encoding="utf-8")
    table['Ruler170']='import Ruler170.Polynomial\nimport Ruler170.Controls\nimport Ruler170.Beginning\nimport Ruler170.Attainment\nimport Ruler170.Rate\n\n/-! Native solution and controls. -/\n'
    return table

def generate(tree,out):
    d=inputs(tree)
    seen=set()
    ordered={}
    def request(name):
        if name in seen:return
        seen.add(name)
        s=patch(name,convert(name,d[name]))
        need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',s),
              'unsafe token in '+name)
        deps=re.findall(r'^public import ([^\s]+)',s,re.M)
        direct=[n.replace(quoted,FC) for n in deps if not n.startswith('Mathlib')
                and n!='FormalConjecturesUtil']
        for n in direct:request(n)
        rel=Path(*name.split('.')).with_suffix('.lean')
        f=out/'src'/rel
        f.parent.mkdir(exist_ok=True,parents=True)
        if not f.exists() or f.read_bytes()!=s.encode():f.write_bytes(s.encode())
        ordered[name]=(rel,direct)
    request('Ruler170')
    return ordered

def build(tree,out,lean,targets,reuse=False):
    out=out.resolve()
    lib=out/'lib'
    logs=out/'logs'
    logs.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(lib)+os.pathsep+os.environ['LEAN_PATH'],
             LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1')
    lean=Path(lean).resolve()
    version=subprocess.check_output([lean,'--version'],text=True,env=env)
    need('version 4.36.0' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,
         'wrong Lean 4.36 toolchain')
    if not reuse:need(not lib.exists(),'use a clean output directory')
    ordered=generate(tree,out)
    active=set()
    def mark(n):
        if n in active:return
        active.add(n)
        for k in ordered[n][1]:mark(k)
    for n in targets or ['Ruler170']:mark(n)
    print('PORT MODULES',len(ordered),'ACTIVE',len(active),flush=True)
    keys={}
    failed=set()
    blocked=set()
    for name,(rel,deps) in ordered.items():
        if name not in active:continue
        if any(n in failed or n in blocked for n in deps):
            blocked.add(name)
            continue
        dest=lib/rel.with_suffix('.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        stamp=logs/(name+'.sum')
        log=logs/(name+'.log')
        keys[name]=sha((out/'src'/rel).read_bytes()+version.encode()+
            ''.join(keys[k] for k in deps).encode())
        if (reuse and dest.exists() and log.exists() and stamp.exists() and
            stamp.read_text()==keys[name]):continue
        stamp.write_text('pending')
        start=time.monotonic()
        with log.open('wb') as l:
            r=subprocess.run([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                '-o',dest,rel],cwd=out/'src',env=env,stdout=l,stderr=subprocess.STDOUT,timeout=180)
        text=log.read_text(encoding="utf-8")
        if r.returncode or re.search(r'PANIC|sorryAx|declaration uses .sorry.|error:|uncaught exception',text):
            print('FAIL',name,'exit',r.returncode,'errors',text.count('error:'),flush=True)
            failed.add(name)
            continue
        need(dest.exists() and dest.stat().st_size>0,'output '+name)
        stamp.write_text(keys[name])
        print('BUILT',name,round(time.monotonic()-start,1),'s',text.count('warning:'),'warnings',flush=True)
    if failed or blocked:
        print('FAILURES',sorted(failed),'blocked',len(blocked))
        sys.exit(1)
    print('PORT PASS',len(active),flush=True)
if __name__=='__main__':
    args=sys.argv[4:]
    build(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3],
          [s for s in args if s!='--reuse'],reuse='--reuse' in args)
