"""Freeze the local declarations and detect changed questions before running Lean."""
from pathlib import Path
import json,re,hashlib
official='83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011'
manifest='8bfc8cf0ccf27b240336e679a79e5e3105b58eee466f9d73cc5a87699e5e1ea0'
def require(ok,msg):
    if not ok: raise ValueError(msg)
def read(p):return p.read_text(encoding='utf-8')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def inputs(root):
    return [root/'Short170.lean',*sorted((root/'Short170').glob('*.lean')),
            *sorted((root/'AutocorrRulers').glob('*.lean'))]
def inspect(root):
    files=inputs(root)
    require(len(files)==27 and len(list((root/'AutocorrRulers').glob('*.lean')))==9,'module count')
    mods=[]
    names=[]
    for f in files:
        p=f.relative_to(root)
        mod='.'.join(p.with_suffix('').parts)
        mods.append(mod)
        ns=[]
        s=read(f)
        require(not re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial)\b|'
                  r'^(?:macro|elab|initialize|#eval|run_tac)\b',s,re.M),'unexpected feature '+str(p))
        for no,line in enumerate(s.splitlines(),1):
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            elif line.startswith('end ') and ns and line.split()[1]==ns[-1]:
                ns.pop()
            m=re.match(r'(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive) ([^\s:({\[]+)',line)
            if not m:continue
            kind={'theorem':'thm','lemma':'thm','abbrev':'def','def':'def',
                  'structure':'ind','inductive':'ind'}[m[1]]
            names.append((kind,'.'.join([*ns,m[2]]),p.as_posix(),str(no)))
        require(not ns,'namespace stack '+str(p))
    require(len(set(n for k,n,p,l in names))==len(names),'duplicate name')
    discovered=set()
    def descend(name):
        require(name in mods,'missing import '+name)
        if name in discovered:return
        discovered.add(name)
        s=read(root/Path(*name.split('.')).with_suffix('.lean'))
        for dep in re.findall(r'^(?:public )?import (?:all )?(\S+)$',s,flags=re.M):
            if dep=='FormalConjecturesUtil' or dep.startswith('Mathlib.'):continue
            descend(dep)
    descend('Short170')
    require(discovered==set(mods),'unimported module')
    return {'modules.txt':''.join(n+'\n' for n in mods),
            'roots.tsv':''.join(k+'\t'+n+'\n' for k,n,_,_ in names),
            'lines.tsv':'kind\tdeclaration\tfile\tline\n'+''.join('\t'.join(row)+'\n' for row in names),
            'sources.sha256':''.join(sha(f)+'  '+f.relative_to(root).as_posix()+'\n' for f in
                      [*files,root/'lean-toolchain',root/'lakefile.toml',root/'lake-manifest.json'])}
def check(root):
    spec=Path(__file__).resolve().parent
    records=inspect(root)
    for k,s in records.items():require(read(spec/k)==s,'input drift '+k)
    require(sha(root/'lake-manifest.json')==manifest,'wrong pinned packages')
    print('SOURCES PASS',len(records['modules.txt'].splitlines()),'modules',
          len(records['roots.tsv'].splitlines()),'roots',flush=True)
def segment(s,a,b):
    require(s.count(a)==1 and b in s.split(a,1)[1],'missing block '+a)
    return a+s.split(a,1)[1].split(b,1)[0]
def compare(root):
    ref=root/'.lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/170.lean'
    require(sha(ref)==official,'different original')
    model=read(root/'Short170/Model.lean')
    solution=read(root/'Short170.lean')
    s=read(ref)
    start='open scoped Topology'
    require(segment(s,start,'def erdos170.answer')==segment(model,start,'end Erdos170'),
            'official finite definitions differ')
    for target in ['lemma erdos170 : Filter.Tendsto','lemma erdos170.existing_bounds :']:
        require(segment(s,target,' := by sorry')==segment(solution,target,' := by\n'),'wrong target')
    for title in ['lower_bound','upper_bound']:
        token='noncomputable abbrev '+title+' := '
        require(segment(s,token,'\n')==segment(solution,token,'\n'),'bound changed')
    require('noncomputable def erdos170.answer : ℝ := Ruler170.value\n' in solution,
            'answer assignment')
    print('REFERENCE PASS',official,flush=True)
    return s
