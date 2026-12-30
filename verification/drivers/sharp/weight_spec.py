"""Cotejo directo del enunciado entero y seis controles que tienen que fallar."""
from pathlib import Path
import sys, re
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from clean_route import read, SEAL
from route_guard import BIN, need, scope, oneshot, fingerprint
from route_actions import version
from route_check import OUT
from weight_check import MODS

SPEC=HERE/'lean/WeightSpec.lean'

def changes(s):
    mark='end WeightSpec\n'
    need(s.count(mark)==1,'final')
    prefix,after=s.split(mark)
    formula=s[s.index('def valid '):s.index('instance (m A ')]
    tests=s[s.index('abbrev Tests '):s.index('abbrev Approximates ')]
    spots=[]
    def add(statement,term):
        nonlocal prefix
        prefix+='\n'+statement+' :=\n'
        spots.append(prefix.count('\n')+1)
        prefix+='  '+term+'\n'
    for name,before,bad in [('backward','v i ≤ v j','v j ≤ v i'),
                             ('lastLag','∀ j ∈ Finset.range m,\n    m^3','∀ j ∈ Finset.range (m-1),\n    m^3'),
                             ('square','m^3','m^2')]:
        need(formula.count(before)==1,before)
        prefix+=formula.replace('def valid ','def '+name+' ').replace(before,bad)
        add('example (m A : ℕ) (v : ℕ → ℕ) : Weights.Valid m A v = '+name+' m A v','rfl')
    need(tests.count('≤ D m')==1,'extremo')
    prefix+=tests.replace('Tests ','StrictTests ').replace('≤ D m','< D m')
    add('example : ∀ x : ℝ, Target Question.F x ↔ StrictTests x','@Weights.integer_criterion')
    add('example : Target Question.F value',
        '@id (False → Target Question.F value) (fun _ => @Weights.limit)')
    add('example : Tendsto (fun n : ℕ ↦ (Question.F (2*n) : ℝ) / Real.sqrt (2*n : ℕ)) '+
        'atTop (𝓝 value)','@Weights.limit')
    return prefix+'\n'+mark+after,spots

def run(tag,sec,ram,disk,mode,mark):
    need(scope()==SEAL and re.fullmatch(r'\w+',tag) and re.fullmatch(r'\w+',mark),'etiqueta')
    need(mode in ('spec','neg'),mode)
    version()
    snap=OUT/(mark+'.snapshot.json')
    data=read(snap)
    need(data['scope']==SEAL and set(data['modules'])==MODS,'inventario')
    files=[Path(__file__).resolve(),SPEC,snap]
    for k,obj in data['modules'].items():
        for fn,(_,h) in obj['files'].items():
            f=HERE/fn if fn==k+'.log' else HERE/'lean/Ruler170'/fn
            need(fingerprint(f)==h,fn)
            files.append(f)
    src=SPEC
    if mode=='neg':
        dest=OUT/tag
        dest.mkdir()
        src=dest/'WeightAltered.lean'
        test,expected=changes(SPEC.read_text())
        with src.open('x') as out:out.write(test)
        files.append(src)
    log=oneshot(tag,[BIN/'lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',src.name],
          int(sec),int(ram),int(disk),cwd=src.parent,inputs=files,expect=int(mode=='neg'))
    text=log.read_text()
    need(not re.search(r'warning:|sorryAx|PANIC|declaration uses ',text),text[:300])
    if mode=='spec':
        need('Ruler170.Weights.integer_criterion' in text and 'error:' not in text,'incompleto')
        print('WEIGHT SPEC OK',fingerprint(src))
    else:
        errors=re.findall(r'^WeightAltered\.lean:(\d+):\d+: error: (.+)$',text,re.M)
        need([int(n) for n,_ in errors]==expected and text.count('error:')==len(expected)
             and all('mismatch' in m.lower() for _,m in errors),('diagnóstico',errors,expected))
        need('False' in text and 'StrictTests' in text,'hipótesis o extremo')
        print('WEIGHT SPEC NEGATIVE OK',expected,fingerprint(src))

if __name__=='__main__':run(*sys.argv[1:])
