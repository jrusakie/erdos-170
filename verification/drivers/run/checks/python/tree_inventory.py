"""Inventario del certificado de ramas. Sólo coteja el armazón y los registros.

El valor de cada operación y la validez de los empalmes son obligaciones
del núcleo de Lean. La comprobación de uso se hace con la exportación.
"""
from pathlib import Path
from collections import Counter
import re,sys,math

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'project/Ruler170'
PREFIX='Ruler170.Focus.Lite.Path.'
IMPORTS=re.compile(r'^public import Ruler170\.(FocusRun\w+)$',re.M)
STAGES=re.compile(r'^def moves(\d+) : List Move := \[(.*?)\]\n',re.M|re.S)
FINISH=re.compile(r'\bClosed\.(bill|clash|sign)\b')

def need(x,reason):
    if not x: raise ValueError(reason)

def inspect(name,labels):
    raw=(HERE/(name+'.log')).read_text()
    need(raw.startswith('Lean (version 4.36.0,') and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in raw,name)
    need(not any(x in raw for x in ('warning:', 'error:', 'sorryAx','panic')),name)
    printed=re.findall("^'([^']+)' depends on axioms: (.+)$",raw,re.M)
    need(printed==[(PREFIX+k,'[propext]') for k in labels],(name,printed,labels))
    elapsed,=re.findall(r'([\d.]+)\s+real\s+[\d.]+\s+user',raw)
    peak,=re.findall(r'(\d+)  maximum resident set size',raw)
    size=0
    for ext in ('.lean','.olean','.olean.private','.olean.server','.ir','.ir.sig'):
        p=BASE/(name+ext)
        if ext in ('.lean','.olean'):need(p.stat().st_size>0,str(p))
        if p.exists():size+=p.stat().st_size
    return (float(elapsed),int(peak),size)

def group(key,objects=True):
    need(key=='main' or key in [f'{i:02}' for i in range(14)],key)
    main=key=='main'
    stem='FocusTrunk' if main else 'FocusSection'+key
    src=(BASE/(stem+'.lean')).read_text()
    names=IMPORTS.findall(src)
    need(names and len(set(names))==len(names),stem)
    stats=Counter(runs=len(names))
    required=set()
    times=[]
    for name in names:
        code=(BASE/(name+'.lean')).read_text()
        label=name.removeprefix('FocusRun')
        need('namespace '+PREFIX+label+'\n' in code,name)
        blocks=STAGES.findall(code)
        need(blocks and len(blocks)==code.count('Journey.block (l :='),name)
        labels=[label+'.run']
        for k,(i,body) in enumerate(blocks):
            need(str(k)==i and 'theorem part'+i+' : Journey' in code,(name,i))
            moves=1+body.count(',\n  ')
            need(moves==body.count('Packet.row') and 1<=moves<=8,(name,i,moves))
            stats['moves']+=moves
            stats['parts']+=1
            private='_private.Ruler170.'+name+'.0.'+PREFIX+label+'.'
            required.update([private+'part'+i,private+'moves'+i])
        finish=FINISH.findall(code)
        need(len(finish)==code.count('public theorem paid : Closed stop')<=1,name)
        if finish:
            labels.append(label+'.paid')
            stats[finish[0]]+=1
        required.update(PREFIX+x for x in labels)
        if objects:times.append(inspect(name,labels))
    if main:final='trunk'
    else:
        final='Section'+key+'.paidS'+key
        stats['forks']=src.count('Closed.fork')
        need(stats['forks']+1==sum(stats[t] for t in ['bill','clash','sign']),key)
        for t in re.findall(r'^public theorem (\w+) : Closed ',src,re.M):
            required.add(PREFIX+'Section'+key+'.'+t)
    required.add(PREFIX+final)
    if objects:times.append(inspect(stem,[final]))
    return names,stats,required,times

def summarize(key,objects=True):
    allgroups=key=='all'
    keys=['main']+[f'{j:02}' for j in range(14)] if allgroups else [key]
    inventory=set()
    total=Counter()
    needed=set()
    perf=[]
    for k in keys:
        names,stats,required,times=group(k,objects)
        need(inventory.isdisjoint(names),k)
        inventory.update(names)
        total.update(stats)
        needed.update(required)
        perf.extend(times)
        if allgroups:print(k,dict(stats))
    if allgroups:
        need(inventory=={p.stem for p in BASE.glob('FocusRun*.lean')},'sobran paquetes')
        canopy=(BASE/'FocusCanopy.lean').read_text()
        need(canopy.count('Closed.fork')==13,'cortes del tronco')
        total['forks']+=13
        needed.add(PREFIX+'Cover.complete')
        needed.update('_private.Ruler170.FocusCanopy.0.'+PREFIX+'Cover.'+t
                      for t in re.findall(r'^theorem (join\w+) : Closed ',canopy,re.M))
        need(total['moves']==39711 and total['bill']==12 and total['clash']+total['sign']==16
             and total['forks']==27,total)
        if objects:perf.append(inspect('FocusCanopy',['Cover.complete']))
    print(key,dict(total),'declaraciones',len(needed))
    if objects:
        print('registros',len(perf),'suma de tiempos',round(math.fsum(t for t,_,_ in perf),2),
            'pico',max(p for _,p,_ in perf),'bytes',sum(b for _,_,b in perf))
    return needed

if __name__=='__main__':
    key,*args=sys.argv[1:]
    need(args in ([],['fuentes']),args)
    summarize(key,not args)
