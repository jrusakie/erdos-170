"""Cotejo estructural entre las raíces de los objetos de Lean y la exportación.

Se comparan índices ligados, niveles, constantes por componentes de nombre,
aplicaciones, ligadores, valores let, proyecciones y literales. Se omiten las
anotaciones de presentación, los nombres de ligadores y los metadatos. Para
toda declaración se comparan las referencias de cada tipo, valor y regla.
"""
from collections import defaultdict
from itertools import groupby
import json,re

def need(ok,reason):
    if not ok:
        raise ValueError(reason)

def plain(n):
    return re.sub(r'«(\d+)»',r'\1',n)

def dependencies(terms,folder):
    ids={terms.names[i]:i for i in terms.kind}
    seen=set()
    count=0
    with (folder/'edges.tsv').open() as f:
        rows=(s.rstrip('\n').split('\t') for s in f)
        for key,group in groupby(rows,lambda x:plain(x[0])):
            need(key not in seen and key in ids,('nombre de objeto',key))
            seen.add(key)
            i=ids[key]
            t,v,_,rules=terms.frames[i]
            read=defaultdict(set)
            for _,role,name in group:
                role=role.removesuffix('-primitive')
                if role in ('type','value','rule'):
                    read[role].add(ids[plain(name)])
                else:
                    need(role in ('constructor','group','inductive','recursor','quotient',
                                   'rule-constructor'),('procedencia',role))
            for role,seq in [('type',[t]),('value',[v] if v is not None else []),('rule',rules)]:
                got=terms.refs(seq)
                expected=read[role]
                need(got==expected,('referencias de expresión',key,role,
                    sorted(terms.names[j] for j in got-expected)[:10],
                    sorted(terms.names[j] for j in expected-got)[:10]))
                count+=len(got)
    for key in ids.keys()-seen:
        t,v,_,rules=terms.frames[ids[key]]
        need(not terms.refs([t,*rules]+([v] if v is not None else [])),('sin aristas',key))
    print('Referencias de tipos, valores y reglas',count,'declaraciones',len(ids))
    return count

def pairs(packet,terms,folder,expected,mutate=None):
    objs=[json.loads(line) for line in (folder/'terms.ndjson').read_text().splitlines()]
    roots=[json.loads(line) for line in (folder/'roots.ndjson').read_text().splitlines()]
    labels=['.'.join(map(str,row[0])) for row in roots]
    need(labels==list(expected),'lista de términos incompleta')
    ids={terms.names[i]:i for i in terms.kind}
    stack=[]
    for label,(n,us,t,v) in zip(labels,roots,strict=True):
        i=ids[label]
        pt,pv,pus,_=terms.frames[i]
        need(terms.path(i)==n and us==[terms.path(u) for u in pus],('nombre o nivel',label))
        need(pv is not None,('falta valor',label))
        if mutate and mutate[0]==label:
            if mutate[1]=='type':pt=mutate[2]
            elif mutate[1]=='value':pv=mutate[2]
            else:raise ValueError('mutación desconocida')
        stack.extend([(label,t,pt),(label,v,pv)])
    checked=set()
    visited=set()
    def compare(label,oi,pi,a,b):
        if a!=b:raise ValueError(('expresiones distintas',label,oi,pi,str(a)[:180],str(b)[:180]))
    with packet.open('rb') as f:
        while stack:
            label,oi,pi=stack.pop()
            if (oi,pi) in checked:continue
            need(0<=oi<len(objs) and 0<=pi<len(terms.offset),(label,oi,pi))
            checked.add((oi,pi))
            visited.add(oi)
            f.seek(terms.offset[pi])
            r=json.loads(f.readline())
            need(r.pop('ie')==pi,('índice de expresión',pi))
            ((op,x),)=r.items()
            if op=='mdata':
                stack.append((label,oi,x['expr']))
                continue
            tag,*a=objs[oi]
            compare(label,oi,pi,tag,op)
            if op in ('bvar','strVal','natVal'):
                if op=='strVal' and isinstance(x,list):x=bytes(x).decode()
                compare(label,oi,pi,a,[x])
            elif op=='sort':
                compare(label,oi,pi,a,[terms.universes[x]])
            elif op=='const':
                compare(label,oi,pi,a,[terms.path(x['name']),[terms.universes[u] for u in x['us']]])
            elif op=='proj':
                compare(label,oi,pi,a[:2],[terms.path(x['typeName']),x['idx']])
                stack.append((label,a[2],x['struct']))
            else:
                fields={'app':['fn','arg'],'lam':['type','body'],
                        'forallE':['type','body'],'letE':['type','value','body']}[op]
                for child,field in zip(a,fields,strict=True):
                    need(0<=child<oi,('subexpresión fuera de orden',oi,child))
                    stack.append((label,child,x[field]))
    need(len(visited)==len(objs),('fragmentos sin usar',len(visited),len(objs)))
    print('Términos de objeto cotejados',len(roots),'tipos y valores',
          len(visited),'nodos',len(checked),'pares')
    return len(checked)
