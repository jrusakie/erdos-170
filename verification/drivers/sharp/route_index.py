"""Índice de acceso directo a la misma exportación usada por Nanoda.

Cada fila fija contiene cuatro enteros de 32 bits sin signo en orden menor
primero. Los nombres se conservan componente a componente. Los literales son
cadenas UTF-8 o cadenas de cifras sin signo. No hay conversión aproximada de
enteros. Se omiten nombres y presentación de ligadores y metadatos de fuente.
"""
from pathlib import Path
from contextlib import ExitStack
from collections import Counter
import hashlib,json,struct,sys

HERE=Path(__file__).resolve().parent
OUT=HERE/'route'
PILOT=HERE/'focuscheck_s13b.ndjson'
BLOCKS=('names','levels','expressions','extra','strings','decls')
FOUR=struct.Struct('<IIII')
WORD=struct.Struct('<I')

def need(ok,msg):
    if not ok: raise ValueError(msg)

def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def bits(v):
    need(type(v) is bool,v)
    return int(v)

class Index:
    def __init__(self,dir,group):
        self.dir=dir
        self.nm,self.lv,self.ex,self.aux,self.s,self.dec=[
            group.enter_context((dir/(name+'.bin')).open('xb')) for name in BLOCKS]
        self.counts=Counter()
        self.nm.write(FOUR.pack(0,0,0,0))
        self.lv.write(FOUR.pack(0,0,0,0))
        self.mutation=None

    def text(self,s):
        a=self.s.tell()
        size=self.s.write(s.encode('utf-8'))
        return a,size

    def vector(self,items):
        a=self.aux.tell()//4
        for n in items:self.aux.write(WORD.pack(n))
        return a,len(items)

    def name(self,r):
        i=r['in']
        need(i==self.nm.tell()//16,('nombre',i))
        w=r.get('str') or r['num']
        p=w['pre']
        need(0<=p<i,('prefijo',i))
        words=(1,p,*self.text(w['str'])) if 'str' in w else (2,p,w['i'],0)
        self.nm.write(FOUR.pack(*words))

    def level(self,r):
        i=r['il']
        need(i==self.lv.tell()//16,('nivel',i))
        if 'succ' in r:words=(1,r['succ'],0,0)
        elif 'max' in r:words=(2,*r['max'],0)
        elif 'imax' in r:words=(3,*r['imax'],0)
        elif 'param' in r:words=(4,r['param'],0,0)
        else:raise ValueError(r.keys())
        if words[0]<4:need(max(words[1:])<i,('orden de universos',i))
        self.lv.write(FOUR.pack(*words))

    def expr(self,r):
        i=r.pop('ie')
        need(i==self.ex.tell()//16,('expresión',i))
        ((k,v),)=r.items()
        if k=='app':w=(7,v['fn'],v['arg'],0)
        elif k=='const':w=(3,v['name'],*self.vector(v['us']))
        elif k=='bvar':w=(1,v,0,0)
        elif k=='sort':w=(2,v,0,0)
        elif k=='lam':w=(8,v['type'],v['body'],0)
        elif k=='forallE':w=(9,v['type'],v['body'],0)
        elif k=='letE':w=(10,v['type'],v['value'],v['body'])
        elif k=='proj':w=(6,v['typeName'],v['idx'],v['struct'])
        elif k=='natVal':
            need(v.isascii() and v.isdigit() and (v=='0' or v[0]!='0'),('natural',i))
            if self.mutation is None and len(v)>1000:
                self.mutation=(i,self.s.tell()+len(v)-1)
            w=(4,*self.text(v),0)
        elif k=='strVal':
            if isinstance(v,list):v=bytes(v).decode('utf-8')
            w=(5,*self.text(v),0)
        elif k=='mdata':w=(11,v['expr'],0,0)
        else:raise ValueError(k)
        if 7<=w[0]<=11:need(max(w[1:])<i,('subexpresión',i))
        if w[0]==6:need(w[3]<i,('proyección',i))
        self.ex.write(FOUR.pack(*w))

    def decl(self,k,v):
        self.counts[k]+=1
        need(not v.get('isUnsafe') and v.get('safety','safe')=='safe',('no total',v['name']))
        tag={'def':1,'thm':2,'opaque':3,'axiom':4,'quot':5,'types':6,'ctors':7,'recs':8}[k]
        info=[]
        if k in ('def','thm','opaque','types','recs'):
            info.extend([len(v['all']),*v['all']])
        if k=='def':
            h=v['hints']
            if h=='abbrev':info.extend([1,0])
            elif h=='opaque':info.extend([2,0])
            else:info.extend([3,h['regular']])
        if k=='types':
            info.extend([v['numParams'],v['numIndices'],v['numNested'],bits(v['isRec']),
                         bits(v['isReflexive']),len(v['ctors']),*v['ctors']])
        if k=='ctors':info.extend([v['induct'],v['cidx'],v['numParams'],v['numFields']])
        if k=='recs':
            info.extend([v['numParams'],v['numIndices'],v['numMotives'],v['numMinors'],
                         bits(v['k']),len(v['rules'])])
            for rule in v['rules']:info.extend([rule['ctor'],rule['nfields'],rule['rhs']])
        if k=='quot':
            need(v['kind'] in ('type','ctor','lift','ind'),('quot',v.keys(),v['kind']))
            info.append(('type','ctor','lift','ind').index(v['kind']))
        self.dec.write(FOUR.pack(v['name'],tag,v['type'],v['value'] if tag<=3 else 0))
        self.dec.write(FOUR.pack(*self.vector(v['levelParams']),*self.vector(info)))

    def read(self,packet):
        h=hashlib.sha256()
        with packet.open('rb') as f:
            first=next(f)
            h.update(first)
            meta=json.loads(first)['meta']
            need(meta['format']['version']=='3.1.0' and
                 meta['lean']['githash']=='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',meta)
            for raw in f:
                h.update(raw)
                r=json.loads(raw)
                if 'ie' in r:self.expr(r)
                elif 'in' in r:self.name(r)
                elif 'il' in r:self.level(r)
                else:
                    ((k,v),)=r.items()
                    if k=='inductive':
                        for role in ('types','ctors','recs'):
                            for b in v[role]:self.decl(role,b)
                    else:self.decl(k,v)
        return h.hexdigest()

def run(packet,dir):
    pilot=packet==PILOT
    if pilot:
        target='51785cd518281b953015d5e317776c16a2c5d6596594860fae3230df505d0e5f'
        total=1006
        scope=None
    else:
        checked=json.loads(packet.with_suffix('.checked.json').read_text())
        target=checked['hash']
        total=checked['declarations']
        scope=digest(HERE/'focus_manifest.json')
        need(checked['scope']==scope and checked['packet']==packet.name,'fuentes diferentes')
    with ExitStack() as group:
        idx=Index(dir,group)
        sha=idx.read(packet)
        need(sha==target,'paquete distinto')
        need(sum(idx.counts.values())==total,'total de declaraciones')
    sizes={k:(dir/(k+'.bin')).stat().st_size for k in BLOCKS}
    files={k:digest(dir/(k+'.bin')) for k in BLOCKS}
    print('ÍNDICE',sha,dict(idx.counts),'bytes',sizes,flush=True)
    table=dict(packet=packet.name,scope=scope,hash=sha,decls=total,files=files,sizes=sizes)
    if pilot:
        index,where=idx.mutation
        buf=bytearray((dir/'strings.bin').read_bytes())
        need(48<=buf[where]<=57,'cifra esperada')
        buf[where]=48+(buf[where]-48+1)%10
        with (dir/'mutated.bin').open('xb') as f:f.write(buf)
        table['mutation']=[index,where,digest(dir/'mutated.bin')]
        print('Una cifra alterada en el índice de prueba',index,where)
    with (dir/'index.json').open('x') as out:
        json.dump(table,out,sort_keys=True,indent=2)
        out.write('\n')

if __name__=='__main__':
    name,subdir=sys.argv[1:]
    run(PILOT if name=='pilot' else OUT/name,OUT/subdir)
