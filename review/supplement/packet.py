"""Construct an index of the exact Nanoda packet and enforce the closure inventory.

This index uses the binary layout of the primary review. Every count and
logical declaration is checked before the indexed structural comparison.
"""
from contextlib import ExitStack
from collections import Counter
import hashlib,json,struct
from execute import need,sha,write_json
from catalog import AXIOMS,paths,keyed



BLOCKS=('names','levels','expressions','extra','strings','decls')
FOUR=struct.Struct('<IIII')
WORD=struct.Struct('<I')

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
        self.names=['']
        self.kinds={}
        self.literals={}
        self.control=None
        self.prefix_count=None
        self.in_project=set()
        self.limit=0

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
        need(i==self.nm.tell()//16,('name',i))
        w=r.get('str') or r['num']
        p=w['pre']
        need(0<=p<i,('prefix',i))
        words=(1,p,*self.text(w['str'])) if 'str' in w else (2,p,w['i'],0)
        part=w['str'] if 'str' in w else str(w['i'])
        self.names.append((self.names[p]+'.' if p else '')+part)
        self.nm.write(FOUR.pack(*words))

    def level(self,r):
        i=r['il']
        need(i==self.lv.tell()//16,('level',i))
        if 'succ' in r:words=(1,r['succ'],0,0)
        elif 'max' in r:words=(2,*r['max'],0)
        elif 'imax' in r:words=(3,*r['imax'],0)
        elif 'param' in r:words=(4,r['param'],0,0)
        else:raise ValueError(r.keys())
        if words[0]<4:need(max(words[1:])<i,('level order',i))
        self.lv.write(FOUR.pack(*words))

    def expr(self,r):
        i=r.pop('ie')
        need(i==self.ex.tell()//16,('expression',i))
        ((k,v),)=r.items()
        if k=='const' and not v['us'] and self.names[v['name']] in ('False','True.intro'):
            self.literals[self.names[v['name']]]=i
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
            if self.mutation is None and len(v)>7:
                self.mutation=(i,self.s.tell()+len(v)-1)
            w=(4,*self.text(v),0)
        elif k=='strVal':
            if isinstance(v,list):v=bytes(v).decode('utf-8')
            w=(5,*self.text(v),0)
        elif k=='mdata':w=(11,v['expr'],0,0)
        else:raise ValueError(k)
        if 7<=w[0]<=11:need(max(w[1:])<i,('subexpression',i))
        if w[0]==6:need(w[3]<i,('projection',i))
        self.ex.write(FOUR.pack(*w))

    def decl(self,k,v):
        self.counts[k]+=1
        name=self.names[v['name']]
        need(name not in self.kinds,'duplicate export name')
        self.kinds[name]={'types':'ind','ctors':'ctor','recs':'rec'}.get(k,k)
        if k=='axiom':
            need(name in AXIOMS,'unapproved axiom')
        if (k=='thm' and self.control is None and name in self.in_project
                and not v['levelParams'] and len(self.literals)==2):
            self.control=dict(name=name,offset=self.limit,count=len(self.kinds),
                              type=self.literals['False'],value=self.literals['True.intro'])
        need(not v.get('isUnsafe') and v.get('safety','safe')=='safe',('unsafe declaration',v['name']))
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
            end=len(first)
            for raw in f:
                self.limit=end
                end+=len(raw)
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


def prepare(packet,folder,inventory,targets):
    kinds={n:k for n,(m,k) in keyed(paths(inventory)).items()}
    folder.mkdir()
    with ExitStack() as group:
        idx=Index(folder,group)
        idx.in_project={n for n,(k,m,r,age) in targets.items()
                        if k=='thm' and n in kinds and n.startswith(('Ruler170.','Erdos170.','SparseRulers.'))}
        packet_hash=idx.read(packet)
        need(idx.kinds==kinds,'independent export inventory')
        need(idx.control is not None,'missing test prefix')
        need(idx.mutation is not None,'missing test numeral')
    literal,position=idx.mutation
    buf=bytearray((folder/'strings.bin').read_bytes())
    need(48<=buf[position]<=57,'bad numeral offset')
    buf[position]=48+(buf[position]-48+1)%10
    with (folder/'mutated.bin').open('xb') as f:
        f.write(buf)
    files={k:sha(folder/(k+'.bin')) for k in (*BLOCKS,'mutated')}
    report=dict(packet_sha256=packet_hash,decls=len(kinds),kinds=dict(idx.counts),
                expressions=(folder/'expressions.bin').stat().st_size//16,blocks=files,
                altered_numeral=literal,altered_byte=position,nanoda_probe=idx.control)
    write_json(folder/'index.json',report)
    return report
