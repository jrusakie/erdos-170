"""Only named elapsed-time fields may vary. Every byte is reconstructible."""
import math
import json,re,hashlib,sys
from fractions import Fraction as Q
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
json_slots={
    'filtB.t_nodes','filtB.t_conv','filtB.t_total',
    'asym.shapes[].seconds','asym.t_H','asym.t_K',
    'core.time','coreT4.filtB.shapes[].secs','coreT4.filtB.time','coreT4.time',
    'e2run.total.time','e2run.total.time_init','fix3g.time',
    'lat5.time','loose5.time','xfer4.res.time',
    *('fix3g.times.'+f for f in ('scalars_gap','scalars_exc','n0','law','C','gram_gap','gram_exc'))}
unit_files={'core.log','coreT4.log','e2run.txt','expchk.txt','filtA.log',
    'filtB.log','fix3s.log','l1fin.log','lat5.txt','loose5.log','matA.log','matB.log','xfer4.log'}
number=r'(?:0|[1-9][0-9]*)(?:[.][0-9]+)?'
jnum=number+r'(?:[eE][+-]?[0-9]+)?'
second=re.compile(r'(?<![.\w+-])('+number+r')(?= ?s\b)')
tags=re.compile('"time(?:_init)?": ('+jnum+')')
at_end=re.compile(r'\btime ('+number+')(?=[ \t]*$)',re.M)
def ancillary(rel,raw):
    path=Path(rel)
    assert path.parts[0]=='data' and path.parts[1] not in ('ref2','refaudit')
    group=path.parts[1];ft=group+path.suffix
    slots=[]
    if path.suffix not in ('.log','.txt','.json'):return raw,[]
    text=raw.decode('utf-8')
    assert '\x00' not in text
    def add(a,b,label):
        assert 0<=a<b<=len(text) and Q(text[a:b])>=0 and Q(text[a:b])<86400
        slots.append((a,b,label))
    def mark(rx,body,offset,tag):
        for m in rx.finditer(body):
            a,b=m.span(1)
            add(offset+a,offset+b,tag)
    if ft in unit_files:mark(second,text,0,ft+' seconds')
    if ft=='e2run.txt':mark(tags,text,0,ft+' total.time')
    if ft in ('l1audit.txt','l1fin.txt'):mark(at_end,text,0,ft+' time')
    if path.suffix=='.json' and any(r.startswith(group+'.') for r in json_slots):
        # Record byte-preserving positions. Never compare float approximations.
        decoder=json.JSONDecoder()
        blank=re.compile('[ \\n\\t\\r]*')
        def skip(i):return blank.match(text,i).end()
        def visit(i,scope):
            i=skip(i)
            char=text[i]
            if char in '[{':
                close=']' if char=='[' else '}'
                i=skip(i+1);keys=set()
                if text[i]==close:return i+1
                while True:
                    if char=='{':
                        key,i=decoder.raw_decode(text,i);assert isinstance(key,str) and key not in keys
                        keys.add(key);i=skip(i);assert text[i]==':';i+=1
                        pos=scope+'.'+key if not re.search(r'[.\[\]]',key) else '#opaque'
                    else:pos=scope+'[]'
                    i=skip(visit(i,pos))
                    if text[i]==close:return i+1
                    assert text[i]==',';i=skip(i+1)
            val,b=decoder.raw_decode(text,i)
            if scope in json_slots:
                assert type(val) in (float,int) and re.fullmatch(jnum,text[i:b])
                add(i,b,scope)
            if scope=='coreT4.log[]':
                assert type(val) is str
                mark(second,text[i:b],i,scope+' seconds')
            return b
        assert skip(visit(0,group))==len(text)
    slots.sort();pieces=[];led=[];i=0
    for a,b,tag in slots:
        assert i<=a
        pieces.append(text[i:a]);led.append([tag,text[a:b]])
        i=b
    pieces.append(text[i:])
    body='\x00'.join(pieces).encode()
    assert restore(body,led)==raw
    return body,led
def restore(body,led):
    if not led:return body
    p=body.split(b'\x00');assert len(p)==len(led)+1
    return p[0]+b''.join(q[1].encode('ascii')+chunk for q,chunk in zip(led,p[1:],strict=True))
def digest(b):return hashlib.sha256(b).hexdigest()
allow={}
for part,counts in [('ref2',{'opnorm2':1,'p1cert':3,'q1cert':4,'ycert':3}),
    ('refaudit',{'certify':3,'cover_0':1,'cover_1':1,'extra':1,'facts':7,'fourier_C':1,'fourier_decay':1,'fourier_sign':1,'make_ref':1,'modes':1,'opnorm':2,'resid':1,'table':1,'test_facts':1})]:
    allow.update({'data/'+part+'/'+k+'.log':n for k,n in counts.items()})
MARK=b'<elapsed-seconds>'
stamp=re.compile(rb'(?m)\btime ([0-9]+(?:\.[0-9]+)?)(?=\)?[ \t]*$)')
bench=re.compile(rb'(?m)^(?:h|w|W|F|phi|v|vhat) ([0-9]+\.[0-9]+)(?= s per 10\^[56] points$)')
def restore_reference(body,values):
    pieces=body.split(MARK)
    assert len(pieces)==len(values)+1
    return pieces[0]+b''.join(n.encode('ascii')+chunk for n,chunk in zip(values,pieces[1:],strict=True))
def reference(path,raw):
    assert MARK not in raw
    if path not in allow:return raw,[]
    pat=bench if path=='data/refaudit/facts.log' else stamp
    parts=[]; times=[]; current=0
    for m in pat.finditer(raw):
        a,b=m.span(1)
        assert math.isfinite(float(m[1])) and float(m[1])>=0
        parts.extend([raw[current:a],MARK]);current=b;times.append(m[1].decode('ascii'))
    parts.append(raw[current:]);body=b''.join(parts)
    assert len(times)==allow[path],(path,times,allow[path])
    assert restore_reference(body,times)==raw
    return body,times


def separate(rel, raw):
    """Retain the original bytes with a separate, reversible duration ledger."""
    path = Path(rel)
    assert path.as_posix() == rel and len(path.parts) >= 3 and path.parts[0] == "data"
    assert ".." not in path.parts
    if path.parts[1] in ("ref2", "refaudit"):
        body, values = reference(rel, raw)
        assert all(Q(v) < 86400 for v in values)
        return body, [["elapsed", v] for v in values]
    if rel in ("data/filtB/cert_all.jsonl", "data/filtB/cert_sample.jsonl"):
        parts, values = [], []
        lines = raw.splitlines(keepends=True)
        assert len(lines) == (33 if rel.endswith("_all.jsonl") else 3)
        for line in lines:
            body, row = ancillary("data/filtB/row.json", line)
            assert [item[0] for item in row] == ["filtB.t_nodes", "filtB.t_conv", "filtB.t_total"]
            parts.append(body)
            values.extend(row)
        body = b"".join(parts)
        assert restore(body, values) == raw
        return body, values
    return ancillary(rel, raw)


def reconstruct(rel, body, values):
    if Path(rel).parts[1] in ("ref2", "refaudit"):
        assert all(k == "elapsed" for k, v in values)
        x = restore_reference(body, [v for k, v in values])
    else:
        x = restore(body, values)
    assert separate(rel, x) == (body, values)
    return x
