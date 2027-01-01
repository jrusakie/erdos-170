"""Observe Arb endpoints before formatting and validate directed enclosures.

Each subprocess regenerates its outputs with actual arithmetic at the declared
precision. Its function-call observer records every input to the table writer.
Checks use exact rational endpoints and a parallel interval subdivision for the
eight minima. Rounded display fragments have no status as interval endpoints.
"""
from pathlib import Path
from fractions import Fraction as Q
import contextlib
import hashlib
import json
import math
import re
import runpy
import shutil
import sys
from flint import arb, fmpq, ctx

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


load = read
kinds = ('ycert','q1cert','p1cert')


def exact(x):
    m,e=map(int,x.man_exp())
    return Q(m)*Q(2)**e
def bounds(x):
    y=arb(x)
    return exact(y.lower()),exact(y.upper())
def show(s):
    match=re.fullmatch(r'\[(?:([\d.eE+-]+) )?\+/- ([\d.eE+-]+)\]',s)
    if not match:raise AssertionError(s)
    m=Q(match[1] or 0);rad=Q(match[2]);assert rad>0
    return m-rad,m+rad
def verify(d):
    f=Path('code/refaudit/table.py').resolve()
    values={}
    def observe(frame,event,arg):
        if event=='call' and frame.f_code.co_name=='put' and Path(frame.f_code.co_filename).resolve()==f:
            args=frame.f_locals
            k=args['k']
            assert k not in values
            # The input balls and the requested allowance must be covered,
            # even if str(...,radius=False) rounds an endpoint to nearest.
            u,v=bounds(args['v']);t=bounds(args['extra'])[1]
            assert t>=0
            rad=Q(1+t,10**24)
            values[k]=(u-rad,v+rad)
        return None
    sys.path.insert(0,str(f.parent))
    sys.settrace(observe)
    try:
        g=runpy.run_path(str(f),run_name='__main__')
    finally:sys.settrace(None)
    t=load(Path('data/refaudit/table.json'))
    assert t['TR']=='1e-24' and len(t['table'])==129
    assert len(values)==126
    for name,x,err in [('a*',g['a'],g['Ae']),('b*',g['ab'],g['Be']),('legacy',g['mt'],g['R']['Merr'])]:
        u,v=bounds(x);rad=bounds(err)[1]
        assert rad>0
        values[name]=u-rad,v+rad
    # The sharper mass bound also has a separate rational derivation.
    m=t['mass_bounds'];ml,mr=map(Q,m['nominal'])
    assert (ml,mr)==bounds(g['mt'])
    r=Q(m['dual_radius']);assert 0<r<bounds(g['R']['Merr'])[1]
    values['m*']=ml-r,mr+r
    records={}
    for k,item in {**t['table'],'legacy':m['legacy']}.items():
        u,v=values[k];a,b=map(Q,(item['lo'],item['hi']));c,e=show(item['mid'])
        assert a<=u<=v<=b,(k,float(u-a),float(b-v))
        assert c<=u<=v<=e,(k,'mid',float(u-c),float(e-v))
        records[k]=dict(dyadic_and_radius=[str(u),str(v)],decimal_slack=[str(u-a),str(b-v)],
                        displayed_slack=[str(u-c),str(e-v)])
    assert set(records)==set(values) and len(records)==130
    trans=t['transfer']
    assert len(trans)==16 and set(g['tr'])==set(trans)
    slack={k:Q(trans[k])-bounds(x)[1] for k,x in g['tr'].items()}
    assert min(slack.values())>=0
    assert digest(Path('data/refaudit/table.json'))==digest(d/'data/refaudit/table.json')
    return dict(records=records,transfer_slack={k:str(v) for k,v in slack.items()},
           script=digest(f),table=digest(Path('data/refaudit/table.json')),transfer_symbols=len(slack))


def criterion(script,doc):
    vals=[]
    def receive(frame,event,arg):
        if not (event=='call' and frame.f_code.co_name=='out' and Path(frame.f_code.co_filename).resolve()==script):return None
        frame.f_trace_lines=False
        def end(f,t,ret):
            if t=='return' and ret is not None:
                vals.append((ret,f.f_locals['up_'],bounds(f.f_locals['x'])))
        return end
    sys.settrace(receive)
    try:g=runpy.run_path(str(script),run_name='__main__')
    finally:sys.settrace(None)
    units=[]
    for head,src in [('data',dict(upper=doc['data_upper'],lower=doc['data_lower'])),*doc['windows'].items()]:
        if head!='data':assert src['conditions']=='C1-C6 hold'
        for part in ('upper','lower'):
            for key,number in src[part].items():units.append(([head,part,key],number,part=='upper'))
    res=[]
    for (name,strval,upper),(actual,mode,(u,v)) in zip(units,vals,strict=True):
        assert strval==actual and upper is mode,name
        gap=Q(strval)-v if upper else u-Q(strval)
        assert gap>=0,name
        res.append(dict(field=name,number=strval,raw=str(v if upper else u),margin=str(gap)))
    a,b=show(doc['m_approx'])
    u,v=bounds(g['a']+g['h'].integral())
    assert a<=u<=v<=b
    return dict(bounds=res,mass_slack=[str(u-a),str(b-v)])


def pair(y):
    a,b=bounds(y)
    assert a<=b
    return dict(lower=str(a),upper=str(b))
def inspect(script,doc):
    kind=script.stem
    probe={};pts={};jump=[];rows=[];vectors=[];subsets={}
    def receive(frame,event,arg):
        name=frame.f_code.co_name
        if not (event=='call' and name in ('put','run','transfers','ybuild') and Path(frame.f_code.co_filename).resolve().parent==script.parent):return None
        a=frame.f_locals
        if name=='put':
            assert Path(frame.f_code.co_filename).resolve()==script
            k=a['k'];u,v=bounds(a['v']);multi=(k.startswith('   at t=') or k=='   min on [.3,1]') and kind=='p1cert'
            pos=str(frame.f_back.f_locals['ap']) if multi else ''
            assert (k,pos) not in pts
            pts[k,pos]=True
            entry=dict(name=k,alpha=pos,lower=str(u),upper=str(v))
            if multi and k.startswith('   at t='):entry['x']=str(frame.f_back.f_locals['t'])
            rows.append(entry)
            frame.f_trace_lines=False
            def written(f,t,ret):
                if t=='return':
                    entry['written']=dict(f.f_locals['res'][k])
            return written
        frame.f_trace_lines=False
        def end(f,t,ret):
            if t!='return' or ret is None:return
            loc=f.f_locals
            if name=='ybuild':
                for k in ('Ym','Y1n','Wm','ER1','ER2','EY','EYa','EY1','er1','er2'):subsets[k]=pair(ret[k])
                assert Q(subsets['EYa']['upper'])==max(bounds(ret[k])[1] for k in ('EY','EYx1','EYx2'))
            if name=='transfers' and kind=='q1cert':
                for k,v in ret.items():probe[k]=pair(v)
                vals=[pair(v) for v in loc['nxt']];vectors.extend(vals)
                assert len(vals)==7 and max(Q(v['upper']) for v in vals)==Q(probe['next_max']['upper'])
                s=Q(1,10**26)
                lim=Q(probe['next_max']['upper'])
                assert 10*bounds(loc['r'].Eb)[1]*lim<s/10 and Q(probe['tinyJ']['upper'])<s/10
                assert max(Q(probe[k]['upper']) for k in ('strip3h','strip3phi'))<s
            if name=='run' and kind=='ycert':
                for key in doc['errors']:
                    probe[key]=pair(loc[{'residual':'er','transfer':'Etr'}.get(key,key)])
                dz=loc['dz'];large=[]
                for i in range(1,len(dz.f)):
                    x=dz.P[i];j=dz.f[i](arb(-1))-dz.f[i-1](arb(1))
                    u,v=bounds(abs(j));limit=Q('1e-8')
                    assert v<limit or u>limit
                    chosen=u>limit
                    assert chosen==(float(abs(j))>1.e-8)
                    jump.append(dict(x=str(x),large=chosen,value=pair(j)))
                    if chosen:
                        large.append([float(arb(x)),float(j)])
                        key="jump of zeta' at %.6f"%float(arb(x))
                        entry,=[e for e in rows if e['name']==key]
                        assert pair(j)=={n:entry[n] for n in ('lower','upper')}
                assert large==doc['jumps']
        return end
    sys.settrace(receive)
    try: runpy.run_path(str(script),run_name='__main__')
    finally:sys.settrace(None)
    assert len(pts)==len(rows)==dict(ycert=65,q1cert=31,p1cert=46)[kind]
    assert set(k for k,a in pts)==set(k for k,v in doc.items() if isinstance(v,dict) and 'mid' in v)
    if kind=='p1cert':assert len(subsets)==10
    if kind=='ycert':
        assert len(probe)==11 and len(subsets)==10 and jump
        for k,r in probe.items():
            assert 0<Q(r['lower'])<=Q(r['upper'])<=Q(math.nextafter(math.nextafter(doc['errors'][k],math.inf),math.inf))
    if kind=='q1cert':assert len(probe)>=17 and len(vectors)==7
    return dict(rows=rows,values=probe,jumps=jump,next_values=vectors,common=subsets)


def evaluate(r,B,alpha,a1):
    eps=fmpq(1,10**32);b=r.bq;one=fmpq(1);last=fmpq(6,5)
    assert bounds(r.Eb)[1]<Q(str(eps)) and b+eps<one
    tail=a1 is None;ap=arb(alpha)
    if not tail:
        pp=(r.w,B['Y'],r.h,r.p)
        left,right=b-eps,one
        e1=r.Ew+abs(ap)*B['EY']
        e2=r.Eh+abs(ap)*r.Ep
    else:
        pp=(r.Wfull,B['Ye'])
        left,right=one,last
        e1=r.EW+abs(ap)*B['EYa']
        e2=arb(0)
    # Allow more than 100 times the original correction for the endpoint strips.
    # The padding widens the error intervals. All acceptance thresholds stay fixed.
    pad=arb('1e-23');assert 200*arb('1e-26')<pad
    r1=arb(0,1)*(e1+pad);r2=arb(0,1)*(e2+pad)
    split=sorted({x for p in pp for x in p.P if left<x<right}|{left,right})
    assert split[0]==left and split[-1]==right
    bases=[]
    for u,v in zip(split,split[1:]):
        mods=[]
        for p in pp:
            i=0 if v<=p.P[0] else p.piece((u+v)/2)
            assert i is not None and (p.P[i]<=u or (u==left and p.P[0]==b and v==b)) and v<=p.P[i+1]
            mods.append((p.c[i],p.r[i],p.f[i].coeffs()))
        bases.append((u,v,mods))
    # Natural interval Horner evaluation. Exact rational cutting points.
    def calc(u,v,mods):
        values=[]
        for c,h,coeff in mods:
            t=arb((u-c)/h).union(arb((v-c)/h))
            z=arb(0)
            for coef in reversed(coeff):z=z*t+coef
            values.append(z)
        g=values[0]-ap*values[1]+r1
        if tail:return g
        lam=arb(fmpq(143,2000))*(4*(arb(u-b).union(arb(v-b))+arb(0,1)*r.Eb)).exp()
        penalty=arb(1)/arb(a1)-values[2]-ap*values[3]+r2
        return g.min(g-lam*penalty)
    # b+eps is admissible for every possible true left endpoint.
    # Stay in the interior at the right boundary, too.
    start=one if tail else b+eps
    got=None
    def point(t,mods):
        nonlocal got
        if not (start<=t<right) or (tail and t==start):return
        upper=bounds(calc(t,t,mods))[1]
        if got is None or upper<got[0]:got=upper,t
    for u,v,mods in bases:
        if u<=start<=v and not tail:point(start,mods)
        if u<right-eps<v:point(right-eps,mods)
        point((u+v)/2,mods)
    assert got
    accepted=[];n=0;deep=0
    tol=Q(1,10**15)
    stack=[(u,v,mods,0) for u,v,mods in reversed(bases)]
    while stack:
        u,v,mods,dep=stack.pop()
        n+=1;deep=max(deep,dep)
        assert n<500000 and dep<105
        lo,hi=bounds(calc(u,v,mods))
        if lo>=got[0]-tol:
            accepted.append((u,v,lo))
            continue
        mid=(u+v)/2
        point(mid,mods)
        stack.extend(((mid,v,mods,dep+1),(u,mid,mods,dep+1)))
    assert accepted[0][0]==left and accepted[-1][1]==right
    assert all(u<v for u,v,l in accepted) and all(f[1]==s[0] for f,s in zip(accepted,accepted[1:]))
    lower=min(lo for u,v,lo in accepted)
    upper,arg=got
    assert 0<lower<=upper and upper-lower<=tol
    assert (one if tail else b+eps)<=arg<right
    return dict(alpha=str(alpha),a1=str(a1) if a1 is not None else None,lower=str(lower),upper=str(upper),point=str(arg),
                region=[str(left),str(right)],initial_pieces=len(bases),leaf_count=len(accepted),tested=n,depth=deep,
                errors=[pair(e1+pad),pair(e2+pad)],
                leaf_sha256=hashlib.sha256(''.join(f'{u} {v} {l}\n' for u,v,l in accepted).encode()).hexdigest())


def dec(x):
    # No Decimal precision or machine floats. Inputs are exact dyadics or terminating.
    x=Q(x)
    v=x.denominator;a=b=0
    while v%2==0:v//=2;a+=1
    while v%5==0:v//=5;b+=1
    assert v==1
    z=max(a,b)
    raw=str(abs(x.numerator)*2**(z-a)*5**(z-b)).zfill(z+1)
    s=('-' if x<0 else '')+((raw[:-z]+'.'+raw[-z:]).rstrip('0').rstrip('.') if z else raw)
    assert Q(s)==x
    return s
def short(x,up,prec=18):
    x=Q(x)
    if x==0:return '0'
    e=len(str(abs(x.numerator)))-len(str(x.denominator))
    if abs(x)<Q(10)**e:e-=1
    assert Q(10)**e<=abs(x)<Q(10)**(e+1)
    unit=Q(10)**(e+1-prec)
    w=math.ceil(x/unit) if up else math.floor(x/unit)
    s=dec(w*unit/Q(10)**e)+'e'+str(e)
    assert ((x<=Q(s)<x+unit) if up else (x-unit<Q(s)<=x))
    return s
def ends(rec):
    a,b=Q(rec['lower']),Q(rec['upper'])
    assert a<=b
    return a,b
def table(a,b):
    return {'lower_exact':dec(a),'upper_exact':dec(b),'lower_out':short(a,False),'upper_out':short(b,True)}


def implications(d,cert):
    claims=read(cert/'claims.json')
    required={k:v for k,v in claims['claims'].items() if v['group']=='auxiliary'}
    labels={k:v for k,v in claims['printed'].items() if v['group']=='auxiliary'}
    qa=d['real-q1cert'];p=d['minima']['results'];y=d['real-ycert']
    q=lambda i:ends(qa['rows'][i])
    val=lambda i:ends(p[i])
    yrows={v['name']:ends(v) for v in y['rows']}
    beta=yrows['beta0 = -zeta^(b)']
    raw={'P1-left':val(0)[0],'P1-right':val(3)[0],'P1-tail':min(val(5)[0],val(7)[0]),
         'Q1-curvature':q(6)[0],'Q1-curvature-left':q(7)[0],'theta-upper':q(12)[0],
         'theta-fourth':q(13)[1],'theta-fourth-room':q(14)[0],
         'beta0-lower':beta[0],'beta0-upper':beta[1],'Y-sup':yrows['sup|Y| on [b,1.2]'][1]}
    assert q(13)[1]<q(14)[0]
    for k,r in d['ycert']['errors'].items():
        if 'claim' in r:raw[r['claim'].removeprefix('auxiliary.')]=ends(y['values'][k])[1]
    result={}
    for k,f in raw.items():
        name='auxiliary.'+k;z=required[name];rel=z['relation']
        assert rel in ('>=','<=')
        v=Q(z['rational']);assert v==Q(z['value'])
        direct_margin=(f-v if rel=='>=' else v-f)
        assert direct_margin>0,(name,direct_margin)
        out=short(f,rel=='<=')
        assert (f>=Q(out)>v if rel=='>=' else f<=Q(out)<v)
        result[name]=dict(outward=out,value=dec(f),rel=rel,threshold=z['value'],gap=dec(direct_margin))
    assert set(result)==set(required) and len(result)==19
    printed={'H1-min':q(6),'Q1-second-0':q(5),'Q1-second-016':q(9),'H2-a':q(12),'H2-b':q(13),'H2-b-right':q(14),
             'P1-low':val(0),'P1-high':val(3),'P1-W-low':val(5),'P1-W-high':val(7),
             'q-transfer':ends(qa['values']['Eq2']),'theta-transfer':ends(qa['values']['Eth2'])}
    displays={};exceptions=[]
    for k,(a,b) in printed.items():
        name='auxiliary.printed-'+k;z=labels[name];v=Q(z['rational']);u=Q(z['unit'])
        assert v==Q(z['value']) and v-2*u<a<=b<v+2*u
        if k.endswith('-transfer'):
            assert 0<a<=b<v
            role='upper'
            nearest=None
        else:
            assert v-u<a<=b<v+u
            m=round(a/u)
            assert m==round(b/u) and (m-Q(1,2))*u<a<=b<(m+Q(1,2))*u
            nearest=dec(m*u)
            role='nearest'
            if m*u!=v:
                assert a>v and m*u==v+u
                role='lower'
                exceptions.append(k)
        displays[name]=dict(raw=z['value'],role=role,nearest=nearest,unit=str(u),**table(a,b))
    assert sorted(exceptions)==['P1-high','P1-low']
    assert len(displays)==12 and set(displays)==set(labels)
    return dict(strict=result,decimal_checks=displays,room=dec(q(14)[0]-q(13)[1]))


def minima():
    import ycert
    assert Path(ycert.__file__).resolve()==Path('code/ref2/ycert.py').resolve()
    r=ycert.Ref(verbose=False)
    B=ycert.ybuild(r)
    assert ctx.prec>=500
    p=[(-48,6219),(71,6219),(-47,6219),(89,6219),(-48,6303),(-48,None),(71,None),(89,None)]
    result=[evaluate(r,B,fmpq(ap,10000),None if a1 is None else fmpq(a1,10000)) for ap,a1 in p]
    assert len(result)==8
    return dict(results=result,b=str(r.bq),b_err=pair(r.Eb),b_offset='1e-32',supplement='1e-23')


def invoke(cert, tree, out, kind, work):
    sys.path.insert(0,str(cert/'driver'))
    import compare
    assert Path(compare.__file__).resolve()==cert/'driver/compare.py'
    name = 'p1cert' if kind=='minima' else kind
    assert name in (*kinds,'table','criterion')
    sid = ('ref2.' if name in kinds else 'ref.') + name
    spec, = [s for s in read(cert/'steps.json')['steps'] if s['id']==sid]
    work.mkdir(parents=True,exist_ok=False)
    with contextlib.chdir(work):
        Path('cert_details').mkdir()
        for p in set(spec['code']+spec['inputs']+[spec['script']]):
            if kind=='minima' and p==spec['script']:
                continue
            assert p not in spec['outputs'] and not Path(p).exists()
            Path(p).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(tree/p,p)
            assert digest(Path(p))==digest(cert/p)
        for p in spec['outputs']:
            Path(p).parent.mkdir(parents=True,exist_ok=True)
        script=Path(spec['script']).resolve()
        src,=[q for q in spec['outputs'] if q.endswith('.json')]
        sys.path.insert(0,str(script.parent))
        doc=read(tree/src)
        assert not spec['args']
        sys.argv=[spec['script']]
        with Path(spec['stdout']).open('x') as stream,contextlib.redirect_stdout(stream):
            if kind=='minima':
                assert not script.exists()
                data=minima()
            elif kind=='table':
                data=verify(tree)
            elif kind=='criterion':
                data=criterion(script,doc)
            else:
                data=inspect(script,doc)
        if kind!='minima':
            for p in spec['outputs']:
                st,why=compare.files(tree/p,Path(p),p)
                assert st in ('identical','equal up to timing'),(p,why)
        reports={'name':kind,'input':{p:digest(Path(p)) for p in spec['inputs']},'records':data,
                 'details':{p.name:digest(p) for p in sorted(Path('cert_details').glob('*'))}}
        out.write_text(json.dumps(reports,sort_keys=True,indent=1,allow_nan=False)+'\n')


def collect_auxiliary(d, source, cert):
    rows=[]
    def include(group,key,a,b,**kw):
        assert a<=b
        rows.append(dict(group=group,name=key,**table(a,b),**kw))
    counts={}
    for k in kinds:
        record=d['real-'+k]
        original=source[k]
        seen={}
        for entry in record['rows']:
            a,b=ends(entry)
            name,p=entry['name'],entry['alpha']
            fragment=entry['written']
            u,v=show(fragment['mid'])
            assert u<=a<=b<=v
            idx=seen.setdefault(name,{})
            assert p not in idx
            idx[p]=entry
            if p in ('','89/10000'):
                assert fragment==original[name]
            short_contains=Q(fragment['lo'])<=a<=b<=Q(fragment['hi'])
            include(k,name,a,b,alpha=p,x=entry.get('x',''),
                    retained=p in ('','89/10000'),short_contains=short_contains)
        assert set(seen)=={key for key,v in original.items() if isinstance(v,dict) and 'mid' in v}
        assert len(seen)==dict(p1cert=38,q1cert=31,ycert=65)[k]
        for v in seen.values():
            assert set(v)=={''} or (k=='p1cert' and set(v)=={'-3/625','71/10000','89/10000'})
        counts[k]=sum(1 for r in rows if r['group']==k and r['retained'] and not r['short_contains'])
    assert len(rows)==142 and sum(1 for r in rows if r['retained'])==134
    y=d['real-ycert']
    q=d['real-q1cert']
    p=d['real-p1cert']
    assert p['common']==y['common'] and len(p['common'])==10
    assert len(y['jumps'])==36 and sum(r['large'] for r in y['jumps'])==3
    for r in y['jumps']:
        a,b=ends(r['value'])
        t=Q('1e-8')
        if r['large']:
            assert a>t or b< -t
        else:
            assert -t<a<=b<t
    assert len(q['values'])==17 and len(q['next_values'])==7
    assert max(ends(r)[1] for r in q['next_values'])==ends(q['values']['next_max'])[1]
    assert set(y['values'])==set(source['ycert']['errors']) and len(y['values'])==11
    claims={'residual':'residual','EY':'Y-error','EYx1':'Y-error-2','EYx2':'Y-error-3',
            'EY1':'dY-error','EzF':'zeta-error','Ez1':'dzeta-error','Ez2':'ddzeta-error'}
    d['ycert']={'errors':{}}
    specs=read(cert/'claims.json')['claims']
    for key,r in y['values'].items():
        a,b=ends(r)
        raw=source['ycert']['errors'][key]
        ceil=Q(math.nextafter(math.nextafter(raw,math.inf),math.inf))
        assert 0<a<=b<=ceil
        if key in claims:
            name='auxiliary.'+claims[key]
            assert specs[name]['relation']=='<=' and ceil<Q(specs[name]['rational'])
            d['ycert']['errors'][key]={'claim':name}
        include('Y-errors',key,a,b,reader_upper=dec(ceil),headroom=str(ceil-b))
    transfers={key[2:] for key in source['q1cert'] if key.startswith('T_')}
    assert len(transfers)==9 and transfers<=set(q['values'])
    for key,r in q['values'].items():
        a,b=ends(r)
        extra={}
        if key in transfers:
            assert 0<=a<=b
            extra['short_upper_contains']=Q(source['q1cert']['T_'+key])>=b
        include('Q-transfer',key,a,b,**extra)
    for key,r in y['common'].items():
        include('Y-P-common',key,*ends(r))
    m=d['minima']
    assert len(m['results'])==8 and Q(m['b_err']['upper'])<Q('1e-32')
    for j,(r,i) in enumerate(zip(m['results'],[0,1,2,3,6,7,8,9],strict=True)):
        a,b=ends(r)
        u,v=ends(p['rows'][i])
        x=Q(r['point'])
        assert 0<a<=b and b-a<=Q('1e-15')
        assert (Q(m['b'])+Q('1e-32')<=x<1 if j<5 else 1<x<Q(6,5))
        assert r['leaf_count']*2-r['initial_pieces']==r['tested']
        if j<5:
            assert u<=a<=b<=v
        else:
            assert max(u,a)<=min(b,v)
        include('P-min',p['rows'][i]['name'],a,b,alpha=r['alpha'],a1=r['a1'],point=r['point'])
    assert len(rows)==188
    decisions=implications(d,cert)
    return dict(rows=rows,decisions=decisions,abbreviated_pairs_without_coverage=counts,
                line_count=len(rows),extra_calls=8,critical_jumps=3,
                covering_cells=sum(r['leaf_count'] for r in m['results']))


def summary(cert,tree,folder):
    d={}
    for kind in ['table','criterion',*kinds,'minima']:
        a=read(folder/(kind+'.json'))
        assert a['name']==kind
        for file,h in a['input'].items():
            assert digest(tree/file)==digest(cert/file)==h
        for file,h in a['details'].items():
            assert digest(tree/'cert_details'/file)==h
        d[('real-'+kind) if kind in kinds else kind]=a['records']
    assert len(d['table']['records'])==130 and len(d['table']['transfer_slack'])==16
    for entry in d['table']['records'].values():
        assert all(Q(v)>=0 for p in ('decimal_slack','displayed_slack') for v in entry[p])
    assert len(d['criterion']['bounds'])>0 and all(Q(z['margin'])>=0 for z in d['criterion']['bounds'])
    source={k:read(tree/'data/ref2'/(k+'.json')) for k in kinds}
    return collect_auxiliary(d,source,cert)


if __name__=='__main__':
    cert,tree,out,work=map(lambda s:Path(s).resolve(),sys.argv[1:5])
    invoke(cert,tree,out,sys.argv[5],work)
