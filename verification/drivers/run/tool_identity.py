"""Supplementary read-only fingerprint of the installed standard toolchain."""
from guard import *
BINS=['lean','leanchecker','lake','leantar','leanexport']
LIMIT=8388608
def tree():
    files=[f for f in (T/'lib/lean').rglob('*') if f.is_file()]+[BIN/f for f in BINS]
    return sorted(files,key=lambda f:(f.suffix!='.dylib',str(f)))
def state(f):
    m=f.stat()
    return [m.st_dev,m.st_ino,m.st_size,m.st_mtime_ns,m.st_ctime_ns]
def collect(token):
    t0=time.monotonic();start=utc()
    first=get(E/'clean.json')
    before=datetime.fromisoformat(first['host']['utc']).timestamp()
    files=tree()
    need(len([p for p in files if p.suffix=='.dylib'])==5,'library set')
    need(len([p for p in files if p.suffix=='.olean'])==2591,'toolchain objects')
    total=0;rows={};later=[]
    for i,p in enumerate(files):
        if i==5: print('libraries',len(rows),total,utc(),flush=True)
        a=state(p)
        key=str(p.relative_to(T))
        need(p.resolve()==p and key not in rows,('path',p))
        if max(a[-2:])>before*10**9:later.append(key)
        h=hashlib.sha256()
        with p.open('rb') as src:
            while data:=src.read(256*1024):
                h.update(data)
                total+=len(data)
                delay=total/LIMIT-(time.monotonic()-t0)
                if delay>.03:time.sleep(delay)
        need(a==state(p),('changed under read',p))
        rows[key]=[h.hexdigest(),*a]
        if p.name in BINS and p.name!='leantar':need(h.hexdigest()==first['tools'][p.name],p.name)
    need(files==tree() and all(state(p)==rows[str(p.relative_to(T))][1:] for p in files),'tree changed')
    need(not later,('new metadata',later[:8]))
    need(get(E/'ltars.json')['leantar']==rows['bin/leantar'][0],'leantar')
    digest=hashlib.sha256(''.join(f'{v[0]}  {k}\n' for k,v in sorted(rows.items())).encode()).hexdigest()
    put(E/('tool-manifest-'+token+'.json'),dict(start=start,finish=utc(),initial_release=sha(E/'clean.json'),sha=digest,
        script=sha(__file__),newer_than_first_run=later,total=total,entries=len(rows),tree=rows))
    print('CURRENT TREE',len(rows),total,digest,round(time.monotonic()-t0,2),flush=True)
def main(token,action):
    tag='tool-tree-'+token
    need(action in ('baseline','end'),'phase')
    run(tag,[sys.executable,'-Bu',__file__,token,'collect'],(),cwd=B,seconds=540,rss=128*1024**2,period=1)
    t=get(E/(tag+'.json'))
    data=get(E/('tool-manifest-'+token+'.json'))
    if action=='end':
        pre=get(E/'tool-baseline.json')
        need(sha(E/pre['manifest'])==pre['manifest_sha'],'start evidence')
        previous=get(E/pre['manifest'])
        for k in ('initial_release','sha','entries','newer_than_first_run','total','tree','script'):need(previous[k]==data[k],k)
    name='tool-manifest-'+token+'.json'
    put(E/('tool-'+action+'.json'),dict(when=utc(),label=token,manifest=name,manifest_sha=sha(E/name),
       bytes=data['total'],digest=data['sha'],count=data['entries'],log=tag,sha=sha(E/(tag+'.json')),
       raw=t['stdout_sha'],rss=t['peak'],seconds=t['elapsed']))
    print(action,data['entries'],data['total'],data['sha'],t['elapsed'],t['peak'])
if __name__=='__main__':
    token,action=sys.argv[1:]
    if action=='collect':collect(token)
    else:main(token,action)
