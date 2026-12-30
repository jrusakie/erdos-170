"""Fresh, single-thread extraction of only the original official Mathlib cache."""
from guard import *
from collections import Counter
cache=B.parent/'ship-run/work/lean/mathlib-cache'
u=B/'unpack'
m=get(S/'focus_manifest.json')
assert sha(S/'focus_manifest.json')==get(E/'clean.json')['main']
rev='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
need(rev==m['revisions']['mathlib'],'mathlib rev')
def archive(f):
    need(f.suffix=='.ltar' and f.resolve()==f,'cache path')
    with f.open('rb') as g:header=g.read(768)
    trace=header[12:].split(b'\0')[0].decode()
    need(header[:4]==b'LTR3' and ('git=mathlib4@'+rev+'\0').encode() in header and
         trace.endswith('.trace') and '..' not in Path(trace).parts and not Path(trace).is_absolute(),('archive identity',f))
    key=('mathlib/'+trace[2:] if trace.startswith('./') else trace.removeprefix('.lake/packages/'))[:-6]
    need(key+'.olean' in m['libraries'],('unknown external',key))
    return dict(name=f.name,sha=sha(f),bytes=f.stat().st_size,trace=trace,key=key)
def unpack(tag,items,base):
    need(not safe(host(True),base),'unsafe to unpack')
    cfg=E/('ltar-'+tag+'.input.json')
    put(cfg,[str(cache/i['name']) for i in items])
    for i in items:
        need(not (u/i['trace']).exists() and sha(cache/i['name'])==i['sha'],'destination or cache changed')
    with cfg.open('rb') as f:
        rr=run('ltar-'+tag,[BIN/'leantar','--jobs','1','-x','-j','-'],cwd=u,stdin=f,base=base,
               custom={'RAYON_NUM_THREADS':'1'},seconds=90,rss=4*G)
    for i in items:
        stem=u/i['trace'][:-6]
        for suf in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
            part=Path(str(stem)+suf)
            h,z,*_=m['libraries'][i['key']+suf]
            need(part.is_file() and part.resolve()==part and part.stat().st_size==z and sha(part)==h,('extraction or SHA',part))
    need(base['disk']-rr['end']['disk'] <18*G,'disk budget')
    print(tag,len(items),round(rr['elapsed'],2),rr['peak'],rr['end']['disk'],flush=True)
    return rr['elapsed']
if __name__=='__main__':
    base=host(True)
    mode=sys.argv[1]
    if mode=='pilot':
        need(not list(u.iterdir()),'unpack must start empty')
        item=archive(min(cache.glob('*.ltar')))
        put(E/'cache-pilot.json',dict(archive=item,leantar=sha(BIN/'leantar'),base=base,script=sha(__file__)))
        unpack('pilot',[item],base)
    elif mode=='rest':
        sample=get(E/'cache-pilot.json')
        need(sample['leantar']==sha(BIN/'leantar') and sample['script']==sha(__file__),'extractor')
        need(not safe(base,sample['base']),'host')
        allfiles=[archive(f) for f in sorted(cache.glob('*.ltar'))]
        need(len(allfiles)==9117 and allfiles[0]==sample['archive'],'cache inventory')
        keys={name[:-6] for name in m['libraries'] if name.endswith('.olean') and not name.startswith('formal_conjectures/') and
            not name.startswith('mathlib/.lake/build/lib/lean/Cache/')}
        need(len(keys)==9117 and keys=={i['key'] for i in allfiles},('inventories',len(keys)))
        put(E/'ltars.json',dict(files=allfiles,commit=rev,counts=Counter(a['key'].split('/')[0] for a in allfiles),
            origin='https://cache.mathlib.org/mathlib4-master',location=str(cache),leantar=sha(BIN/'leantar')))
        total=get(E/'ltar-pilot.json')['elapsed']
        for j in range(1,len(allfiles),500):
            need(total<810,'extraction budget')
            total+=unpack(f'{j:04d}',allfiles[j:j+500],sample['base'])
        put(E/'cache.json',dict(seconds=total,ltars=sha(E/'ltars.json'),end=host(True),script=sha(__file__)))
    else: raise ValueError(mode)
