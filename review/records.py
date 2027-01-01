"""Portable records of a specific verification. The local raw data are immutable.

For every captured text we record its raw SHA-256 digest and, when absolute
paths were shortened, the digest and text of the portable copy. Large
regenerable streams have an inventory entry instead of an embedded copy.
"""
import gzip, hashlib, json, os, re, shutil, sys, tarfile, tempfile
from pathlib import Path
from datetime import datetime, timezone
from source import ROOT,HERE,HEX,sha,need,index,canonical
import edition as ed
STAGES=('lean','independent','arithmetic','fresh','close')
ORDER={'lean':(), 'independent':('lean',), 'arithmetic':(), 'fresh':('lean','independent','arithmetic'),
       'close':('lean','independent','arithmetic','fresh')}
ROOT_MODULE='Ruler170.WeightLimit'
AXIOMS=['Classical.choice','Quot.sound','propext']
def now():return datetime.now(timezone.utc).isoformat(timespec='milliseconds')
def digest(b):return hashlib.sha256(b).hexdigest()
def json_bytes(data):return (json.dumps(data,ensure_ascii=False,allow_nan=False,sort_keys=True)+'\n').encode()
def new(path,body):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:f.write(body)
def put(path,data):new(path,json_bytes(data))
def val(path):return json.loads(path.read_bytes())
def pack(directory,target):
    # The outer file is the subject of the attestation.
    with target.open('xb') as out,gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0,compresslevel=5) as z:
        with tarfile.open(fileobj=z,mode='w|',format=tarfile.PAX_FORMAT) as tar:
            for name in sorted(index(directory)):
                f=directory/name
                h=tarfile.TarInfo(name)
                h.mode=0o644;h.size=f.stat().st_size
                with f.open('rb') as raw:tar.addfile(h,raw)
def unpack(src,folder):
    need(not folder.exists(),'use an empty destination')
    folder.mkdir()
    with tarfile.open(src,'r|gz') as tar:
        volume=0;seen=set()
        for h in tar:
            volume+=h.size
            path=Path(h.name)
            need(h.isreg() and not h.issparse() and not path.is_absolute() and '..' not in path.parts
                 and h.name==str(path) and h.name not in seen and len(h.name)<512 and '\\' not in h.name
                 and h.size>=0 and volume<512*2**20 and len(seen)<15000,'invalid archive member')
            seen.add(h.name)
            new(folder/path,tar.extractfile(h).read())
    listing=index(folder)
    need(listing.pop('SHA256SUMS',None) and canonical(listing)==(folder/'SHA256SUMS').read_bytes(),
         'portable inventory')
    return listing
def stage_names(stage):
    need(stage in STAGES,stage)
    return 'erdos170-'+stage+'.tar.gz'
def clean_bytes(body):
    need(not re.search(rb'/(?:Users|home|private/var/folders|private/tmp|srv/lean170)/|github_pat_|gh[pousr]_[A-Za-z0-9]{28,}|BEGIN .*PRIVATE KEY',body),
         'path or credential in public record')
def redactor(work,cfg):
    paths={str(work):'@WORK',str(ROOT):'@SOURCE',str(Path(sys.executable)):'@PYTHON',
           str(Path.home()):'@HOME'}
    if cfg:paths.update({cfg['toolchain']:'@TOOLCHAIN',cfg['nanoda']:'@NANODA',cfg['cache']:'@DEPENDENCIES'})
    if os.getenv('TMPDIR'):paths[os.environ['TMPDIR'].rstrip('/')]='@TEMPDIR'
    def convert(b):
        for k in sorted(paths,key=len,reverse=True):
            if k and k!='/':b=b.replace(k.encode(),paths[k].encode())
        clean_bytes(b)
        return b
    return convert
def capture(file,redact,full=True):
    need(file.is_file() and not file.is_symlink(),file.name)
    meta=dict(bytes=file.stat().st_size)
    if full:
        b=file.read_bytes()
        v=redact(b)
        meta.update(raw=digest(b),text=v.decode(),portable=digest(v))
    else:meta.update(raw=sha(file))
    return meta
def processes(ev,dest,tags,redact,large=()):
    with (dest/'processes.jsonl').open('xb') as out:
        for tag in tags:
            item={'tag':tag}
            for suffix in ('json','log','err'):
                path=ev/(tag+'.'+suffix)
                item[suffix]=capture(path,redact,not (tag in large and suffix=='log'))
            out.write(json_bytes(item))
def gather_lean(ev,dest,redact):
    tags=[]
    for stem in ('compiled','ordinary'):
        src=ev/(stem+'.ndjson')
        new(dest/src.name,src.read_bytes())
        tags.extend(json.loads(row)['tag'] for row in src.read_bytes().splitlines())
    checks=val(ev/'quality.json')
    tags+=sorted(checks['receipts'])
    tags+=sorted(v['tag'] for v in val(ev/'resolution-pass.json')['trials'].values())
    processes(ev,dest,tags,redact)
    return ['built.json','ordinary-pass.json','quality.json','check-sources.json','resolution-pass.json',
            'resolution.tsv','gates/current-axioms.roots.json','gates/current-original.comparison.json',
            'gates/current-headers.span.json']+sorted(str(f.relative_to(ev)) for f in ev.glob('neg-current-*.json'))+sorted(
             str(f.relative_to(ev)) for f in ev.glob('gates/current-*.pass.json'))
def gather_independent(ev,dest,redact):
    data=val(ev/'independent.json')['audit']
    tags=[v['tag'] for v in data['runs'].values()]+[v['time']['tag'] for v in data['nanoda'].values()]+[data['static']['tag']]
    processes(ev,dest,tags,redact,large=['external/export-proof'])
    # Object and graph census files are available by regeneration.
    main=ev/'external'
    table={};extras=[]
    for f in sorted(main.rglob('*')):
        if f.is_file():
            key=str(f.relative_to(ev))
            table[key]=dict(bytes=f.stat().st_size,sha256=sha(f))
            if f.suffix in ('.json','.txt') and f.stat().st_size < 24*2**20 and f.name not in (
                    t.removeprefix('external/')+'.json' for t in tags):
                extras.append(key)
    put(dest/'stream-inventory.json',table)
    return ['independent.json','built.json','quality.json']+extras
def gather_fresh(ev,dest,redact):
    processes(ev,dest,['fresh/'+ROOT_MODULE],redact)
    new(dest/'fresh.ndjson',(ev/'fresh.ndjson').read_bytes())
    return ['fresh-pass.json','built.json','ordinary-pass.json','resolution-pass.json']
def gather_close(ev,dest,redact):
    return ['built.json','ordinary-pass.json','fresh-pass.json','independent.json',
            'quality.json','quality-closed.json','reread.json','resolution-pass.json']
def deps(work,stage):
    parents={}
    for s in ORDER[stage]:
        a=work/'packs'/stage_names(s)
        snapshot=val(work/'public'/s/'report.json')
        saved=val(work/'bound'/(s+'.json'))
        need(saved['packet']==sha(a) and saved['report']==sha(work/'public'/s/'report.json'),'predecessor changed')
        need(snapshot['result']=='passed' and snapshot['stage']==s,'invalid predecessor')
        parents[s]=saved
    return parents
def generate(work,stage,base,starts,inputs,extra):
    dest=work/'public'/stage
    dest.mkdir(parents=True,exist_ok=False)
    ev=work/'proof'/'evidence'
    cfg=val(ev/'settings.json') if stage!='arithmetic' else None
    redact=redactor(work,cfg)
    records={}
    if cfg:
        need(cfg['mode']=='clean','wrong environment')
        names=globals()['gather_'+stage](ev,dest,redact)+['settings.json']
        for k in names:records[k]=capture(ev/k,redact)
        if stage=='lean':
            new(dest/'seed.json',(work/'seeds/report.json').read_bytes())
            records['nanoda-build.log']=capture(work/'kernel/build.log',redact)
            records['nanoda-build.json']=capture(work/'kernel/build-record.json',redact)
        if stage in ('independent','close'):
            new(dest/'supplement.json',(work/'supplement/report.json').read_bytes())
    if stage=='arithmetic':
        folder=work/'number'
        for f in (folder/'evidence').rglob('*'):
            if not f.is_file():continue
            k=str(f.relative_to(folder))
            need(not f.is_symlink() and f.resolve()==f,'arithmetic evidence')
            new(dest/k,f.read_bytes())
        new(dest/'arithmetic.json',(folder/'report.json').read_bytes())
    for f in sorted((work/'trace'/stage).glob('*.log')):
        records['trace/'+f.name]=capture(f,redact)
    put(dest/'observations.json',records)
    report=dict(schema='erdos-170-session-1',result='passed',stage=stage,verification=base,
                started=starts,completed=now(),parents=inputs,detail=extra,inventory=index(dest))
    put(dest/'report.json',report)
    lines=['# Erdős 170', '', '## '+stage.capitalize(),'', 'The recorded checks at this stage passed.',
           '', 'Source manifest SHA-256 ' + base['source']['manifest'], '',
           'Times in UTC. CPU and elapsed seconds are separate in the process records.',
           'A full verification requires all five stages.',
           'This report records the checks performed on the identified source revision.',
           'Section 12 of the article and CLAIMS.md describe the theorem statements and their scope.','',
           'See review/README.md for scope, absolute path markers and reproduction.','']
    new(dest/'REPORT.md','\n'.join(lines).encode())
    for name in index(dest):clean_bytes((dest/name).read_bytes())
    new(dest/'SHA256SUMS',canonical(index(dest)))
    folder=work/'packs';folder.mkdir(exist_ok=True)
    packet=folder/stage_names(stage);pack(dest,packet)
    return packet
