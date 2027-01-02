"""Portable input checks for the two pinned Lean release profiles."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import platform
import sys
from execute import need,sha

TOOLS={
    ('darwin','arm64'):(
        'a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e',
        'f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897'),
    ('linux','x86_64'):(
        'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
        '8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5')
}
OBJECTS='2b212905324e1112504d8fdbdb99314bd982545d664c0722be0e6fea14e36791'
VENDOR='21cebb6d6c8384b6a37ca5ca501ffa330ceb51d757ccec0a8ed4ae7cccfdcf20'
ORIGIN='https://github.com/ammkrn/nanoda_lib.git'
REVISION='7aa17cf6d5aca6a298db935f5a317076db2d1e25'
INVENTORY='743d990d57bf497de09e5edd22289fad7c8b9a83c426a0c40cb676e0158b37fe'
LOCK='b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2'
EXT=('.olean','.olean.private','.olean.server','.ir','.ir.sig')

def tools(key,compiler,exporter):
    need(key in TOOLS,'supported release profiles are macOS arm64 and Linux x86_64')
    need((compiler,exporter)==TOOLS[key],'tool identity')
    return dict(platform='-'.join(key),lean_sha256=compiler,leanexport_sha256=exporter)

def provenance(binary):
    base=binary.parents[2]
    record=base/'build-record.json'
    data=json.loads(record.read_bytes())
    need(data['revision']==REVISION and data['origin']==ORIGIN and data['inventory']==INVENTORY
         and data['binary']==sha(binary) and data['lock']==LOCK and data['locked'] is True
         and data['release'] is True and data['log']==sha(base/'build.log'),'Nanoda provenance')
    return dict(nanoda_sha256=data['binary'],nanoda_revision=REVISION,nanoda_record_sha256=sha(record))

def tree(path):
    files=[]
    for f in path.rglob('*'):
        need(not f.is_symlink(),'linked product in input tree')
        if f.is_file():files.append(f.relative_to(path))
    return files

def manifest(path,paths):
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        return ''.join(f'{v}  {n}\n' for n,v in zip(paths,pool.map(sha,(path/n for n in paths)),
                                                       strict=True)).encode('utf-8')

def objects(project):
    lib=project/'.lake/build/lib/lean'
    products=[]
    for base in [project]+[project/p for p in ('Ruler170','FormalConjecturesForMathlib',
                                                'FormalConjecturesUtil','SparseRulers')]:
        for f in (base.glob('*.lean') if base==project else base.rglob('*.lean')):
            products.extend(f.relative_to(project).with_suffix(ext) for ext in EXT)
    need(lib.resolve()==lib and len(products)==len(set(products))==13745
         and set(products)==set(tree(lib)),'project product inventory')
    data=manifest(lib,sorted(products))
    need(hashlib.sha256(data).hexdigest()==OBJECTS,'project product commitments')
    return data

def vendor_digest(vendor):
    names=sorted(f.as_posix() for f in tree(vendor))
    need(len(names)==45585,'vendor product inventory')
    need(hashlib.sha256(manifest(vendor,names)).hexdigest()==VENDOR,'vendor product commitments')
    return VENDOR

def platform_input(toolchain,binary):
    out=tools((sys.platform,platform.machine()),sha(toolchain/'bin/lean'),sha(toolchain/'bin/leanexport'))
    out.update(provenance(binary))
    return out
