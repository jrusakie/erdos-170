"""Cross-check a single Lean export, then feed it to a separate kernel."""
import json
from pathlib import Path
import re
from execute import need,sha,write_json
from catalog import AXIOMS

HERE=Path(__file__).resolve().parent
MODULE='Ruler170.WeightLimit'

def check_index(folder,index):
    need(json.loads((folder/'index.json').read_text(encoding='utf-8'))==index,'index changed')
    need(set(index['blocks'])=={'decls','expressions','extra','levels','mutated','names','strings'},'blocks')
    for block,expected in index['blocks'].items():
        need(sha(folder/(block+'.bin'))==expected,'index block changed')
    need(index['decls']==67271 and index['kinds']['axiom']==3,'declaration count')

def cross(r,toolchain,folder,index):
    check_index(folder,index)
    i=index['altered_numeral']
    out,err=r.run('cross',[toolchain/'bin/lean','-j1','-DElab.async=false','--run',HERE/'Cross.lean',
                           MODULE,folder,str(i)])
    check_index(folder,index)
    rows=out.read_text(encoding='utf-8').splitlines()
    need(not err.stat().st_size,'unexpected cross diagnostics')
    rejected=[row for row in rows if re.fullmatch(rf'ALTERED NUMERAL REJECTED \S+ {i}',row)]
    need(len(rejected)==1,'mutation in the index not rejected')
    need(re.fullmatch(r"CROSS PASS %d %d \d+"%(index['decls'],index['expressions']),rows[-1]),'cross output')
    need([int(t.split()[1]) for t in rows[:-1] if t not in rejected]==list(range(5000,index['decls']+1,5000)),
         'cross milestones')
    return dict(pass_line=rows[-1],rejection=rejected[0])

def prefix(packet,probe,out,field):
    """Truncate just after a named project theorem. Mutate one expression reference."""
    with packet.open('rb') as f,out.open('xb') as g:
        left=probe['offset']
        while left:
            buf=f.read(min(1048576,left))
            need(buf,'short stream')
            g.write(buf)
            left-=len(buf)
        line=f.readline()
        expected=json.loads(line)
        need(list(expected)==['thm'] and expected['thm']['levelParams']==[],'probe declaration')
        if field=='intact':
            g.write(line)
        else:
            need(field in ('type','value'),'unexpected mutation')
            ref=expected['thm'][field]
            need(type(ref) is int and ref!=probe[field],'unchanged probe')
            after=json.loads(line)
            after['thm'][field]=probe[field]
            g.write((json.dumps(after,ensure_ascii=False,separators=(',',':'))+'\n').encode())
            after['thm'][field]=ref
            need(after==expected,'unexpected mutation')
    return sha(out)

def check_one(r,binary,binary_hash,packet,packet_hash,mode,count,names):
    reject=mode in ('type','value')
    full=mode=='full'
    need(mode in ('intact','type','value','full'),'Nanoda mode')
    need(sha(packet)==packet_hash and sha(binary)==binary_hash,'stream or checker mismatch')
    tag='nanoda-'+mode
    cfg=r.work/(tag+'.config.json')
    settings=dict(use_stdin=True,num_threads=6,stack_size_bytes=536870912,
                  permitted_axioms=sorted(AXIOMS),unpermitted_axiom_hard_error=True,
                  nat_extension=True,string_extension=True,print_success_message=True,print_axioms=full)
    if full:
        types=r.work/'types.txt'
        with types.open('x'):pass
        settings.update(pp_declars=names,pp_to_stdout=False,pp_output_path=types.name,
                        pp_options=dict(all=False,explicit=False,universes=False,notation=True,proofs=False,
                                        indent=2,width=110,declar_sep='\n\n'))
    write_json(cfg,settings)
    cfg_hash=sha(cfg)
    with packet.open('rb') as f:
        out,err=r.run(tag,[binary,cfg],feed=f,code=101 if reject else 0)
    need(sha(packet)==packet_hash and sha(binary)==binary_hash and sha(cfg)==cfg_hash,'changed input')
    txt=out.read_text(encoding='utf-8').strip()
    if reject:
        need('assertion failed: self.def_eq(u, v)' in err.read_text(encoding='utf-8') and
             'no errors' not in txt,'expected rejection on definitional equality')
    else:
        need(txt==f'Checked {count} declarations with no errors','unexpected count')
        need(not err.stat().st_size,'unexpected Nanoda diagnostics')
    result=dict(packet_sha256=packet_hash,config_sha256=cfg_hash,declarations_supplied=count,rejection=reject)
    if full:
        raw=types.read_text(encoding='utf-8')
        printed=re.findall(r'^(?:theorem|def|inductive) ([^\s{]+?)(?:\.\{[^}]*\})? ',raw,re.M)
        axioms=re.findall(r'^axiom ([^\s{]+?)(?:\.\{[^}]*\})? ',raw,re.M)
        need(printed==names,'Nanoda printed roots')
        need(sorted(axioms)==sorted(AXIOMS),'Nanoda axioms')
        result.update(pp_sha256=sha(types),pp_roots=len(printed),pp_axioms=sorted(axioms))
    return result

def independent(r,binary,packet,index,spec):
    roots=[n for n,(_,_,role,_) in spec.items() if role=='additional']
    need(len(roots)==len(set(roots))==195,'Nanoda input')
    probe=index['nanoda_probe']
    need(spec[probe['name']][0]=='thm' and 0<probe['count']<=index['decls'],'control anchor')
    need(sha(packet)==index['packet_sha256'],'export changed')
    current=sha(binary)
    results=dict(binary_sha256=current,anchor=probe['name'])
    for mode in ('intact','type','value'):
        p=r.work/('anchor-'+mode+'.ndjson')
        h=prefix(packet,probe,p,mode)
        results[mode]=check_one(r,binary,current,p,h,mode,probe['count'],[])
    results['full']=check_one(r,binary,current,packet,index['packet_sha256'],'full',index['decls'],roots)
    return results
