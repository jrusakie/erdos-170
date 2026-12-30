"""Evidence chain for the official, isolated #170 run. No project artifact fallback."""
from guard import *
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import os, sys, re, json, shutil, time, hashlib, subprocess as sp
from collections import Counter,defaultdict
import fcntl
C=B/'checks'
U=C/'lean'
V=B/'vendor'
PATHS=[OUT,T/'lib/lean',V]
PY=Path('/usr/bin/python3')
SCOPE=get(E/'cloud-build-pass.json')
PLAN=get(E/'plan.json')
ROOT='Ruler170.WeightLimit'
QUESTION='Ruler170.FocusQuestion'
S13='Ruler170.Focus.Lite.Path.Section13.paidS13'
NANO=B.parent/'nanoda/target/release/nanoda_bin'
NANO_BUILD=B.parent/'nanoda-build.json'
NANO_SHA=get(NANO_BUILD)['sha256'] if NANO_BUILD.is_file() else None
STANDARD={'propext','Quot.sound','Classical.choice'}
CLASS=[tuple(s.split('\t')) for s in (C/'roots.tsv').read_text().splitlines()]
ROOTS=[n for k,n in CLASS]
THEOREMS=[n for k,n in CLASS if k!='def']
need(len(ROOTS)==len(set(ROOTS))==170 and len(THEOREMS)==113,'review set')
EXPECTED_ROOTS={ROOT,QUESTION,'Ruler170.FocusDetermination','Ruler170.FastSigns','Ruler170.WeightRule'}
REQUIRED={'Ruler170.Balanced.seven','Ruler170.Arithmetic.formula','Ruler170.Arithmetic.certified','Ruler170.value_eq',
          'Ruler170.Question.erdos170','Erdos170.erdos170.restricted_lower','Erdos170.erdos170.effective_limit',
          'Erdos170.erdos170.lower_by_rigidity','Erdos170.erdos170.minimizers',
          *['Ruler170.Weights.'+s for s in ('determination','limit','elementary','integer_criterion')]}
need(REQUIRED<=set(THEOREMS) and EXPECTED_ROOTS<=PLAN['sources'].keys(),'missing named goal')
def unquote(s):return s.replace('«2d»','2d').replace('«3d»','3d')
def log(tag,suffix='log'):return E/(tag+'.'+suffix)
def readlog(tag):return log(tag).read_text()
def batchlock():
    fd=os.environ.get('LINUX_GATES_FD')
    lock=(B/'building.lock').open('a') if fd is None else os.fdopen(int(fd),'a')
    need(os.path.samefile(lock.fileno(), B/'building.lock'), 'wrong inherited lock')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    return lock
def same(digest,actual,description='hash'):
    need(digest==actual,(description,digest,actual))
def prerequisite():
    t=get(E/'built.json')
    same(t['ledger'],sha(E/'compiled.ndjson'),'build ledger')
    same(t['plan'],sha(E/'plan.json'),'build lock')
    need(t['compiled']==len(PLAN['order']),'partial compilation')
    confirm_inputs()
def verify_receipt(tag,code=0):
    r=get(log(tag,'json'))
    need(r['exit']==code and r['stop'] is None,(tag,'status',r['exit'],r['stop']))
    need(0<r['peak']<=r['rss_limit'] and 0<r['elapsed']<=r['seconds_limit'],(tag,'budget'))
    need(r['environment']['LEAN_NUM_THREADS']=='1' and r['argv'][:5]==list(map(str,PREFIX)),(tag,'options'))
    same(r['stdout_sha'],sha(log(tag)),tag+' output')
    same(r['stderr_sha'],sha(log(tag,'err')),tag+' stderr')
    need(not re.search(r'PANIC|Segmentation fault|Abort trap|Bus error|terminated by signal|Aborted \(core dumped\)',log(tag,'err').read_text(errors='replace')),(tag,'fatal error'))
    return r
def checked(tag,cmd,*,cwd=P,seconds=300,rss=10*G,base=None,stdin=None,custom=None,expect=0,period=.65):
    need(not log(tag,'json').exists(),('use a new tag',tag))
    try:
        run(tag,cmd,PATHS,cwd=cwd,seconds=seconds,rss=rss,base=base,stdin=stdin,custom=custom,period=period)
    except RuntimeError:
        if expect==0 or not log(tag,'json').exists():raise
    r=verify_receipt(tag,expect)
    need(r['cwd']==str(cwd) and r['environment']['LEAN_PATH']==env(PATHS)['LEAN_PATH'] and r['argv'][5:]==list(map(str,cmd)),(tag,'effective command'))
    print(r['end']['utc'],tag,'exit',r['exit'],'seconds',round(r['elapsed'],2),'RSS',r['peak'],flush=True)
    return r
def printed_axioms(s):
    out=[]
    rows=iter(s.splitlines())
    for line in rows:
        # The formatter wraps a long #print axioms record after each comma.
        if re.fullmatch(r"'([^']+)' depends on axioms: \[.*,",line):
            while line.endswith(','):
                cont=next(rows,'')
                need(re.fullmatch(r' +[^\s,\[\]]+[,\]]',cont),('incomplete axioms',line,cont))
                line+=' '+cont.lstrip()
        p=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
        q=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if p:
            a=p[2].split(', ')
            need(set(a)<=STANDARD and len(a)==len(set(a)),('axioms',line))
            out.append((p[1],a))
        elif q:out.append((q[1],[]))
        elif 'depends on axioms:' in line or 'does not depend on any axioms' in line:
            raise RuntimeError(('bad axiom record',line[:300]))
    return out
def reach(start,edges):
    seen=set();todo=list(start)
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n);todo.extend(edges[n])
    return seen
def clean_text(s,label,warn=True):
    blocked=['uses `sorry`',"uses 'sorry'",'sorryAx','error:','PANIC','[fatal]','Lean.ofReduceBool','Lean.ofReduceNat']
    if warn:blocked.append('warning:')
    need(not any(b in s for b in blocked),('diagnostic',label,[l[:160] for l in s.splitlines() if any(b in l for b in blocked)][:6]))

# Linux controls, appended by linux_gates.py. Inputs under B and S were locked at
# preparation. Old absolute paths and old successful receipts have no authority.
def confirm_inputs():
    manifest = get(E / 'linux-gates-inputs.json')
    for f, h in manifest['files'].items():
        same(h, sha(B / f), 'locked ' + f)
    c = get(E / 'check-sources.json')
    same(c['plan'], sha(E / 'plan.json'), 'plan')
    for root, values in ((B, c['files']), (S, c['work'])):
        for f, h in values.items():
            same(h, sha(root / f), f)
    same('a5a8046a4899523016038a5f14465865c2e90971fa35f153d653a77bc4feac81',
         sha(S / 'focus_manifest.json'), 'sharp')
    same('ed5d8a627e109734ae27fa4af96535c2a82036501e5c43ee5db7581916712f78',
         sha(S / 'route/wsave1.snapshot.json'), 'weights')
    same(PLAN['statement'], sha(C / 'work/sharp/route/statement/FormalConjectures/ErdosProblems/170.lean'),
         'upstream statement')
    same(PLAN['statement'], sha(B.parent / 'upstream/170.lean'), 'independent FC copy')
    lock = get(E / 'dependencies.lock.json')['packages']
    same(PLAN['revisions'], {p['name']:p['rev'] for p in lock}, 'dependency pins')
    same(len(lock), len(PLAN['revisions']), 'unique packages')
    same(get(E / 'notation-flag.json')['digest'],
         sha(A / '.lake/packages/formal_conjectures/lakefile.toml'), 'FC configuration')
    same(SCOPE, get(E / 'cloud-build-pass.json'), 'Linux inventory')
    for k, f in [('build', 'built.json'), ('ledger', 'compiled.ndjson'), ('plan', 'plan.json')]:
        same(SCOPE[k], sha(E / f), 'Linux ' + k)
    need(SCOPE['compiled'] == len(PLAN['order']) == 2744, 'partial Linux build')
    need({'lean', 'leanchecker', 'lake'} <= set(SCOPE['tools']), 'incomplete tool inventory')
    for f, h in SCOPE['tools'].items():
        same(h, sha(BIN / f), 'tool ' + f)
    # The independent check builds Nanoda separately. If available, bind it to
    # its own binary and revision. A missing binary cannot pass its own checker.
    if NANO_SHA is not None:
        same(NANO_SHA, sha(NANO), 'Nanoda')
        same('7aa17cf6d5aca6a298db935f5a317076db2d1e25',
             query(['/usr/bin/git', '-C', str(NANO.parents[2]), 'rev-parse', 'HEAD']), 'Nanoda revision')
        same('b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2',
             sha(NANO.parents[2] / 'Cargo.lock'), 'Nanoda Cargo.lock')
    for folder in (B, P, E, *PATHS):
        need(folder.resolve() == folder, ('noncanonical path', folder))
    need(not any(a.is_symlink() for a in P.rglob('*')), 'symbolic link in project')
    for name, digest in get(B / 'negative/fixtures.json').items():
        same(digest, sha(B / 'negative' / name), name)
    same((B / 'negative/MissingBlock-public.lean').read_bytes(),
         b'module\n' + (B / 'negative/MissingBlock.lean').read_bytes(), 'public import diagnostic')


def linux_inventory():
    """Check all vendor files against the Linux extraction, independently of timing."""
    meta, layers = get(E / 'vendor.json'), get(E / 'ltars.json')
    lib = meta['files']
    need(len(lib) == 9117*5 and len(layers['files']) == 9117, 'vendor scope')
    need(not any('FormalConjectures' in f for f in lib), 'FC object from vendor')
    same(set(lib), {str(f.relative_to(V)) for f in V.rglob('*') if f.is_file()}, 'vendor files')
    cache = B.parent / 'cache'
    receipt = B / 'anchors/ltars.json'
    same('ac93d00c55e862434fb053c3db86215702904de6548058bb2868fd3e30e0956e',
         sha(receipt), 'pinned cache manifest')
    pin = get(receipt)
    same(pin['commit'], PLAN['revisions']['mathlib'], 'Mathlib cache pin')
    archives = {x['name']: x['sha'] for x in pin['files']}
    same(archives, {x['name']: x['sha'] for x in layers['files']}, 'cache digests')
    same(9117, len(archives), 'unique cache archives')
    def examine_archive(item):
        name, digest = item
        f = cache / name
        need(f.resolve() == f and sha(f) == digest, ('archive', name))
    def examine(item):
        path, (package, digest, size) = item
        f = V / path
        need(f.resolve() == f and f.stat().st_size == size and sha(f) == digest, ('dependency', path))
    with ThreadPoolExecutor(max_workers=min(16, len(os.sched_getaffinity(0)))) as pool:
        for _ in pool.map(examine_archive, archives.items()):
            pass
        for _ in pool.map(examine, lib.items()):
            pass
    return {'vendor': sha(E / 'vendor.json'), 'archives': sha(E / 'ltars.json')}


def check_build(label, full_vendor=True):
    """Linux build verification. Chronology respects the DAG, not a serial Mac order."""
    prerequisite()
    need(full_vendor, 'the complete dependency inventory is required')
    same(env(PATHS)['LEAN_PATH'],
         sp.check_output([BIN / 'lake', 'env', '/usr/bin/printenv', 'LEAN_PATH'],
                         cwd=P, env=env([V]), text=True).strip(), 'Lake paths')
    ledger = [json.loads(line) for line in (E / 'compiled.ndjson').read_text().splitlines()]
    same(Counter(PLAN['order']), Counter(r['name'] for r in ledger), 'module multiplicity')
    same(len(ledger), len({r['tag'] for r in ledger}), 'distinct receipt tags')
    prior, add = get(S / 'focus_manifest.json'), get(S / 'route/wsave1.snapshot.json')
    historic = {**prior['external'], **{'Ruler170.' + n: v for n, v in
                                       (prior['modules'] | add['modules']).items()}}
    expected, warnings, changed = {}, set(), []
    stat, diagnostics = Counter(), set()
    printed = size = peak = 0
    elapsed = 0.
    from dispatch170 import prefix960, build_budget
    prefix960()
    times = {}
    for rec in ledger:
        n, tag = rec['name'], rec['tag']
        same(tag, 'build/' + n, 'module tag')
        d = PLAN['sources'][n]
        p, o = rel(n).with_suffix('.lean'), rel(n).with_suffix('.olean')
        same(d['source'], sha(P / p), n)
        same(d['source'], rec['src'], n + ' recorded source')
        same(rec['receipt'], sha(log(tag, 'json')), tag)
        rr = verify_receipt(tag)
        same(expected_guard(tag), rr['supervisor'], n + ' supervisor')
        same(rr['end']['utc'], rec['end'], n + ' time')
        same([rr['peak'], rr['elapsed']], [rec['rss'], rec['elapsed']], n + ' profile')
        flags = []
        if n == 'FormalConjecturesForMathlib.Computability.TuringMachine.Notation':
            flag = get(E / 'notation-flag.json')
            same(flag['source'], d['source'], 'notation')
            same(flag['name'], n, 'notation target')
            same(flag['flag'], '-Dpp.unicode.fun=true', 'notation pp')
            flags.append(flag['flag'])
        cmd = [BIN / 'lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
               *flags, '-o', (OUT / o).relative_to(P), p]
        same(rr['argv'][5:], list(map(str, cmd)), 'command ' + n)
        same(rr['cwd'], str(P), 'cwd ' + n)
        same(rr['environment'], env(PATHS), 'environment ' + n)
        need(rr['seconds_limit'] == build_budget(tag) and rr['rss_limit'] == 10*G, ('budget', n))
        start, end = [datetime.fromisoformat(rr[k]['utc']).timestamp() for k in ('start', 'end')]
        need(start <= end, ('reversed clock', n))
        times[n] = (start, end)
        same(rec['outputs'], parts(n), n + ' objects')
        need((OUT / o).is_file() and len(rec['outputs']) == 5, ('object scope', n))
        for t, digest in rec['outputs'].items():
            f = OUT / o.parent / t
            need(f not in expected, ('duplicate object', f))
            expected[f] = digest
            a = f.stat()
            size += a.st_size
            need(start - .01 <= a.st_mtime <= end + .01, ('object timestamp', n, t))
        if n in historic and rec['outputs'] != historic[n]['objects']:
            changed.append(n)
        s = readlog(tag) + '\n' + log(tag, 'err').read_text()
        clean_text(s, n, False)
        lines = s.splitlines()
        for i, line in enumerate(lines):
            if 'warning:' in line:
                warnings.add(n)
                msg = line.split('warning:', 1)[1].strip() or lines[i+1].strip()
                diagnostics.add((log(tag).name, line, msg))
        ax = printed_axioms(s)
        printed += len(ax)
        if n.startswith('Ruler170.FocusRun'):
            need(ax and all(xs == ['propext'] for _, xs in ax), ('focus axioms', n, ax))
        elapsed += rr['elapsed']
        peak = max(peak, rr['peak'])
        stat[d['kind']] += 1
    for n, (start, _) in times.items():
        for dep in PLAN['sources'][n]['own']:
            need(times[dep][1] <= start, ('unbuilt dependency', n, dep))
    same(set(expected), {p for p in OUT.rglob('*') if p.is_file()}, 'output files')
    need(not any(p.is_file() and ('.olean' in p.name or p.name.endswith(('.ir', '.ir.sig', '.ilean')))
                 and p not in expected for p in P.rglob('*')), 'unlogged artifacts')
    same({str(f.relative_to(P)) for f in P.rglob('*.lean')},
         {str(rel(n)) + '.lean' for n in PLAN['order']}, 'project sources')
    reviewed = {(f,l,d.strip()) for f,l,d in get(E / 'reviewed-warnings-01.json')}
    need(diagnostics == reviewed, ('changed warnings', list(diagnostics ^ reviewed)[:6]))
    inventory = linux_inventory()
    aggregate = hashlib.sha256(''.join(f'{expected[f]}  {f.relative_to(OUT)}\n'
                                        for f in sorted(expected)).encode()).hexdigest()
    result = dict(utc=utc(), sources=len(ledger), groups=stat, elapsed=elapsed, peak=peak,
                  printed=printed, outputs=len(expected), bytes=size, warnings=sorted(warnings),
                  different_from_historical=sorted(changed), vendor_checked=True, **inventory,
                  work=sha(E / 'compiled.ndjson'), sources_digest=PLAN['sha256'],
                  combined_objects=aggregate, inventory=sha(E / 'cloud-build-pass.json'))
    put(E / (label + '.json'), result)
    print('BUILD RECORDS', len(ledger), stat, peak, len(expected), 'warnings', len(warnings), flush=True)
    return result
