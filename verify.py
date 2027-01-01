#!/usr/bin/env python3
"""verify.py -- checks the certificates of the paper on Erdos Problem 170.  Python >= 3.12; this driver uses the standard library only, the steps
it starts need the packages of certificates/requirements.txt (use the Python of that environment, or --python PATH).

  python3 verify.py list                         groups, steps, estimated time and memory
  python3 verify.py integrity                    SHA-256 of every distributed file against certificates/MANIFEST.json: nothing missing, nothing extra
  python3 verify.py validate [--quick | --full [--clean]] [--only GROUP ...] [--jobs N] [--work DIR] [--resume]
                                                 mathematical validation: runs the steps in a disposable copy and compares the results with
                                                 certificates/claims.json in exact rational arithmetic.  --quick (default): stored results replace the
                                                 long steps, which are listed as not recomputed; --full: every step of the proof and every cross-check.
  python3 verify.py regenerate [--only GROUP ...] [--jobs N] [--work DIR] [--resume]
                                                 recomputes the reproducible outputs and compares them with the stored ones
  python3 verify.py controls [--only GROUP ...] [--jobs N] [--work DIR]
                                                 negative controls: altered inputs that must be rejected, each for the stated reason

Exit status 0 = everything requested passed.  Nothing is written inside the package: without --work a temporary directory is created and its path is
printed.  With --work DIR --resume a run that was interrupted (or restricted to some groups) is continued in the same directory."""
import sys
if sys.version_info < (3, 12): sys.exit('verify.py needs Python 3.12 or later')
if not __debug__: sys.exit('verify.py requires Python assertions. Remove -O or -OO.')
sys.dont_write_bytecode = True
import argparse, datetime, hashlib, json, os, platform, shutil, signal, subprocess, tempfile, time
ROOT = os.path.dirname(os.path.abspath(__file__)); CERT = os.path.join(ROOT, 'certificates')
sys.path.insert(0, os.path.join(CERT, 'driver'))
GROUPS = ['reference', 'auxiliary', 'localization', 'data', 'identity', 'coercivity', 'kernels-legendre', 'kernels-mixture', 'kernels-uniform', 'cluster',
          'gap-excess-large', 'gap-excess-small', 'assembly', 'transfer']
MARK = 'verify-work.json'                                   # marks a directory made by this program


def say(*a): print(*a, flush=True)


def load_json(path):
    with open(path, encoding='utf-8') as fh: return json.load(fh)


def save_json(obj, path):
    with open(path + '.tmp', 'w', encoding='utf-8') as fh: json.dump(obj, fh, indent=1)
    os.replace(path + '.tmp', path)


def steps_table(): return load_json(os.path.join(CERT, 'steps.json'))['steps']


# ------------------------------------------------------------------------------------------------ integrity
def integrity(verbose=True):
    import manifest
    bad = manifest.compare(ROOT)
    if verbose:
        for z in bad[:40]: say('  ' + z)
        m = manifest.read(ROOT); say('integrity: %d files, %.1f MB: %s' % (len(m['files']), sum(v['bytes'] for v in m['files'].values()) / 1e6, 'FAILED, %d problem(s)' % len(bad) if bad else 'OK'))
    return not bad


# ------------------------------------------------------------------------------------------------ environment
PROBE = r'''
import json, sys, platform
r = dict(python=platform.python_version(), implementation=platform.python_implementation(), system=platform.system(), machine=platform.machine(), release=platform.release())
try:
    import numpy as np; r['numpy'] = np.__version__
    try: c = np.show_config(mode='dicts')['Build Dependencies']; r['blas'] = '%s %s' % (c['blas'].get('name'), c['blas'].get('version')); r['lapack'] = '%s %s' % (c['lapack'].get('name'), c['lapack'].get('version'))
    except Exception as e: r['blas'] = 'unknown'
    import scipy; r['scipy'] = scipy.__version__
    import flint; r['python-flint'] = flint.__version__; r['flint'] = getattr(flint, '__FLINT_VERSION__', '?')
    import numba, llvmlite; r['numba'] = numba.__version__; r['llvmlite'] = llvmlite.__version__
    import mpmath; r['mpmath'] = mpmath.__version__
except ImportError as e: r['missing'] = str(e)
print(json.dumps(r))
'''


def child_env(work):
    """environment of every step: one thread, fixed hash seed, caches inside the work directory, no user packages, UTF-8"""
    keep = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'TMPDIR', 'LD_LIBRARY_PATH', 'SYSTEMROOT', 'USER', 'LOGNAME')}
    for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'NUMBA_NUM_THREADS', 'BLIS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'): keep[k] = '1'
    keep.update(PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', PYTHONNOUSERSITE='1', PYTHONUTF8='1', LC_ALL='C', NUMBA_CACHE_DIR=os.path.join(work, 'numba'), MPLCONFIGDIR=os.path.join(work, 'mpl'))
    return keep


def probe(python, work):
    r = subprocess.run([python, '-s', '-B', '-c', PROBE], env=child_env(work), capture_output=True, text=True)
    if r.returncode: sys.exit('cannot start %s:\n%s' % (python, r.stderr[-800:]))
    v = json.loads(r.stdout)
    if 'missing' in v: sys.exit('the environment lacks a package (%s); install certificates/requirements.txt, see certificates/PROCEDURE.md' % v['missing'])
    want = dict(l.strip().split('==') for l in open(os.path.join(CERT, 'requirements.in')) if '==' in l)
    v['pinned_versions'] = all(v.get(k) == want[k] for k in ('numpy', 'scipy', 'python-flint', 'numba', 'llvmlite', 'mpmath')); return v


# ------------------------------------------------------------------------------------------------ work directory
def sha(path):
    with open(path, 'rb') as fh: return hashlib.file_digest(fh, 'sha256').hexdigest()


def basis(tree, s):
    """digest of everything a step depends on: arguments, environment, the programs it opens, its inputs"""
    files = sorted(set([s['script']] + s['code'] + s['inputs']) - set(s['outputs'])); at = lambda p: os.path.join(tree, p)
    return hashlib.sha256(json.dumps([s['script'], s['args'], s['env'], [(p, sha(at(p)) if os.path.exists(at(p)) else None) for p in files]]).encode()).hexdigest()


def finished(tree, state, s):
    """the step has been run in this directory with the present programs and inputs, and its outputs are unchanged"""
    d = state['done'].get(s['id']); at = lambda p: os.path.join(tree, p)
    return bool(d) and d['result'] == 'passed' and all(os.path.exists(at(p)) and sha(at(p)) == h for p, h in d['outputs'].items()) and d.get('basis') == basis(tree, s)


def refresh(tree, state):
    """for a run that is resumed: programs and inputs of the work directory are made equal to the distributed ones; a step whose program, arguments or inputs have
    changed counts as not run, and the outputs of the steps that count as not run are replaced by the distributed stored results"""
    want = {p[len('certificates/'):]: z for p, z in load_json(os.path.join(CERT, 'MANIFEST.json'))['files'].items() if p.startswith(('certificates/code/', 'certificates/data/'))}

    def restore(p):
        q = os.path.join(tree, p)
        if p in want and (not os.path.exists(q) or sha(q) != want[p]['sha256']): os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(os.path.join(CERT, p), q)
    for p, z in want.items():
        if z['role'] != 'stored': restore(p)
    for d, _, fs in os.walk(os.path.join(tree, 'code')):
        for f in fs:
            if os.path.relpath(os.path.join(d, f), tree).replace(os.sep, '/') not in want: os.remove(os.path.join(d, f))
    table = steps_table(); known = {s['id'] for s in table}
    for k in [k for k in state['done'] if k not in known]: del state['done'][k]
    broken = {s['chain'] for s in table if 'chain' in s and not finished(tree, state, s)}
    for s in table:                                          # in the order of the dependences
        if s.get('chain') in broken or not finished(tree, state, s):
            state['done'].pop(s['id'], None)
            for p in s['outputs']: restore(p)


def open_work(args, command):
    if args.work:
        work = os.path.realpath(args.work); mark = os.path.join(work, MARK)
        if os.path.commonpath((os.path.realpath(ROOT), work)) in (os.path.realpath(ROOT), work): sys.exit('--work must be outside the package')
        if os.path.exists(work) and os.listdir(work):
            if not os.path.exists(mark): sys.exit('--work %s is not empty and was not made by verify.py' % args.work)
            if not args.resume: sys.exit('choose a new empty --work directory or resume your own previous run with --resume')
        os.makedirs(work, exist_ok=True)
    else: work = tempfile.mkdtemp(prefix='verify170-')
    mark = os.path.join(work, MARK); state = dict(command=command, done={})
    if os.path.exists(mark): state = load_json(mark)
    tree = os.path.join(work, 'tree')
    if not os.path.exists(tree):
        os.makedirs(tree + '.part', exist_ok=True)
        for d in ('code', 'data'): shutil.copytree(os.path.join(CERT, d), os.path.join(tree + '.part', d), dirs_exist_ok=True)
        os.rename(tree + '.part', tree)
    else: refresh(tree, state)
    for d in ('log', 'numba', 'mpl'): os.makedirs(os.path.join(work, d), exist_ok=True)
    if command == 'validate' and getattr(args, 'clean', False):
        os.makedirs(os.path.join(tree, 'cert_details'), exist_ok=False)
    save_json(state, mark); say('work directory: ' + work); return work, state


# ------------------------------------------------------------------------------------------------ running steps
def command_line(python, step): return [python, '-s', '-B', step['script']] + step['args']


class Runner:
    def __init__(self, work, state, python, jobs=1, memory=3000):
        self.work, self.state, self.python, self.jobs, self.memory = work, state, python, max(1, jobs), memory; self.tree = os.path.join(work, 'tree')

    def path(self, p): return os.path.join(self.tree, p)

    def start(self, s):
        for p in s['outputs']: os.makedirs(os.path.dirname(self.path(p)), exist_ok=True)
        for p in s['delete_first']:
            if os.path.exists(self.path(p)): os.remove(self.path(p))
        self.based = getattr(self, 'based', {}); self.based[s['id']] = basis(self.tree, s)
        log = os.path.join(self.work, 'log', s['id']); so = self.path(s['stdout']) if s['stdout'] else log + '.out'
        env = child_env(self.work); env.update(s['env'])
        with open(so, 'wb') as fo, open(log + '.err', 'wb') as fe:
            return subprocess.Popen(command_line(self.python, s), cwd=self.tree, env=env, stdin=subprocess.DEVNULL, stdout=fo, stderr=fe, start_new_session=True), time.time()

    def finish(self, s, t0, status, ru):
        unit = 1024 if platform.system() == 'Linux' else 1; code = os.waitstatus_to_exitcode(status)
        r = dict(id=s['id'], group=s['group'], kind=s['kind'], basis=self.based[s['id']], exit=code, seconds=round(time.time() - t0, 1), cpu_seconds=round(ru.ru_utime + ru.ru_stime, 1), peak_megabytes=round(ru.ru_maxrss * unit / 1e6, 1))
        miss = [p for p in s['outputs'] if not os.path.exists(self.path(p))]
        if code or miss:
            r['result'] = 'failed'; r['missing_outputs'] = miss; tail = b''
            for f in (self.path(s['stdout']) if s['stdout'] else os.path.join(self.work, 'log', s['id'] + '.out'), os.path.join(self.work, 'log', s['id'] + '.err')):
                if os.path.exists(f): tail += open(f, 'rb').read()[-1500:]
            r['tail'] = tail.decode('utf-8', 'replace')
        else: r['result'] = 'passed'; r['outputs'] = {p: sha(self.path(p)) for p in s['outputs']}
        return r

    def run(self, steps):
        """runs the steps (in dependency order, independent ones in parallel); returns the list of records"""
        done = self.state['done']; stale = {s['chain'] for s in steps if 'chain' in s and not finished(self.tree, self.state, s)}; todo, again = [], set()
        for s in steps:                                      # finished steps are not repeated, unless something they use is made again
            if s.get('chain') not in stale and not again & (set(s['inputs']) | set(s.get('after', ()))) and finished(self.tree, self.state, s): continue
            todo.append(s); again |= set(s['outputs']) | {s['id']}
        ids = {s['id'] for s in todo}; prod = {o: s['id'] for s in todo for o in s['outputs']}
        for s in todo:                                       # stored results of the steps to be run are removed first: nothing stale can be read
            done.pop(s['id'], None)
            for p in s['outputs']:
                if os.path.exists(self.path(p)): os.remove(self.path(p))
        need = {s['id']: ({prod[p] for p in s['inputs'] if p in prod} | (set(s.get('after', ())) & ids)) - {s['id']} for s in todo}
        run, failed, n, total = {}, set(), 0, len(todo); wait = list(todo)
        if total: say('running %d step(s), %d job(s)' % (total, self.jobs))
        try:
            while wait or run:
                for s in list(wait):
                    if need[s['id']] & failed:
                        wait.remove(s); failed.add(s['id']); done[s['id']] = dict(id=s['id'], group=s['group'], kind=s['kind'], result='failed', tail='an input could not be produced: ' + ', '.join(sorted(need[s['id']] & failed)), exit=None, seconds=0, cpu_seconds=0, peak_megabytes=0); n += 1
                        say('  [%d/%d] %-22s SKIPPED (an input could not be produced)' % (n, total, s['id'])); continue
                    if len(run) >= self.jobs: break
                    if need[s['id']] & (ids - set(k for k in done)): continue
                    if run and sum(z[0]['megabytes'] for z in run.values()) + s['megabytes'] > self.memory: continue
                    p, t0 = self.start(s); run[p.pid] = (s, p, t0); wait.remove(s)
                for pid in list(run):
                    q, status, ru = os.wait4(pid, os.WNOHANG)
                    if q:
                        s, p, t0 = run.pop(pid); r = self.finish(s, t0, status, ru); p.returncode = r['exit']; done[s['id']] = r; n += 1; save_json(self.state, os.path.join(self.work, MARK))
                        if r['result'] != 'passed': failed.add(s['id'])
                        say('  [%d/%d] %-22s %s  %7.1f s  %6.0f MB' % (n, total, s['id'], 'ok    ' if r['result'] == 'passed' else 'FAILED', r['seconds'], r['peak_megabytes']))
                        if r['result'] != 'passed': say('\n'.join('      | ' + l for l in r.get('tail', '').strip().splitlines()[-6:]))
                if failed and getattr(self, 'fail_fast', False):
                    sys.exit('aborting clean run after failure: ' + ', '.join(sorted(failed)))
                time.sleep(.02 if len(run) < self.jobs and wait else .1)
        finally:
            for s, p, t0 in run.values():
                try: os.killpg(p.pid, signal.SIGTERM)
                except ProcessLookupError: pass
        save_json(self.state, os.path.join(self.work, MARK)); return [done[s['id']] for s in steps]


# ------------------------------------------------------------------------------------------------ validate
def pick(steps, only, ids):
    if only: steps = [s for s in steps if s['group'] in only]
    if ids is not None:
        miss = set(ids) - {s['id'] for s in steps}
        if miss: sys.exit('unknown step(s): ' + ', '.join(sorted(miss)))
        steps = [s for s in steps if s['id'] in ids]
    return steps


def header(command, args, versions):
    return dict(program='verify.py', command=command, date_utc=datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'), jobs=args.jobs, versions=versions,
                environment='one thread per process; PYTHONHASHSEED=0; NUMBA_CACHE_DIR inside the work directory', manifest_sha256=hashlib.sha256(open(os.path.join(CERT, 'MANIFEST.json'), 'rb').read()).hexdigest())


def validate(args):
    import check
    started = datetime.datetime.now(datetime.timezone.utc)
    if args.clean and (not args.full or args.resume or args.only or args.steps):
        sys.exit('--clean requires validate --full without --resume, --only or --steps')
    if args.clean and args.work and os.path.exists(args.work) and os.listdir(args.work):
        sys.exit('--clean requires a new or empty --work directory')
    mode = 'full' if args.full else 'quick'; only = args.only or GROUPS
    if not integrity(): return 1
    work, state = open_work(args, 'validate'); ver = probe(args.python, work); say('versions: ' + ', '.join('%s %s' % kv for kv in ver.items()))
    table = steps_table(); sel = pick([s for s in table if s['kind'] != 'generator' and (mode == 'full' or s['quick'])], only, args.steps)
    runner = Runner(work, state, args.python, args.jobs, args.memory)
    runner.fail_fast = args.clean
    if args.clean:
        outputs = [p for s in sel for p in s['outputs']]
        if state['done'] or not ver['pinned_versions']: sys.exit('expected empty state and pinned package versions')
        if len(set(s['id'] for s in sel)) != len(sel) or len(set(outputs)) != len(outputs):
            sys.exit('duplicate ID or output in steps.json')
        if set(s['group'] for s in sel) != set(GROUPS): sys.exit('incorrect coverage of groups')
    rec = runner.run(sel)
    fresh = {k for k, r in state['done'].items() if r['result'] == 'passed'}
    rep = header('validate', args, ver); rep.update(mode=mode, clean=args.clean, resume=args.resume, restricted=bool(args.only or args.steps), started_utc=started.isoformat(), groups={}, steps=rec, checks=[]); okall = True; say('')
    for g in [g for g in GROUPS if g in only]:
        ran = [r for r in rec if r['group'] == g]; bad = [r['id'] for r in ran if r['result'] != 'passed']
        stored = [s['id'] for s in table if s['group'] == g and s['kind'] != 'generator' and s['id'] not in fresh]; res = []
        used = []
        if not bad: res, used = check.run(g, os.path.join(work, 'tree'), CERT, fresh)
        fails = [c for c in res if not c['ok']]; ok = not bad and not fails and bool(res); okall &= ok
        need = set(used) | {p for z in table if z['group'] == g and z['id'] in fresh for p in z['inputs']}
        up = sorted({s['id'] for s in table for p in s['outputs'] if s['id'] not in fresh and s['group'] != g and s['kind'] != 'generator' and p in need})
        rep['groups'][g] = dict(result='passed' if ok else 'failed', steps_run=len(ran), steps_failed=bad, checks=len(res), checks_failed=[c['id'] for c in fails], seconds=round(sum(r['seconds'] for r in ran), 1),
                                peak_megabytes=max([r['peak_megabytes'] for r in ran], default=0), not_recomputed=stored, stored_results_of_other_groups=up); rep['checks'] += res
        say('%-17s %s  steps %3d  checks %3d  %7.1f s  peak %5.0f MB' % (g, 'PASSED' if ok else 'FAILED', len(ran), len(res), rep['groups'][g]['seconds'], rep['groups'][g]['peak_megabytes']))
        for c in fails: say('    FAILED %s: %s | found %s | claimed %s %s' % (c['id'], c['text'], c['found'], c['relation'], c['claimed']))
        if stored: say('    not recomputed in this run (stored result checked instead): ' + ', '.join(shorten(stored)))
        if up: say('    uses stored results of steps of other groups: ' + ', '.join(shorten(up)))
        if args.verbose:
            for c in res: say('    %s %-34s %s %s %s' % ('ok  ' if c['ok'] else 'FAIL', c['id'], c['found'], c['relation'], c['claimed']))
    if args.clean:
        complete = (len(rec) == len(sel) == len(fresh)
                    and all(not row['not_recomputed'] and not row['stored_results_of_other_groups']
                            for row in rep['groups'].values())
                    and all(finished(runner.tree, state, s) for s in sel))
        rep['complete'] = complete
        if not complete: say('a step is missing, stale or based on stored results'); okall = False
    if not integrity(verbose=False): say('the package changed during the run'); okall = False
    rep['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    rep['result'] = 'passed' if okall else 'failed'; f = os.path.join(work, 'report-validate-%s.json' % mode); save_json(rep, f)
    say('\nvalidate --%s: %s   (report: %s)' % (mode, 'ALL REQUESTED GROUPS PASSED' if okall else 'FAILED', f)); return 0 if okall else 1


def shorten(ids):
    """L1.arb.a0_0, L1.arb.a0_1, ... -> L1.arb.* (n)"""
    out, cnt = [], {}
    for i in ids:
        k = '.'.join(i.split('.')[:2]) + '.*' if i.count('.') >= 2 else i; cnt[k] = cnt.get(k, 0) + 1
    return [k if n == 1 and not k.endswith('*') else '%s (%d)' % (k, n) for k, n in cnt.items()]


# ------------------------------------------------------------------------------------------------ regenerate
def regenerate(args):
    import compare
    only = args.only or GROUPS
    if not integrity(): return 1
    work, state = open_work(args, 'regenerate'); ver = probe(args.python, work); table = steps_table(); sel = pick(table, only, args.steps)
    gen = [s for s in sel if s['kind'] == 'generator']; rest = [s for s in sel if s['kind'] != 'generator']; rep = header('regenerate', args, ver); rep.update(groups={}, outputs=[]); okall = True
    R = Runner(work, state, args.python, args.jobs, args.memory); rec = R.run(rest)          # first the steps that start from the distributed inputs
    kept = {}
    for s in gen:                                                                            # then the generators, whose outputs replace distributed inputs of the tree
        for p in s['outputs']: kept[p] = open(os.path.join(CERT, p), 'rb').read()
    rec += R.run(gen); byid = {r['id']: r for r in rec}; say('')
    for g in [g for g in GROUPS if g in only]:
        cnt = {}; bad = [s['id'] for s in sel if s['group'] == g and byid[s['id']]['result'] != 'passed']
        for s in [s for s in sel if s['group'] == g and s['id'] not in bad]:
            for p in s['outputs']:
                v, why = compare.files(os.path.join(CERT, p), os.path.join(work, 'tree', p), p); cnt[v] = cnt.get(v, 0) + 1; rep['outputs'].append(dict(group=g, step=s['id'], file=p, verdict=v, detail=why))
                if v == 'different': say('    DIFFERENT %s: %s' % (p, why))
        ok = not bad and not cnt.get('different'); okall &= ok; rep['groups'][g] = dict(result='passed' if ok else 'failed', steps_failed=bad, verdicts=cnt); say('%-17s %s  %s' % (g, 'PASSED' if ok else 'FAILED', ', '.join('%s: %d' % kv for kv in sorted(cnt.items()))))
    for p, raw in kept.items():
        with open(os.path.join(work, 'tree', p), 'wb') as fh: fh.write(raw)                   # the tree keeps the distributed candidates
    rep['steps'] = rec; rep['result'] = 'passed' if okall else 'failed'; f = os.path.join(work, 'report-regenerate.json'); save_json(rep, f)
    say('\nregenerate: %s   (report: %s)' % ('ALL REQUESTED OUTPUTS REPRODUCED' if okall else 'FAILED', f)); return 0 if okall else 1


def list_groups(args):
    T = steps_table(); say('%-17s %5s %9s %11s %11s %9s' % ('group', 'steps', 'quick', 'quick time', 'full time', 'peak MB'))
    for g in GROUPS:
        S = [s for s in T if s['group'] == g and s['kind'] != 'generator']; q = [s for s in S if s['quick']]
        say('%-17s %5d %9d %9.0f s %9.0f s %9d' % (g, len(S), len(q), sum(s['seconds'] for s in q), sum(s['seconds'] for s in S), max(s['megabytes'] for s in S)))
    if args.verbose:
        for s in T: say('  %-22s %-17s %-11s %7.1f s %5d MB %s  %s' % (s['id'], s['group'], s['kind'], s['seconds'], s['megabytes'], 'quick' if s['quick'] else '     ', ' '.join([s['script']] + s['args'])))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); sub = ap.add_subparsers(dest='command', required=True)
    for c in ('list', 'integrity', 'validate', 'regenerate', 'controls'):
        p = sub.add_parser(c)
        if c in ('list', 'validate'): p.add_argument('-v', '--verbose', action='store_true')
        if c in ('validate', 'regenerate', 'controls'):
            p.add_argument('--only', nargs='+', choices=GROUPS, metavar='GROUP'); p.add_argument('--jobs', type=int, default=1); p.add_argument('--work'); p.add_argument('--resume', action='store_true')
            p.add_argument('--python', default=sys.executable, help='interpreter for the steps'); p.add_argument('--memory', type=int, default=3000, help='bound in MB for the sum of the expected peaks of parallel steps')
            p.add_argument('--steps', nargs='+', help=argparse.SUPPRESS)
        if c == 'validate':
            p.add_argument('--clean', action='store_true', help='require all groups, empty work, pinned packages, no resumption and unchanged outputs')
            m = p.add_mutually_exclusive_group(); m.add_argument('--quick', action='store_true'); m.add_argument('--full', action='store_true')
    a = ap.parse_args(argv)
    if getattr(a, 'jobs', 1) < 1: sys.exit('--jobs must be positive')
    signal.signal(signal.SIGTERM, lambda *z: sys.exit(143))        # a terminated run stops its steps too (see the end of Runner.run)
    if a.command == 'integrity': return 0 if integrity() else 1
    if a.command == 'controls': import controls; return controls.main(a, sys.modules[__name__])
    return dict(list=list_groups, validate=validate, regenerate=regenerate)[a.command](a)


if __name__ == '__main__': sys.exit(main())
