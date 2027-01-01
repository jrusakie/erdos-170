"""controls.py -- negative controls (standard library only).

For every group a copy of the package is made in which ONE input is altered so that the mathematical statement is no longer certified; the SHA-256 of the altered
file is updated in the MANIFEST.json of the copy, so the integrity test accepts the copy.  `verify.py validate` is then run in the copy and must fail, and it must
fail at the expected place: either one of the named claims is reported as violated, or the named step stops with the named message.  Before that, the same steps are
run on the unaltered package and must pass.  Three further controls concern the integrity test: a changed, a missing and an additional file."""
import concurrent.futures, decimal, hashlib, io, json, os, re, shutil, struct, subprocess, sys, tempfile, time, zipfile
import compare

decimal.DefaultContext.prec = 120
decimal.getcontext().prec = 120


# ------------------------------------------------------------------------------------------------ alterations: old bytes -> new bytes
def js(f):
    def g(raw):
        d = json.loads(raw); d = f(d) or d; return json.dumps(d).encode()
    return g


def sub(old, new, count=1):
    def g(raw):
        s = raw.decode('utf-8'); assert s.count(old) == count, 'the text to be altered occurs %d times' % s.count(old); return s.replace(old, new).encode('utf-8')
    return g


def tree(f):
    """alters the JSON tree of a container of code/lib/dataio.py"""
    def g(raw):
        with zipfile.ZipFile(io.BytesIO(raw)) as z: m = {n: z.read(n) for n in z.namelist()}
        t = json.loads(compare.npy(m['tree.npy'])[3]); f(t); b = json.dumps(t, separators=(',', ':')).encode('utf-8')
        h = "{'descr': '|u1', 'fortran_order': False, 'shape': (%d,), }" % len(b); h += ' ' * (-(10 + len(h) + 1) % 64) + '\n'; m['tree.npy'] = b'\x93NUMPY\x01\x00' + struct.pack('<H', len(h)) + h.encode() + b
        out = io.BytesIO()
        with zipfile.ZipFile(out, 'w', zipfile.ZIP_DEFLATED) as z:
            for n in m: z.writestr(n, m[n])
        return out.getvalue()
    return g


def vector(f):
    """alters the list of numbers of a one-dimensional float64 .npy file"""
    def g(raw):
        d, shape, c, body = compare.npy(raw); v = list(struct.unpack('<%dd' % shape[0], body)); f(v); return raw[:len(raw) - len(body)] + struct.pack('<%dd' % len(v), *v)
    return g


def _approx(d): d['h'][3][0] = str(decimal.Decimal(d['h'][3][0]) + decimal.Decimal('1e-20'))
def _Y(d): p, q = map(int, d['coef'][3][0].split('/')); d['coef'][3][0] = '%d/%d' % (p * 10 ** 20 + q, q * 10 ** 20)


def _mass(t):
    n = 0
    for z in t['claims'][1:]:
        if z[1] == ['T', 'mu', 0, 0.0025, 1.0]: z[2] += 0.01; n += 1
    assert n == 1


def _second_moment(t):
    n = 0; D = t['claims'][1:]
    for k, v in zip(D[::2], D[1::2]):
        if k[1] == 'p2' and k[3] >= 0.05 and k[6] == -1.0:
            for b in v:
                if 'b1_0_0' in b: v[b][1] *= 1.02; n += 1
    assert n


def _leak(d):
    z = [x for x in d['shapes'] if x['c'] == 358]; assert len(z) == 1; z[0]['leak'] *= 1.5


def _n0(d):
    i = d['XC'].index('1/50'); d['n0lo'][i] = [re.sub(r'\[(-?[\d.]+(?:e[-+]?\d+)?)', lambda m: '[' + repr(float(m.group(1)) - 5e-4), z, count=1) for z in d['n0lo'][i]]


def _coup(raw):
    L = raw.decode().splitlines(); n = 0
    for i, l in enumerate(L):
        d = json.loads(l); p, q = map(int, d['x'].split('/'))
        if 0.02 <= p / q <= 0.021:
            for k in ('AA', 'AB', 'BB'): d[k][1] = str(int(d[k][1]) + 4); d[k][3] = str(int(d[k][3]) + 4)
            L[i] = json.dumps(d); n += 1
    assert n; return ('\n'.join(L) + '\n').encode()


# group, file, what is altered, alteration, steps to run, expected violated claims (one of them is enough), expected message of a stopped step
CONTROLS = [
 ('reference', 'data/refaudit/approx.json', 'one coefficient of the approximant of h_* changed by 1e-20', js(_approx), ['ref.resid', 'ref.certify'], ['reference.digits', 'reference.a-error', 'reference.b-error'], None),
 ('auxiliary', 'data/ref2/Ytilde.json', 'one coefficient of the approximant of Y changed by 1e-20', js(_Y), ['ref2.ycert'], ['auxiliary.Y-error'], None),
 ('localization', 'data/l1fin/deep80/fin/b1_0_0.npz', 'box b1_0_0: the claimed lower bound of mu([0, 0.0025]) raised by 0.01', tree(_mass), ['L1.verify3'], [], r"L1\.verify3: .*AssertionError.*'mu', 0, 0\.0025"),
 ('data', 'data/l1fin/table_K80.npz', 'box b1_0_0: the bounds of the second moment raised by 2 per cent', tree(_second_moment), ['e2run.data'], ['data.variance'], None),
 ('identity', 'code/ident/disc.py', 'group KK: coefficient -1/2 replaced by -1/3', sub("T['KK'] = -HALF * a1 ** 2", "T['KK'] = -HALF * 2 / 3 * a1 ** 2"), ['ident.exact25'], ['identity.exact-25'], None),
 ('coercivity', 'code/matB/assemble.py', 'weight 0.041 replaced by 0.051', sub('R1 = fmpq(41, 1000)', 'R1 = fmpq(51, 1000)'), ['matB.assemble600'], ['coercivity.first-certificate'], None),
 ('kernels-legendre', 'data/main/f9_t0.95_c13.27_e0.0024.npy', 'kernel A: last coefficient increased by 0.01', vector(lambda v: v.__setitem__(-1, v[-1] + .01)), ['filtA.A'], ['kernels-legendre.A-K1'], None),
 ('kernels-mixture', 'code/filtB/run_cert.py', 'weight of the second component divided by 1000', sub("i, 5 * cert.rb.nearest('eta', c))", "i, 0.005 * cert.rb.nearest('eta', c))"), ['filtB.sample'], ['kernels-mixture.sample-K1'], None),
 ('kernels-uniform', 'data/asym/consts.json', 'lower constant of the autocorrelation of the first component divided by 100', js(lambda d: d.__setitem__('Alow', d['Alow'] / 100)), ['asym.regionB'], ['kernels-uniform.regions'], None),
 ('cluster', 'data/filtB/leak_budget.json', 'leakage of the kernel with parameter 358 multiplied by 1.5', js(_leak), ['core.filters', 'core.assemble'], ['cluster.beta-small'], None),
 ('gap-excess-large', 'data/fix3g/pd_A_54968.json', 'kernel A: lower bounds of the linear gap coefficient on the cell at 0.02 lowered by 5e-4', js(_n0), ['e2run.asm.A'], ['gap-excess-large.gap-ratio', 'gap-excess-large.gap-coefficient'], None),
 ('gap-excess-small', 'data/fix3s/coup_gap.jsonl', 'quadratic form of the couplings at gap position 0.02 multiplied by 16', _coup, ['e2run.final'], ['gap-excess-small.gap-ratio'], None),
 ('assembly', 'data/e2run/assembly_A.json', 'constant C_0 of kernel A replaced by 0.0006', js(lambda d: d['total'].__setitem__('C0', 0.0006)), ['referee2.book'], ['assembly.large'], None),
 ('transfer', 'data/refaudit/table.json', "bound of |W'' - approximant| multiplied by 10^14", js(lambda d: d['transfer'].__setitem__('EW2', '2.2e-11')), ['coreT4.items'], ['transfer.site-margin'], None),
]


def clone(root, dst):
    """copy of the package with hard links (plain copies when the file system refuses)"""
    def put(a, b):
        try: os.link(a, b)
        except OSError: shutil.copy2(a, b)
    shutil.copytree(root, dst, copy_function=lambda a, b: put(a, b), ignore=lambda d, n: [z for z in n if z not in ('verify.py', 'certificates')] if d == root else [z for z in n if z == '__pycache__'])


def alter(pkg, rel, f):
    p = os.path.join(pkg, 'certificates', rel); raw = open(p, 'rb').read(); new = f(raw); assert new != raw; os.unlink(p)
    with open(p, 'wb') as fh: fh.write(new)
    q = os.path.join(pkg, 'certificates', 'MANIFEST.json'); m = json.load(open(q)); z = m['files']['certificates/' + rel]; z['sha256'] = hashlib.sha256(new).hexdigest(); z['bytes'] = len(new); os.unlink(q)
    with open(q, 'w') as fh: json.dump(m, fh, indent=1)


def run(cmd, env):
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env); return r.returncode, r.stdout.decode('utf-8', 'replace')


def one(z, VF, args, work, env):
    g, rel, what, f, steps, claims, msg = z; d = os.path.join(work, g); shutil.rmtree(d, ignore_errors=True); pkg = os.path.join(d, 'package'); os.makedirs(d); clone(VF.ROOT, pkg); alter(pkg, rel, f); t0 = time.time(); w = os.path.join(d, 'work')
    code, out = run([sys.executable, '-B', os.path.join(pkg, 'verify.py'), 'validate', '--quick', '--only', g, '--steps', *steps, '--work', w, '--python', args.python], env)
    r = dict(group=g, file=rel, altered=what, steps=steps, exit=code, seconds=round(time.time() - t0, 1), expected=claims or msg); rep = os.path.join(w, 'report-validate-quick.json')
    r['integrity_accepts_the_copy'] = 'integrity:' in out and ': OK' in out.split('integrity:')[1].splitlines()[0]
    if not os.path.exists(rep): r.update(violated=[], reason='the validation did not start: ' + out[-300:]); hit = False
    else:
        R = json.load(open(rep)); bad = [c for c in R['checks'] if not c['ok']]; stop = ['%s: %s' % (s['id'], ' '.join(s.get('tail', '').split())) for s in R['steps'] if s['result'] != 'passed']
        r['violated'] = ['%s: found %s, claimed %s %s' % (c['id'], c['found'], c['relation'], c['claimed']) for c in bad]; r['stopped'] = [s.replace(w, '@CONTROL')[-600:] for s in stop]
        hit = any(c['id'] in claims for c in bad) or (msg is not None and any(re.search(msg, s) for s in stop)); r['reason'] = next(('%s: found %s, claimed %s %s' % (c['id'], c['found'], c['relation'], c['claimed']) for c in bad if c['id'] in claims), next((m.group(1)[:170] for m in (re.search(r'(AssertionError.*)', s) for s in stop) if m), ''))
    r['ok'] = code != 0 and hit and r['integrity_accepts_the_copy']; shutil.rmtree(d, ignore_errors=True); return r


def integrity_controls(VF, work, env):
    out = []
    for name, f in (('changed file', lambda p: _rewrite(p + '/certificates/data/refaudit/approx.json', lambda b: b.replace(b'1', b'2', 1))), ('missing file', lambda p: os.unlink(p + '/certificates/steps.json')), ('additional file', lambda p: _rewrite(p + '/certificates/data/extra.json', lambda b: b'{}'))):
        d = os.path.join(work, 'integrity'); shutil.rmtree(d, ignore_errors=True); clone(VF.ROOT, d); f(d); code, txt = run([sys.executable, '-B', d + '/verify.py', 'integrity'], env); out.append(dict(group='integrity', altered=name, exit=code, ok=code != 0 and 'FAILED, 1 problem(s)' in txt, reason=txt.strip().splitlines()[0].strip())); shutil.rmtree(d, ignore_errors=True)
    return out


def _rewrite(p, f):
    b = open(p, 'rb').read() if os.path.exists(p) else b''
    if b: os.unlink(p)
    with open(p, 'wb') as fh: fh.write(f(b))


def main(args, VF):
    if not VF.integrity(): return 1
    if args.resume or args.steps:
        sys.exit('controls does not resume saved state or accept a list of steps')
    if not __debug__:
        sys.exit('controls requires Python assertions')
    only = args.only or VF.GROUPS
    L = [z for z in CONTROLS if z[0] in only]
    work = os.path.realpath(args.work) if args.work else tempfile.mkdtemp(prefix='verify170-controls-')
    root = os.path.realpath(VF.ROOT)
    if os.path.commonpath((root, work)) in (root, work):
        sys.exit('--work must be outside the package')
    if os.path.exists(work) and (not os.path.isdir(work) or os.listdir(work)):
        sys.exit('controls requires a new or empty --work directory')
    os.makedirs(work, exist_ok=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    VF.say('work directory: ' + work); ver = VF.probe(args.python, work); base = os.path.join(work, 'unaltered'); shutil.rmtree(base, ignore_errors=True)
    t0 = time.time(); code, out = run([sys.executable, '-B', os.path.join(VF.ROOT, 'verify.py'), 'validate', '--quick', '--only', *[z[0] for z in L], '--steps', *[s for z in L for s in z[4]], '--jobs', str(args.jobs), '--work', base, '--python', args.python], env)
    VF.say('unaltered package, same steps: %s  (%.0f s)' % ('PASSED' if code == 0 else 'FAILED', time.time() - t0)); shutil.rmtree(base, ignore_errors=True)
    if code: VF.say(out[-3000:])
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        res = []
        for r in ex.map(lambda z: one(z, VF, args, work, env), L):
            res.append(r); VF.say('%-17s %s  %5.0f s  %s\n%19s-> %s' % (r['group'], 'rejected as expected' if r['ok'] else 'NOT REJECTED AS EXPECTED', r['seconds'], r['altered'], '', r['reason']))
    for r in integrity_controls(VF, work, env): res.append(r); VF.say('%-17s %s           %s\n%19s-> %s' % (r['group'], 'rejected as expected' if r['ok'] else 'NOT REJECTED AS EXPECTED', r['altered'], '', r['reason']))
    ok = code == 0 and all(r['ok'] for r in res); rep = VF.header('controls', args, ver); rep.update(unaltered_passes=code == 0, controls=res, result='passed' if ok else 'failed'); f = os.path.join(work, 'report-controls.json'); VF.save_json(rep, f)
    VF.say('\ncontrols: %s   (report: %s)' % ('ALL ALTERED COPIES REJECTED' if ok else 'FAILED', f)); return 0 if ok else 1
