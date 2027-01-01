#!/usr/bin/env python3
"""Check the results of the article that are stated without external hypotheses.

Article.lean is compiled against the verified project. The axioms of its
theorems are compared with the three permitted ones, and leanchecker replays
the compiled module. One statement is then altered at a time. Lean must reject
each altered copy inside that theorem and accept the others.

The last part exports the theorems with all their dependencies and gives the
stream to Nanoda. Three readings of a short prefix test the reader first.
"""
from collections import Counter
from pathlib import Path
import argparse, concurrent.futures, contextlib, hashlib, io, json, os, re, subprocess, sys, time

HERE = Path(__file__).resolve().parent
SOURCE = HERE/'Article.lean'
SPACE = 'Erdos170.Article.'
NAMES = ('candidate', 'system', 'main', 'reference', 'branch', 'feasible', 'minimum', 'evaluation',
         'equation_series', 'regroup', 'spacing', 'calculate', 'readings', 'decimals', 'quintic',
         'finite_rulers')
ROOTS = [SPACE+name for name in NAMES]
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
# The longest single proof in the library. It is supplied early to balance the workers.
LONGEST = 'Ruler170.Focus.Lite.Path.Section13.paidS13'
# One change in the statement of each theorem. Apart from the first two, which
# test the printed equations, the altered statements are false.
ALTERED = {
    'candidate': ('b ≤ 0.160297 ∧', 'b ≤ 0.160298 ∧'),
    'system': ('w t * (h (x-t) + h (x+t))', 'w t * (h (x-t) - h (x+t))'),
    'main': ('(𝓝 (a + ∫ t in Icc b 1, h t))', '(𝓝 (∫ t in Icc b 1, h t))'),
    'reference': ('(∀ t ∈ Ioc b 1, 0 < h t)', '(∀ t ∈ Icc b 1, 0 < h t)'),
    'branch': ('StrictAntiOn A', 'StrictMonoOn A'),
    'feasible': ('(∀ t, |t| < b → 1 < phi h t)', '(∀ t, |t| ≤ b → 1 < phi h t)'),
    'minimum': ('{Profile.measure a h, reflect (Profile.measure a h)} ∧', '{Profile.measure a h} ∧'),
    'evaluation': ('- c| < (1/2:ℝ)^n', '- c| < (0:ℝ)^n'),
    'equation_series': ('(1/2+1/2^32)/2^n', '(1/4)/2^n'),
    'regroup': ('(5/8:ℝ)/2^i', '(3/8:ℝ)/2^i'),
    'spacing': ('= none).card ≤ 1)', '= none).card ≤ 0)'),
    'calculate': ('- c| < (1/2:ℝ)^k', '- c| < (0:ℝ)^k'),
    'readings': ('= 67991915388261982330580679735393136622117', '= 67991915388261982330580679735393136622118'),
    'decimals': ('2847767704 < c ∧', '2847767705 < c ∧'),
    'quintic': ('c^2 < 2.4373', 'c^2 < 2.4367'),
    'finite_rulers': ('c * √((N:ℝ)+1) - 2/π < F N', 'c * √((N:ℝ)+1) < F N'),
}
# The stream depends only on the verified project, Article.lean and the release exporter.
EXPORT = dict(sha256='d77db894171658558ddf91c50357993c5f5eda99ae0eafb8dab4df73b619485f',
              bytes=1377597565, declarations=115343)
KERNEL = dict(use_stdin=True, stack_size_bytes=536870912, permitted_axioms=AXIOMS,
              unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
              print_success_message=True)
STYLE = dict(all=False, explicit=False, universes=False, notation=True, proofs=False, indent=2,
             width=110, declar_sep='\n\n')


def need(cond, label):
    if not cond:
        raise ValueError(label)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def encode(record):
    return json.dumps(record, ensure_ascii=True, sort_keys=True, allow_nan=False)+'\n'

def span(text, name):
    """Character range of a declaration. Blank lines separate the declarations."""
    marks = [m.start() for m in re.finditer(rf'^theorem {name}\b', text, re.M)]
    need(len(marks) == 1, 'unique declaration '+name)
    return marks[0], text.index('\n\n', marks[0])

def alter(text, name):
    a, b = span(text, name)
    old, new = ALTERED[name]
    need(text.count(old, a, b) == 1 and old != new, 'unique alteration '+name)
    return text[:a]+text[a:b].replace(old, new)+text[b:]

def axioms(failed=None):
    """Expected output of the final commands of Article.lean."""
    lines = []
    for name in NAMES:
        extra = 'sorryAx, ' if name == failed else ''
        lines.append(f"'{SPACE}{name}' depends on axioms: [propext, {extra}Classical.choice, Quot.sound]\n")
    return ''.join(lines)

def rejection(text, name, output):
    """Every diagnostic lies in the altered declaration. All other theorems are unaffected."""
    a, b = span(text, name)
    first, last = text.count('\n', 0, a)+1, text.count('\n', 0, b)+1
    found = re.findall(r'^Article\.lean:(\d+):\d+: (\w+): ', output, re.M)
    need(found and all(kind == 'error' and first <= int(row) <= last for row, kind in found),
         'position of the rejection '+name)
    need(output.endswith(axioms(name)) and output.count('depends on axioms') == len(NAMES),
         'extent of the rejection '+name)

def check(raw, nanoda=None):
    record = json.loads(raw)
    need(encode(record) == raw and set(record) == {'source', 'compiled', 'replay', 'altered', 'export', 'kernel'},
         'article record')
    text = SOURCE.read_text('utf-8')
    need(record['source'] == digest(text.encode()), 'article source')
    need(re.findall(r'^#print axioms (\S+)$', text, re.M) == ROOTS and set(ALTERED) == set(NAMES), 'article theorems')
    need(record['compiled'] == axioms() and record['replay'] == 'replaying Article\n', 'compilation, axioms or replay')
    need(list(record['altered']) == sorted(NAMES), 'altered statements')
    for name, seen in record['altered'].items():
        copy = alter(text, name)
        need(set(seen) == {'source', 'output'} and seen['source'] == digest(copy.encode()), 'altered source '+name)
        rejection(copy, name, seen['output'])
    need(record['export'] == EXPORT, 'exported stream')
    k = record['kernel']
    need(set(k) == {'binary', 'prefix', 'readings', 'full', 'statements'}, 'kernel record')
    need(re.fullmatch('[0-9a-f]{64}', k['binary']) and nanoda in (None, k['binary']), 'kernel identity')
    need(type(k['prefix']) is int and 0 < k['prefix'] < EXPORT['declarations'], 'prefix')
    need(k['readings'] == dict(intact=f"Checked {k['prefix']} declarations with no errors\n",
                               type='rejected', value='rejected'), 'readings of the prefix')
    need(k['full'] == f"Checked {EXPORT['declarations']} declarations with no errors\n", 'reading of the export')
    statements(k['statements'])
    return record

def statements(printed):
    """The second kernel prints the types of the theorems that it accepted."""
    need(re.findall(r'^theorem ([^\s{]+?)(?:\.\{[^}]*\})? ', printed, re.M) == ROOTS, 'printed theorems')
    need(sorted(re.findall(r'^axiom ([^\s{]+?)(?:\.\{[^}]*\})? ', printed, re.M)) == AXIOMS, 'printed axioms')

def scan(stream):
    """Read the export once. Find the first theorem of the article and an earlier closed theorem."""
    h, names, kinds, seen = hashlib.sha256(), [''], Counter(), []
    offset = total = 0
    earlier = probe = None
    with stream.open('rb') as f:
        first = f.readline()
        meta = json.loads(first)['meta']
        need(meta['format']['version'] == '3.1.0' and
             meta['lean']['githash'] == '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9', 'exporter')
        h.update(first)
        offset = len(first)
        for line in f:
            h.update(line)
            here, offset = offset, offset+len(line)
            if line.startswith(b'{"in":'):
                r = json.loads(line)
                w = r.get('str') or r['num']
                part = w['str'] if 'str' in w else str(w['i'])
                need(r['in'] == len(names), 'order of the names')
                names.append((names[w['pre']]+'.' if w['pre'] else '')+part)
                continue
            if b'"ie":' in line or line.startswith(b'{"il":'):
                continue
            ((kind, v),) = json.loads(line).items()
            if kind == 'inductive':
                total += sum(len(v[role]) for role in ('types', 'ctors', 'recs'))
                continue
            total += 1
            kinds[kind] += 1
            name = names[v['name']]
            need(kind != 'axiom' or name in AXIOMS, 'axiom in the export')
            if kind == 'thm':
                if name in ROOTS:
                    seen.append(name)
                    if probe is None:
                        need(name == ROOTS[0] and earlier is not None, 'start of the export')
                        probe = dict(offset=here, count=total, type=earlier['type'], value=earlier['value'])
                elif not v['levelParams'] and probe is None:
                    earlier = v
    need(sorted(seen) == sorted(ROOTS) and kinds['axiom'] == len(AXIOMS), 'theorems in the export')
    return dict(sha256=h.hexdigest(), bytes=offset, declarations=total), probe

def prefix(stream, probe, out, field):
    """Stop after the first theorem of the article, optionally with another type or proof."""
    with stream.open('rb') as f, out.open('xb') as g:
        left = probe['offset']
        while left:
            part = f.read(min(left, 1 << 20))
            need(part, 'short stream')
            g.write(part)
            left -= len(part)
        line = f.readline()
        if field != 'intact':
            r = json.loads(line)
            need(r['thm'][field] != probe[field], 'ineffective change')
            r['thm'][field] = probe[field]
            line = (json.dumps(r, ensure_ascii=False, separators=(',', ':'))+'\n').encode()
        g.write(line)

def kernel(r, binary, stream, probe, workers):
    """Feed the prefix, its two altered forms and the complete export to the separate kernel."""
    from execute import write_json
    readings = {}
    identity = sha(binary)
    for mode in ('intact', 'type', 'value', 'full'):
        config = r.work/(mode+'.config.json')
        source = stream
        options = dict(KERNEL, num_threads=1, print_axioms=False)
        if mode == 'full':
            (r.work/'types.txt').touch(exist_ok=False)
            options.update(num_threads=workers, print_axioms=True, pp_declars=ROOTS, pp_to_stdout=False,
                           pp_output_path='types.txt', pp_options=STYLE)
        else:
            source = r.work/('prefix-'+mode+'.ndjson')
            prefix(stream, probe, source, mode)
        write_json(config, options)
        wait()
        with source.open('rb') as feed:
            out, err = r.run('nanoda-'+mode, [binary, config.name], feed=feed,
                             code=101 if mode in ('type', 'value') else 0)
        said, complaint = out.read_text('utf-8'), err.read_text('utf-8')
        if mode in ('type', 'value'):
            need('assertion failed: self.def_eq(u, v)' in complaint and 'no errors' not in said, 'reason of the rejection')
            readings[mode] = 'rejected'
        else:
            need(not complaint, 'unexpected diagnostics of the separate kernel')
            readings[mode] = said
    need(sha(binary) == identity, 'changed checker')
    full = readings.pop('full')
    return dict(binary=identity, prefix=probe['count'], readings=readings, full=full,
                statements=(r.work/'types.txt').read_text('utf-8'))

def wait(limit=1800):
    """The process monitor starts a command only at normal memory pressure."""
    from execute import pressure
    end = time.monotonic()+limit
    while pressure() != 1:
        need(time.monotonic() < end, 'memory pressure')
        time.sleep(5)

def formal(tool, paths, search, w):
    """Compile, read the axioms, replay the module and reject the altered statements."""
    env = dict(HOME=str(w), TMPDIR=str(w), PATH=f'{tool}/bin:/usr/bin:/bin:/usr/sbin:/sbin', LANG='en_US.UTF-8',
               LEAN_SYSROOT=str(tool), LEAN_PATH=os.pathsep.join(map(str, paths)),
               LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
    def run(folder, *args, code=0, **more):
        result = subprocess.run(list(map(str, args)), env={**env, **more}, cwd=folder, capture_output=True, timeout=1800)
        need(result.returncode == code and not result.stderr,
             ('exit status', Path(args[0]).name, result.returncode, result.stdout[:800], result.stderr[:800]))
        return result.stdout.decode('utf-8')
    lean = [tool/'bin/lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
    text = SOURCE.read_text('utf-8')
    (w/'module'/SOURCE.name).write_text(text, 'utf-8')
    compiled = run(w/'module', *lean, '-o', 'Article.olean', SOURCE.name)
    need(compiled == axioms(), 'axioms of the article')
    replay = run(w/'module', tool/'bin/leanchecker', '-v', 'Article', LEAN_PATH=search)
    def reject(name):
        folder = w/('altered-'+name)
        folder.mkdir()
        copy = alter(text, name)
        (folder/SOURCE.name).write_text(copy, 'utf-8')
        output = run(folder, *lean, SOURCE.name, code=1)
        (folder/'output.txt').write_text(output, 'utf-8')
        rejection(copy, name, output)
        return dict(source=digest(copy.encode()), output=output)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        altered = dict(zip(sorted(NAMES), pool.map(reject, sorted(NAMES)), strict=True))
    return dict(source=digest(text.encode()), compiled=compiled, replay=replay, altered=altered)

def separate(tool, project, vendor, search, w, nanoda, jobs):
    """Export the theorems with their dependencies and read the stream with the separate kernel."""
    from execute import Runner
    w.mkdir()
    with contextlib.redirect_stdout(io.StringIO()):
        r = Runner(project, vendor, tool, w, limit_mib=14336)
        r.env['LEAN_PATH'] = search
        wait()
        stream, err = r.run('export', [tool/'bin/leanexport', 'Article', '--', ROOTS[0], LONGEST, *ROOTS[1:]])
        need(not err.stat().st_size, 'unexpected export diagnostics')
        export, probe = scan(stream)
        seen = kernel(r, nanoda, stream, probe, jobs)
        need(export['sha256'] == r.records['export']['stdout_sha256'] == sha(stream), 'changed export')
    return dict(export=export, kernel=seen)

def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('toolchain', 'project', 'vendor', 'work', 'nanoda'):
        parser.add_argument('--'+name, type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument('--jobs', type=int, default=os.cpu_count() or 1)
    spec = parser.parse_args()
    sys.path.insert(0, str(HERE/'supplement'))
    tool, w = spec.toolchain, spec.work
    w.mkdir(exist_ok=False, parents=True)
    (w/'module').mkdir()
    paths = [spec.project/'.lake/build/lib/lean', tool/'lib/lean', spec.vendor]
    need(1 <= spec.jobs <= 256 and all(p.is_dir() and os.pathsep not in str(p) for p in (*paths, w)), 'settings')
    search = os.pathsep.join(map(str, [*paths, w/'module']))
    record = formal(tool, paths, search, w)
    record.update(separate(tool, spec.project, spec.vendor, search, w/'kernel', spec.nanoda, spec.jobs))
    raw = encode(record)
    (w/'article.json').write_text(raw, 'ascii')
    check(raw, sha(spec.nanoda))
    sys.stdout.write(raw)

if __name__ == '__main__':
    main()
