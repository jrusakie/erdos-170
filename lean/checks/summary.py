#!/usr/bin/env python3
"""Verify the output, duration, exit and application-specific evidence for each phase.

Usage: summary.py REPORTS [--check-only]
The proofs are checked by the kernels. The checks here catch incomplete,
inconsistent or damaged records. A digest alone does not authenticate a run.
"""
from datetime import datetime
import hashlib
import json
import math
from pathlib import Path
import re
import sys

SPEC = Path(__file__).resolve().parent
MODULES = (SPEC / 'modules.txt').read_text(encoding='utf-8').splitlines()
EXPECTED = (SPEC / 'expected.tsv').read_text(encoding='utf-8').splitlines()
OFFICIAL = '83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011'
RELEASE = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
KERNEL = '7aa17cf6d5aca6a298db935f5a317076db2d1e25'
ALLOWED = 'Classical.choice,Quot.sound,propext'
MAINS = ['Erdos170.erdos170',
         'Erdos170.erdos170.minimum',
         'Erdos170.erdos170.prefix',
         'Erdos170.erdos170.quintic',
         'Ruler170.Balanced.seven',
         'Erdos170.erdos170.analytic_value',
         'Erdos170.erdos170.series_by_equations',
         'Erdos170.erdos170.regroup',
         'Erdos170.erdos170.read327',
         'Erdos170.erdos170.frequent']
TAGS = ('limit','minimum','prefix','quintic','seven','analytic','digits','regroup','read327','frequent')
ROOTS = ['Ruler170.Limit', 'Ruler170.Attainment']
REQUIRED = {
    'clean': ['NO COMPILED FILES before anything is generated or installed'],
    'sources': ['LISTINGS PASS 50 files', 'RECOVER PASS 25 modules', 'NO COMPILED FILES',
                'TEXT PASS ' + OFFICIAL, 'LEAN SOURCES OK ', f'LEAN MODULES OK {len(MODULES)} ',
                'SOURCES PASS'],
    'scan': [f'SCAN PASS {len(MODULES)} files,'],
    'prepare': ['NO COMPILED FILES', 'Lean (version 4.36.0,', 'TOOL leanchecker ', 'TOOL leanexport ',
                'MATHLIB CACHE files present before the download: 0', 'PACKAGES PASS 11 revisions,',
                'TEXT PASS ' + OFFICIAL, 'PREPARE PASS'],
    'build': ['Build completed successfully', f'COMPILED PASS {len(MODULES)} of {len(MODULES)} modules',
              f'LEAN PROJECT Built={len(MODULES)}, Replayed=0, Fetched=0, Unpacked=0',
              'PACKAGES PASS 11 revisions,', 'BUILD PASS'],
    'axioms': ['STATEMENTS PASS ', 'READ PAIRS PASS 318 states and 452 individual readings', 'GRAPH PASS ', f'AXIOM AUDIT PASS {len(EXPECTED)} expected,'] +
              ['AXIOMS ' + n + ' ' + ALLOWED for n in MAINS],
    'statement': ['IDENTITIES PASS 8 identities, 4 external controls, 4 altered statements rejected'],
    'comparator': ['nanoda kernel accepts the solution', 'Lean default kernel accepts the solution',
                   'Your solution is okay!', 'COMPARATOR PASS 3 theorems and 1 answer, 2 altered originals rejected'],
    'leanchecker': [f'LEANCHECKER PASS {len(MODULES)} modules, one process each'],
    'kernel': [f'REPLAY PASS {len(EXPECTED)} '] +
              [f'CONTROL {n} {test}' for n in MAINS for test in
               ['exact copy accepted', 'altered type rejected declTypeMismatch',
                'altered proof rejected declTypeMismatch']],
    'nanoda': ['NANODA BUILT ' + KERNEL + ' binary '],
    'external': ['IDENTITY KERNEL PASS P -> P accepted and P -> Q rejected by definitional equality',
                 'NANODA nanoda exit 0 ', 'EXPORT SHA256 ', 'NANODA PASS '] +
                ['NANODA ' + key + suffix for key in TAGS
                 for suffix in ('-intact exit 0 ', '-altered-type exit ', '-altered-value exit ')] +
                ['REJECTED ' + n + ' ' + change for n in MAINS for change in
                 ('type replaced by False', 'value replaced by True.intro')],
    'controls': ['GRAPH PASS ', 'CONTROLS PASS 1 unchanged copy accepted, 8 alterations rejected'] +
                ['REJECTED as expected, exit 1: ' + cause for cause in
                 ('missing declaration Erdos170.erdos170.minimum', 'Type mismatch',
                  'disallowed axiom sorryAx', 'local axiom Erdos170.shortcut',
                  "while replaying declaration 'planted", '1 - 2 * b < 2 * a ^ 2 → SparseRulers.Feasible',
                  'Ruler170.Borel.BlockTests →', 'INVENTORY FAIL changed file Ruler170/Profile.lean')],
    **{'fresh-' + n: ['COMMAND lake env leanchecker -v --fresh ' + n, 'replaying ' + n + ' with --fresh',
                      'FRESH PASS ' + n] for n in ROOTS}
}
PHASES = list(REQUIRED)


def demand(ok, why):
    if not ok:
        raise ValueError(why)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def raw(name, blob, row):
    demand(len(blob) > 0, 'empty log ' + name)
    demand(blob.endswith(('END PASS ' + name + '\n').encode()), 'truncated log ' + name)
    demand(row['sha256'] == digest(blob) and row['bytes'] == len(blob), 'log digest ' + name)
    lines = blob.decode('utf-8').splitlines()
    demand(sum(line.startswith('END PASS ') for line in lines) == 1, 'repeated end ' + name)
    for mark in REQUIRED[name]:
        demand(any(line.startswith(mark) for line in lines), 'missing evidence ' + name + ' ' + mark)
    if name == 'external':
        for key in TAGS:
            for tag in ('intact','altered-type','altered-value'):
                prefix = f'NANODA {key}-{tag} exit '
                hits = [line[len(prefix):] for line in lines if line.startswith(prefix)]
                demand(len(hits) == 1, 'external row ' + key + '-' + tag)
                code = int(hits[0].split()[0])
                if tag == 'intact':
                    demand(code == 0 and 'declarations with no errors' in hits[0],
                           'external original ' + key)
                else:
                    demand(code != 0 and 'self.def_eq(u, v)' in hits[0],
                           'external mutation ' + key + '-' + tag)
        demand([x for x in lines if x.startswith('REJECTED ')] ==
               [s for s in REQUIRED[name] if s.startswith('REJECTED ')], 'external rejection order')
    if name.startswith('fresh-'):
        demand(lines[:-1] == REQUIRED[name], 'unexpected fresh output ' + name)
    if name == 'leanchecker':
        demand([s[10:] for s in lines if s.startswith('replaying ')] == MODULES, 'module list')
    if name == 'prepare':
        demand(any(RELEASE in s and s.startswith('Lean (version') for s in lines), 'Lean revision')
        demand(any(re.fullmatch(r'MATHLIB CACHE origin https://cache\.mathlib\.org, '
                                 r'files after the download: [1-9]\d*', s) for s in lines), 'official cache')
    if name == 'axioms':
        demand(lines[:len(SHOW)] == SHOW, 'declaration types or axioms')
        demand([s.rsplit(' ', 1)[0].removeprefix('AXIOMS ') for s in lines if s.startswith('AXIOMS ')] ==
               [s.split('\t')[1] for s in EXPECTED], 'axiom inventory')
    if name == 'controls':
        demand(sum(s.startswith("REJECTED as expected, exit 1: while replaying declaration 'planted")
                   for s in lines) == 2, 'planted negative replays')
    return lines


SHOW = (SPEC / 'Show.expected').read_text(encoding='utf-8').splitlines()


def validate(directory):
    status = (directory / 'status.tsv').read_text(encoding='utf-8').splitlines()
    demand([line.split('\t')[0] for line in status] == PHASES, 'phase order, missing or repeated phase')
    source = digest((SPEC / 'sources.sha256').read_bytes())
    rows, logs = {}, {}
    for name, line in zip(PHASES, status):
        row = json.loads((directory / (name + '.json')).read_bytes())
        demand(row['phase'] == name and row['log'] == name + '.log', 'log path ' + name)
        demand(row['exit_status'] == 0, 'nonzero exit ' + name)
        demand(row['source_list_sha256'] == source, 'source list ' + name)
        demand(all(math.isfinite(row[k]) and row[k] >= 0 for k in
                   ('sys_seconds', 'user_seconds', 'elapsed', 'max_rss_kb')), 'resources ' + name)
        demand(row['elapsed'] > 0 and row['max_rss_kb'] > 0, 'no measurement ' + name)
        ts = [datetime.fromisoformat(row[k].replace('Z', '+00:00')) for k in ('utc_start','utc_end')]
        demand(ts[0] <= ts[1] and abs((ts[1]-ts[0]).total_seconds() - row['elapsed']) < 5,
               'clock ' + name)
        demand(line.split('\t') == [name, row['utc_start'], f"{row['elapsed']:.1f}",
                                    f"{row['max_rss_kb']/1024:.0f}", "0"], 'status ' + name)
        rows[name] = row
        logs[name] = raw(name, (directory / row['log']).read_bytes(), row)
    demand(len({(r['system'], r['machine']) for r in rows.values()}) == 1, 'machine changed')
    totals = next(x for x in logs['axioms'] if x.startswith('GRAPH PASS ')).split()[2:]
    demand('REPLAY PASS ' + ' '.join(totals) in logs['kernel'], 'kernel count')
    demand([x for x in logs['external'] if x.startswith('NANODA PASS ')] ==
           [f'NANODA PASS {totals[2]} declarations, {len(MAINS)} selected theorems, '
            f'{2*len(MAINS)} altered inputs rejected'], 'external count')
    checker = next(x.split()[-1] for x in logs['nanoda'] if x.startswith('NANODA BUILT '))
    demand('CHECKER ' + checker in logs['external'], 'external kernel changed')
    axioms = (directory / 'axioms-expected.tsv').read_text(encoding='utf-8').splitlines()
    demand([l.rsplit('\t',1)[0] for l in axioms] == EXPECTED, 'axiom table names')
    all_rows = (directory / 'axioms-all.tsv').read_text(encoding='utf-8').splitlines()
    demand(len(all_rows) == int(totals[1]), 'axiom table size')
    all_axioms = dict(x.split('\t') for x in all_rows)
    demand(len(all_axioms) == len(all_rows) and all(set(x.split(',')) <= set(ALLOWED.split(',')) or x == '-'
               for x in all_axioms.values()), 'axiom table')
    for line in axioms:
        _, n, uses = line.split('\t')
        demand(all_axioms[n] == uses and 'AXIOMS ' + n + ' ' + uses in logs['axioms'], 'axioms ' + n)
    demand(all(all_axioms[n] == ALLOWED for n in MAINS), 'main axioms')
    return rows, logs


def controls(directory, rows):
    name = PHASES[-1]
    row = rows[name]
    b = (directory / row['log']).read_bytes()
    marker = REQUIRED[name][1]
    cases = [(b'', 'empty log'), (b[:len(b)//2], 'truncated log'),
             (b.replace(b'COMMAND ', b'COMMAND_', 1), 'log digest'),
             (b.replace(marker.encode(), b'ignored', 1), 'missing evidence')]
    for test, why in cases:
        info = row
        if why == 'missing evidence':
            info = dict(row, sha256=digest(test), bytes=len(test))
        try:
            raw(name, test, info)
        except ValueError as e:
            demand(str(e).startswith(why + ' ' + name), 'wrong rejection ' + str(e))
        else:
            raise ValueError('mutation accepted ' + why)
    name = 'external'
    original = (directory / 'external.log').read_bytes()
    for before, after, why in [
        (b'NANODA digits-altered-value exit ', b'NANODA dropped exit ', 'missing evidence external'),
        (b'assertion failed: self.def_eq(u, v)', b'assertion failed: wrong reason', 'external mutation'),
        (b'REJECTED Erdos170.erdos170.prefix type replaced by False', b'REJECTED other',
         'missing evidence external')]:
        # Preserve the preliminary identity test when amending the first full export.
        start = original.index(b'NANODA limit-intact ')
        changed = original[:start] + original[start:].replace(before,after,1)
        demand(changed != original, 'test input absent')
        try:
            raw(name, changed, dict(rows[name], sha256=digest(changed), bytes=len(changed)))
        except ValueError as e:
            demand(str(e).startswith(why), 'wrong external rejection ' + str(e))
        else:
            raise ValueError('rehashed external mutation accepted')
    return ('REPORT CONTROLS PASS empty, truncated, changed and rehashed incomplete logs rejected. '
            'Three rehashed external forgeries rejected.')


def main():
    directory = Path(sys.argv[1])
    rows, logs = validate(directory)
    passed = controls(directory, rows)
    first, last = rows[PHASES[0]], rows[PHASES[-1]]
    report = dict(complete=True, system=first['system'], machine=first['machine'],
                  utc_start=first['utc_start'], utc_end=last['utc_end'], phases=rows, controls=passed)
    out = ['# Lean checks', '', first['system'] + ' ' + first['machine'] + '. All 15 phases passed.',
           '', '| Phase | Elapsed s | User s | System s | Peak MiB | Exit | UTC start |',
           '|---|---:|---:|---:|---:|---:|---|']
    for name, r in rows.items():
        out.append(f"| {name} | {r['elapsed']:.1f} | {r['user_seconds']:.1f} | "
                   f"{r['sys_seconds']:.1f} | {r['max_rss_kb']/1024:.1f} | {r['exit_status']} | {r['utc_start']} |")
    out += ['', '```text', *[line for n, lines in logs.items() for line in lines
                                if line.startswith(tuple(REQUIRED[n]))], passed, '```', '']
    files = {'SUMMARY.md': '\n'.join(out), 'summary.json': json.dumps(report, indent=2) + '\n'}
    for path, body in files.items():
        if sys.argv[2:] == ['--check-only']:
            demand((directory / path).read_text(encoding='utf-8') == body, 'changed summary ' + path)
        else:
            (directory / path).write_text(body, encoding='utf-8')
    print(passed)
    print('LEAN SUMMARY PASS', len(rows), 'phases including CLI fresh on both roots')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, IndexError, StopIteration) as error:
        sys.exit('SUMMARY FAIL ' + str(error))
