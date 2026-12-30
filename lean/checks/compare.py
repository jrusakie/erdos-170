#!/usr/bin/env python3
"""Compare the statement proved here with the pinned Formal Conjectures file.

usage: compare.py text ROOT [PACKAGE]    source text
       compare.py identities REPORTS     logs of OfficialCheck and AlteredCheck

text        upstream/170.lean.txt must have the pinned SHA-256 and, with PACKAGE,
            equal the file in the fetched checkout. Ruler170/Limit.lean must be that
            file with the three `sorry` filled and material inserted: every other
            line of the original occurs in it, unchanged and in the same order.
identities  eight equalities by `rfl` with the original compiled module, four
            declarations of the original that must still show `sorryAx`, and four
            altered statements that must fail, each at its own equality.
"""
import hashlib
from pathlib import Path
import re
import sys

SHA = '83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011'
REVISION = '5f2098d5aa4410777edbbc2d49b5b8671eec7835'
QUESTION = 'FormalConjectures/ErdosProblems/170.lean'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
# The only lines of the original that change, and what replaces them.
FILLED = {
    'def erdos170.answer : ℝ := sorry':
        'noncomputable def erdos170.answer : ℝ := Ruler170.value',
    'lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by sorry':
        'lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by',
    '    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by sorry':
        '    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) :=',
}


def need(condition, message):
    if not condition:
        sys.exit('COMPARE FAIL ' + message)


def between(text, start, end):
    need(text.count(start) == 1, 'expected once: ' + start)
    tail = text.split(start, 1)[1]
    need(end in tail, 'expected after it: ' + end)
    return start + tail.split(end, 1)[0]


def text(root, package):
    raw = (root / 'upstream/170.lean.txt').read_bytes()
    need(hashlib.sha256(raw).hexdigest() == SHA, 'upstream/170.lean.txt is not the pinned file')
    if package:
        need((package / QUESTION).read_bytes() == raw, 'the fetched checkout has another question')
        print('REFERENCE fetched checkout', REVISION, QUESTION, 'identical')
    original = raw.decode('utf-8')
    solution = (root / 'Ruler170/Limit.lean').read_text(encoding='utf-8')
    rows, position, lines, filled = solution.splitlines(), 0, 0, 0
    for line in original.splitlines():
        if line in FILLED:
            line, filled = FILLED[line], filled + 1
        need('sorry' not in line, 'unexpected placeholder: ' + line)
        while position < len(rows) and rows[position] != line:
            position += 1
        need(position < len(rows), 'line of the original missing or out of order: ' + line)
        position, lines = position + 1, lines + 1
    need(filled == len(FILLED) == original.count('sorry'), 'number of placeholders')
    definitions = between(original, 'open scoped Topology', 'def erdos170.answer')
    need(definitions in solution, 'the definitions are not contiguous in Limit.lean')
    rebuilt = (root / 'checks/OfficialCheck.lean').read_text(encoding='utf-8')
    need(definitions.replace('@[category API, AMS 5]\n', '') in rebuilt, 'OfficialCheck definitions')
    slot = between(original, 'lemma erdos170 : ', ' := by sorry').split(' : ', 1)[1]
    target = 'def Target (x : ℝ) : Prop :=\n  ' + slot.replace('erdos170.answer', 'x') + '\n'
    need(target in rebuilt and target in solution, 'OfficialCheck target')
    bounds = between(original, 'lemma erdos170.existing_bounds :\n', ' := by sorry').split(' :\n', 1)[1]
    need('def Existing : Prop :=\n' + bounds + '\n' in rebuilt, 'OfficialCheck bounds')
    for name in ('lower_bound', 'upper_bound'):
        need(between(original, 'noncomputable abbrev ' + name + ' := ', '\n') + '\n' in rebuilt, name)
    print('TEXT PASS', SHA, lines, 'lines of the original in order,', filled, 'placeholders filled')


def identities(reports):
    def read(name):
        out = (reports / (name + '.log')).read_text(encoding='utf-8')
        need(not re.search('PANIC|uncaught exception|unknown identifier|unknown constant|timeout', out, re.I),
             'wrong kind of failure in ' + name)
        return out
    question = read('Question')
    need(len(re.findall('declaration uses `sorry`', question)) == 3 and ' error' not in question,
         'the original must compile with exactly three placeholders')
    log = read('OfficialCheck')
    need(': error' not in log, 'OfficialCheck has errors')
    reported = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M)
    equal = ['UpstreamCheck.' + n for n in ('coverage', 'domains', 'trivial', 'minimum', 'target',
                                            'lower', 'upper', 'existing')]
    holes = ['UpstreamCheck.external_control', 'Erdos170.erdos170.answer', 'Erdos170.erdos170',
             'Erdos170.erdos170.existing_bounds']
    need([n for n, _ in reported] == equal + holes, 'unexpected list of declarations')
    for name, axioms in reported:
        axioms = set(axioms.split(', '))
        if name in equal:
            need(axioms <= STANDARD, 'axioms of ' + name)
            print('IDENTITY', name, 'rfl')
        else:
            need('sorryAx' in axioms, 'the original lost its placeholder: ' + name)
            print('ORIGINAL', name, 'has sorryAx, as expected')
    altered = read('AlteredCheck')
    source = (Path(__file__).resolve().parent / 'AlteredCheck.lean').read_text(encoding='utf-8').splitlines()
    starts = [i for i, line in enumerate(source, 1) if line.startswith('theorem ')]
    errors = [(int(line), message) for line, message in
              re.findall(r'^\S*AlteredCheck\.lean:(\d+):\d+: error: (.+)$', altered, re.M)]
    need(len(starts) == 4 and len(errors) == altered.count(': error') == 7, 'number of errors')
    for k, start in enumerate(starts):
        end = (starts + [len(source) + 1])[k + 1]
        group = [m for line, m in errors if start <= line < end]
        if k < 3:
            good = len(group) == 2 and group[0].startswith('Not a definitional equality') and \
                group[1].startswith('Type mismatch')
        else:
            good = len(group) == 1 and group[0].startswith('Tactic `rfl` failed')
        need(good, 'altered statement not rejected for the expected reason: ' + source[start - 1])
        print('ALTERED', source[start - 1].split()[1], 'rejected')
    need(altered.count('is not definitionally equal to the right-hand side') == 4, 'reasons')
    print('IDENTITIES PASS', len(equal), 'identities,', len(holes), 'external controls,',
          len(starts), 'altered statements rejected')


if __name__ == '__main__':
    if len(sys.argv) in (3, 4) and sys.argv[1] == 'text':
        text(Path(sys.argv[2]), Path(sys.argv[3]) if len(sys.argv) == 4 else None)
    elif len(sys.argv) == 3 and sys.argv[1] == 'identities':
        identities(Path(sys.argv[2]))
    else:
        sys.exit(__doc__)
