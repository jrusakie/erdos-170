#!/usr/bin/env python3
"""Alter an isolated copy of a source file for a negative control.

usage: alter.py CHANGE FILE

Of Ruler170/Attainment.lean: none, removed, weakened, unfinished, assumed.
Of the original question: statement, definition.
"""
from pathlib import Path
import sys

STATEMENT = 'theorem erdos170.minimum : IsLeast feasibleMasses erdos170.answer := by\n'
REPORT = '#print axioms Erdos170.erdos170.minimum\n'


def once(text, old, new):
    if text.count(old) != 1:
        sys.exit('ALTER FAIL expected once: ' + old)
    return text.replace(old, new)


def main():
    change, path = sys.argv[1], Path(sys.argv[2])
    text = path.read_text(encoding='utf-8')
    if change == 'statement':
        text = once(text, '(𝓝 erdos170.answer) := by sorry', '(𝓝 (erdos170.answer ^ 2)) := by sorry')
    elif change == 'definition':
        text = once(text, 'k = a₁ - a₀\n\n', 'k + a₀ = a₁\n\n')
    elif change != 'none':
        head, tail = once(text, STATEMENT, '\0').split('\0')
        proof, end = tail.split('\nend Erdos170\n')
        new = {
            'removed': '',
            'weakened': 'theorem erdos170.minimum : ∃ x, IsLeast feasibleMasses x :=\n'
                        '  ⟨_, Ruler170.Compactness.attained, by\n'
                        '    rintro _ ⟨μ,hm,hf,rfl⟩\n    exact rulerConstant_le_mass μ hf⟩\n',
            'unfinished': STATEMENT.replace(' by\n', ' by sorry\n'),
            'assumed': 'axiom shortcut : IsLeast feasibleMasses erdos170.answer\n' +
                       STATEMENT.replace(' by\n', ' shortcut\n'),
        }[change]
        text = head + new + '\nend Erdos170\n' + end
        if change == 'removed':
            text = once(text, REPORT, '')
    path.write_text(text, encoding='utf-8')
    print('ALTERED', path.name, change)


if __name__ == '__main__':
    main()
