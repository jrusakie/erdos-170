#!/usr/bin/env python3
"""Exercise the low-precision branch of the proved rational algorithm in Lean.

The interpreted values are a reproducibility check. The kernel proof of the
error bound is independent of the interpreter. No execution of the branch
for n greater than 247 is asserted here.
"""
from pathlib import Path
from fractions import Fraction
import argparse, json, os, re, subprocess, sys

HERE = Path(__file__).resolve().parent
QUERY = """import Ruler170.RapidEmit

/-! Evaluate the certified constant branch, including its last precision. -/

open Ruler170.Rapid Ruler170.Rapid.Construct

example (n : ℕ) (h : n ≤ 247) : calculate n = amount := by
  simp [calculate, h]

#eval (calculate 0).num
#eval (calculate 0).den
#eval (calculate 247).num
#eval (calculate 247).den
#eval (List.range 248).all fun n => calculate n == amount
#eval (calculate 247) == amount + 1 / 10^75
#print axioms Ruler170.Rapid.Construct.calculate_error
"""
AXIOMS = ("'Ruler170.Rapid.Construct.calculate_error' depends on axioms: "
          "[propext, Classical.choice, Quot.sound]\n")

def require(cond, label):
    if not cond:
        raise ValueError(label)

def encode(result):
    return json.dumps(result, ensure_ascii=True, sort_keys=True, allow_nan=False)+'\n'

def check(raw):
    obj = json.loads(raw)
    require(encode(obj) == raw and set(obj) == {'input', 'output', 'stderr', 'exit'},
            'interpreter record')
    require(obj['input'] == QUERY and obj['stderr'] == '' and
            type(obj['exit']) is int and obj['exit'] == 0, 'interpreter invocation')
    code = (HERE.parent/'lean/Ruler170/RapidAmount.lean').read_text('utf-8')
    match = re.findall(r'^def amount : ℚ := \(([0-9]+) : ℚ\) / 10\^75$', code, re.M)
    require(len(match) == 1, 'unique rational amount')
    value = Fraction(int(match[0]), 10**75)
    pair = str(value.numerator)+'\n'+str(value.denominator)+'\n'
    require(obj['output'] == pair*2+'true\nfalse\n'+AXIOMS, 'rational value, comparisons or axioms')
    require(Fraction(1,2**248) < Fraction('4.14e-75') < Fraction(1,2**247), 'precision boundary')
    return value

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('toolchain','project','vendor','work'):
        parser.add_argument('--'+name, type=lambda s: Path(s).resolve(), required=True)
    spec = parser.parse_args()
    tool, project, w = spec.toolchain, spec.project, spec.work
    paths = [project/'.lake/build/lib/lean',tool/'lib/lean',spec.vendor]
    require(all(p.is_dir() and os.pathsep not in str(p) for p in paths), 'Lean path')
    w.mkdir(exist_ok=False, parents=True)
    env = dict(HOME=str(w), TMPDIR=str(w), PATH=f'{tool}/bin:/usr/bin:/bin:/usr/sbin:/sbin',
               LANG='en_US.UTF-8', LEAN_SYSROOT=str(tool), LEAN_PATH=os.pathsep.join(map(str,paths)),
               LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
    result = subprocess.run([tool/'bin/lean', '--stdin'], env=env, cwd=project,
                            input=QUERY.encode(), capture_output=True, timeout=600)
    raw = encode({'input':QUERY,'output':result.stdout.decode(),'stderr':result.stderr.decode(),
                  'exit':result.returncode})
    (w/'interpreter.json').write_text(raw, encoding='ascii')
    check(raw)
    sys.stdout.write(raw)

if __name__ == '__main__':
    main()
