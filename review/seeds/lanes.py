"""Reproduce the hexadecimal input to the two matrix proofs.

Only integer reading and placement are tested here. LanesMeasure.lean and
LanesChecked.lean test the actual values and products in the kernel.
"""

from pathlib import Path


def word(seq):
    return int.from_bytes(b''.join(x.to_bytes(12, 'little') for x in seq), 'little')


def packet(row):
    return (word(max(0, v) for v in row), word(max(0, -v) for v in row))


def reference(a, p, q):
    return f"""module

public import Ruler170.LanesSamples

/-!
# Rounded input for the two sample matrices

Reconstructed by checks/lanes.py. Coordinates are scaled by 2^40.
The wide digits use radix 2^96, least significant digit first.
-/

@[expose] public section
namespace Ruler170.Lanes

def model : Data := ⟨{a},
  0x{word(p):x},
  0x{word(q):x}⟩

theorem valid : model.valid = true := by decide +kernel
theorem scalar : |(S:ℝ)*Ruler170.Stationary.a₀ - model.z| ≤ 1 := by
  change |(S:ℝ)*Ruler170.Stationary.a₀ - ({a}:ℕ)| ≤ 1
  norm_num [S,Ruler170.Stationary.a₀]

end Ruler170.Lanes
#print axioms Ruler170.Lanes.valid
"""

def rows(name, start, w):
    data = []
    for i in range(start, start+50):
        v, u = packet(w[400*i:400*i+400])
        data.append(f'  (0x{v:x},\n   0x{u:x})')
    content = ',\n'.join(data)
    return f"""module

public import Ruler170.LanesReference

/-!
# Rows {start} through {start+49} of the proposed correction

The two words record positive and negative parts, respectively.
Reconstructed by checks/lanes.py. Both parts enter the checked row norm.
-/

@[expose] public section
namespace Ruler170.Lanes

def group{name} : Vec := [
{content}]

theorem check{name} : model.batch {start} group{name} = true := by decide +kernel
theorem length{name} : group{name}.length = 50 := by decide +kernel

end Ruler170.Lanes
#print axioms Ruler170.Lanes.check{name}
"""


def sources(record):
    a, p, q, w = (record[k] for k in ('scalar', 'plus', 'minus', 'matrix'))
    if (record['denominator'] != 2**40 or len(p) != 799 or len(q) != 400
            or len(w) != 400**2 or type(a) is not int
            or not all(type(v) is int and 0 <= v < 2**40 for v in p+q)
            or not all(type(v) is int and abs(v) < 2**40 for v in w)):
        raise ValueError('matrix dimensions or units')
    yield 'LanesReference', reference(a, p, q)
    for i, name in enumerate('ABCDEFGH'):
        yield 'LanesRows' + name, rows(name, 50*i, w)


def same(folder, record):
    for name, source in sources(record):
        if (Path(folder) / (name+'.lean')).read_bytes() != source.encode('utf-8'):
            raise ValueError('matrix source ' + name)
