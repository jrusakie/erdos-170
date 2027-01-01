"""Exact file comparison for the numerical certificate archive.

Non-timing changes are fatal, including altered decimal strings or NPZ members.
"""
import ast
from pathlib import Path
import struct
from timing import separate, reconstruct


def npy(raw):
    """(dtype, shape, values) of a .npy member with little-endian numbers; no object arrays"""
    if raw[:6] != b'\x93NUMPY': raise ValueError('not a .npy member')
    n, off = (struct.unpack('<H', raw[8:10])[0], 10) if raw[6] == 1 else (struct.unpack('<I', raw[8:12])[0], 12)
    h = ast.literal_eval(raw[off:off + n].decode('latin1')); d, body = h['descr'], raw[off + n:]
    f = {'<f8': 'd', '<i8': 'q', '|u1': 'B', '|b1': '?', '<i4': 'i', '<f4': 'f'}.get(d)
    if f is None: raise ValueError('dtype %r' % (d,))
    return d, list(h['shape']), f, body



def files(stored, new, name):
    a, b = Path(stored).read_bytes(), Path(new).read_bytes()
    u, r = separate(name, a)
    v, t = separate(name, b)
    if a == b:
        return "identical", ""
    if u != v or [k for k, _ in r] != [k for k, _ in t]:
        return "different", "data or structure differ outside the elapsed-time fields"
    assert r != t and reconstruct(name, u, t) == b and reconstruct(name, v, r) == a
    return "equal up to timing", "%d elapsed values changed" % sum(x != y for x, y in zip(r, t, strict=True))
