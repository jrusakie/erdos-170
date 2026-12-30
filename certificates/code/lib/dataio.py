"""dataio.py -- data-only storage of nested Python containers with NumPy vectors (no executable content, no pickle).

A file is a compressed .npz archive that is read with allow_pickle=False.  It has three members:
  tree  uint8 vector: the UTF-8 bytes of one JSON document that describes the containers
  f8    float64 vector: the pool of all float64 vectors, bit for bit
  i8    int64 vector: the pool of all int64 vectors
JSON encoding of a value (every type below is restored exactly, including the difference between list and tuple, and between a Python float
and a NumPy float64 scalar):
  null, true, false, integers, strings        themselves
  Python float                                 a JSON number written with repr (the shortest decimal that restores the same binary64 number)
  dict whose keys are all strings              a JSON object
  ["L", ...] list    ["T", ...] tuple          ["D", k1, v1, k2, v2, ...] dict with other keys (order kept)
  ["F", x]   numpy.float64 scalar              ["Q", "p/q"] fractions.Fraction
  ["A", offset, length] float64 vector         ["I", offset, length] int64 vector (positions in the pools f8 and i8)
Any other type, a non-finite number, or a vector that is not one-dimensional is refused when writing.  Every vector is returned as a fresh copy.

  load(path) -> object        save(object, path)        equal(a, b) -> list of differences (exact, types included; empty = equal)
"""
import json, math
from fractions import Fraction
import numpy as np


class _Writer:
    def __init__(self): self.f, self.i, self.fpos, self.ipos, self.fn, self.jn = [], [], {}, {}, 0, 0

    def vec(self, v):
        if v.ndim != 1: raise TypeError('only one-dimensional vectors are stored, got shape %r' % (v.shape,))
        b = v.tobytes()
        if v.dtype == np.dtype('<f8'):
            if not np.isfinite(v).all(): raise ValueError('non-finite entry')
            if b not in self.fpos: self.fpos[b] = self.fn; self.f.append(np.array(v)); self.fn += len(v)
            return ['A', self.fpos[b], len(v)]
        if v.dtype == np.dtype('<i8'):
            if b not in self.ipos: self.ipos[b] = self.jn; self.i.append(np.array(v)); self.jn += len(v)
            return ['I', self.ipos[b], len(v)]
        raise TypeError('dtype %r' % v.dtype)

    def enc(self, o):
        t = type(o)
        if o is None or t in (bool, int, str): return o
        if t is float:
            if not math.isfinite(o): raise ValueError('non-finite float')
            return o
        if t is np.float64:
            if not math.isfinite(o): raise ValueError('non-finite float')
            return ['F', float(o)]
        if t is Fraction: return ['Q', '%d/%d' % (o.numerator, o.denominator)]
        if t is list: return ['L'] + [self.enc(x) for x in o]
        if t is tuple: return ['T'] + [self.enc(x) for x in o]
        if t is dict:
            if all(type(k) is str for k in o): return {k: self.enc(v) for k, v in o.items()}
            r = ['D']
            for k, v in o.items(): r += [self.enc(k), self.enc(v)]
            return r
        if t is np.ndarray: return self.vec(o)
        raise TypeError('type %r is not storable' % t)


def save(obj, path):
    w = _Writer(); tree = w.enc(obj); raw = json.dumps(tree, separators=(',', ':'), allow_nan=False, ensure_ascii=True).encode('ascii')
    cat = lambda l, dt: np.concatenate(l) if l else np.zeros(0, dt)
    with open(path, 'wb') as fh:
        np.savez_compressed(fh, tree=np.frombuffer(raw, dtype=np.uint8), f8=cat(w.f, '<f8'), i8=cat(w.i, '<i8'))


def load(path):
    with np.load(path, allow_pickle=False) as z: raw, f8, i8 = z['tree'].tobytes(), z['f8'], z['i8']
    if f8.dtype != np.dtype('<f8') or i8.dtype != np.dtype('<i8') or f8.ndim != 1 or i8.ndim != 1: raise ValueError('bad pools in ' + str(path))

    def dec(o):
        if isinstance(o, dict): return {k: dec(v) for k, v in o.items()}
        if not isinstance(o, list): return o
        k = o[0]
        if k == 'L': return [dec(x) for x in o[1:]]
        if k == 'T': return tuple([dec(x) for x in o[1:]])
        if k == 'A' or k == 'I':
            pool = f8 if k == 'A' else i8; a, n = o[1], o[2]
            if not (0 <= a and 0 <= n and a + n <= len(pool)): raise ValueError('vector outside the pool')
            return pool[a:a + n].copy()
        if k == 'F': return np.float64(o[1])
        if k == 'D': return {dec(o[j]): dec(o[j + 1]) for j in range(1, len(o), 2)}
        if k == 'Q': return Fraction(o[1])
        raise ValueError('unknown tag %r' % (k,))

    return dec(json.loads(raw))


def equal(a, b, where='', out=None, limit=20):
    """exact comparison: same types, same order of dictionary keys, floats and vectors bit for bit (-0.0 differs from 0.0)"""
    out = [] if out is None else out
    if len(out) >= limit: return out
    if type(a) is not type(b): out.append('%s: type %s / %s' % (where, type(a).__name__, type(b).__name__)); return out
    if isinstance(a, dict):
        if list(a) != list(b) or [type(k) for k in a] != [type(k) for k in b]: out.append(where + ': keys differ'); return out
        for (k, x), (k2, y) in zip(a.items(), b.items()): equal(k, k2, where + '{key}', out, limit); equal(x, y, '%s[%r]' % (where, k), out, limit)
    elif isinstance(a, (list, tuple)):
        if len(a) != len(b): out.append(where + ': length differs'); return out
        for n, (x, y) in enumerate(zip(a, b)): equal(x, y, '%s[%d]' % (where, n), out, limit)
    elif isinstance(a, np.ndarray):
        if a.dtype != b.dtype or a.shape != b.shape or a.tobytes() != b.tobytes(): out.append(where + ': vector differs')
    elif isinstance(a, float):                                              # numpy.float64 is a subclass of float
        if float(a).hex() != float(b).hex(): out.append('%s: %r / %r' % (where, a, b))
    elif a != b: out.append('%s: %r / %r' % (where, a, b))
    return out
