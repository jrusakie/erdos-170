"""convert.py -- how the optimiser's files became the data-only files data/l1fin/{bak_K40,deep80,deep80/fin}/*.npz, and the test that nothing changed.
verify.py does not use this program.

  python3 certificates/tools/convert.py digest            recomputes the content digest of the 64 distributed files and compares it with tools/conversion.json
                                                          (needs numpy; does not use pickle)
  python3 certificates/tools/convert.py compare DIR       for the owner of the original pickle files DIR/l1fin/...: loads both files of each pair, compares every
                                                          field (types, containers, order of keys, every float bit for bit) and writes tools/conversion.json

The content digest is a SHA-256 over a canonical serialisation written here independently of code/lib/dataio.py: a type name for every object, the number of
items of every container, 8 bytes for every float, dtype and raw bytes for every vector.  The original pickle files are not distributed; for them the digest was
computed with a loader that accepts only numpy arrays, numpy scalars and Fraction.  One field was normalised before the comparison: 'parent' contained the path of
the parent file and now contains its base name with the new extension; no program reads anything but that base name."""
import hashlib, json, os, struct, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); CERT = os.path.dirname(HERE); TABLE = os.path.join(HERE, 'conversion.json'); sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(CERT, 'code', 'lib'))
import dataio


def feed(h, o, n):
    t = type(o); n[t.__name__] = n.get(t.__name__, 0) + 1; h.update(t.__name__.encode() + b':')
    if o is None: pass
    elif t is bool: h.update(b'1' if o else b'0')
    elif t is int: h.update(b'%d;' % o)
    elif t is str: b = o.encode('utf-8'); h.update(b'%d;' % len(b) + b)
    elif t is float or t is np.float64: h.update(struct.pack('<d', float(o)))
    elif t is Fraction: h.update(b'%d/%d;' % (o.numerator, o.denominator))
    elif t is list or t is tuple:
        h.update(b'%d;' % len(o))
        for x in o: feed(h, x, n)
    elif t is dict:
        h.update(b'%d;' % len(o))
        for k, v in o.items(): feed(h, k, n); feed(h, v, n)
    elif t is np.ndarray: h.update(('%s%r;' % (o.dtype.str, o.shape)).encode() + o.tobytes()); n['numbers in vectors'] = n.get('numbers in vectors', 0) + o.size
    else: raise TypeError(t)


def digest(o): h = hashlib.sha256(); n = {}; feed(h, o, n); return h.hexdigest(), n
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def names():
    out = []
    for d in ('l1fin/bak_K40', 'l1fin/deep80', 'l1fin/deep80/fin'): out += [d + '/' + f for f in sorted(os.listdir(os.path.join(CERT, 'data', d))) if f.endswith('.npz')]
    return out


def original(path):
    import pickle
    ok = {('numpy._core.multiarray', '_reconstruct'), ('numpy.core.multiarray', '_reconstruct'), ('numpy', 'ndarray'), ('numpy', 'dtype'), ('numpy._core.multiarray', 'scalar'), ('numpy.core.multiarray', 'scalar'), ('fractions', 'Fraction'),
          ('numpy._core.numeric', '_frombuffer'), ('numpy.core.numeric', '_frombuffer')}

    class Safe(pickle.Unpickler):
        def find_class(self, module, name):
            if (module, name) not in ok: raise pickle.UnpicklingError('not admitted: %s.%s' % (module, name))
            return super().find_class(module, name)
    with open(path, 'rb') as fh: o = Safe(fh).load()
    if isinstance(o, dict) and isinstance(o.get('parent'), str): o['parent'] = os.path.splitext(os.path.basename(o['parent']))[0] + '.npz'
    return o


def main(a):
    if a[:1] == ['digest']:
        T = {z['file']: z for z in json.load(open(TABLE))['files']}; F = names(); bad = [f for f in F if f not in T or digest(dataio.load(os.path.join(CERT, 'data', f)))[0] != T[f]['content_sha256']] + [f for f in T if f not in F]
        print('%d files: %s' % (len(F), 'all content digests equal' if not bad else 'DIFFERENT: ' + ', '.join(bad))); return 1 if bad else 0
    if a[:1] == ['compare'] and len(a) == 2:
        out = []; tot = {}
        for f in names():
            p = os.path.join(a[1], f[:-4] + '.pkl'); q = os.path.join(CERT, 'data', f); x, y = original(p), dataio.load(q); d = dataio.equal(x, y); (hx, n), (hy, _) = digest(x), digest(y); assert d == [] and hx == hy, (f, d[:3])
            for k, v in n.items(): tot[k] = tot.get(k, 0) + v
            out.append(dict(file=f, sha256=sha(q), bytes=os.path.getsize(q), original_sha256=sha(p), original_bytes=os.path.getsize(p), content_sha256=hx, differences=0))
        json.dump(dict(README='Equivalence of the 64 converted files with the original pickle files; see tools/convert.py. content_sha256 is the same for the original and for the distributed file.', objects_compared=tot,
                       original_bytes=sum(z['original_bytes'] for z in out), bytes=sum(z['bytes'] for z in out), files=out), open(TABLE, 'w'), indent=1); print('%d pairs equal; objects compared: %s' % (len(out), tot)); return 0
    print(__doc__); return 2


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
