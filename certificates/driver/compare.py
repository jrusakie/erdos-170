"""compare.py -- compares a recomputed output with the stored one (standard library only).

Verdicts, from the strongest to the weakest:
  identical                      same bytes
  equal up to timing             same content after removing the declared volatile fields: elapsed times (the JSON keys of TIMEKEY, and times written in a log)
  equal within tolerance         every number agrees within the tolerance declared for that file in TOLERANCE, everything else is equal
  different                      anything else
.npz archives are compared member by member (the compression may depend on the zlib version)."""
import ast, json, re, struct, zipfile

TIMEKEY = re.compile(r'^(time|times|secs?|seconds|elapsed|t|time_s|time_init|run_?time|tot_time|wall|t_(?:nodes|conv|total|H|K))$', re.I)
NUM = re.compile(r'[-+]?(?:\d+\.\d*|\.\d+|\d+)(?:[eE][-+]?\d+)?')
BLAS = 'binary64 linear algebra or convolution: the last bits depend on the BLAS library and on the compiler; the rounding error is bounded a priori in the certificate, so any of these values is admissible'
RADII = 'radii of balls and printed diagnostics may change with the version of FLINT'
CAND = 'candidate computed in floating point (it proves nothing); the certificates accept any candidate that satisfies their inequalities'
DIAG = 'diagnostic in double precision, not a bound used in the proof'
# (pattern of the file, relative tolerance, absolute tolerance, reason)
TOLERANCE = [(r'^data/(matA|matB)/', 1e-6, 1e-9, BLAS), (r'^data/filtB/', 1e-9, 1e-12, BLAS), (r'^data/asym/regionA', 1e-9, 1e-12, BLAS), (r'^data/asym/', 1e-12, 1e-15, BLAS),
             (r'^data/(refaudit/approx|ref2/Ytilde)\.json$', 1e-9, 1e-20, CAND), (r'^data/refaudit/(opnorm|sanity|cover_|test_facts|facts|negcontrol).*log$', 1e-2, 1e-9, DIAG),
             (r'^data/(ident|expchk|lat5)/', 1e-9, 1e-12, DIAG), (r'^data/(l1fin|l1audit)/', 1e-9, 1e-12, BLAS), (r'^data/filtA/', 1e-9, 1e-15, DIAG), (r'', 1e-12, 1e-40, RADII)]


def untime(l):
    l = re.sub(r'"(time|times|secs?|seconds|elapsed|t|time_s|time_init|run_?time|tot_time|wall|t_(?:nodes|conv|total|H|K))": [\d.eE+-]+', r'"\1": <t>', l)
    return re.sub(r'(?i)\b(time|total|elapsed|seconds)(\s*[=:]?\s*)\d+(\.\d+)?', r'\1<t>', re.sub(r'\b\d+(\.\d+)?\s?s\b', '<t>', l)).rstrip()


def strip(o):
    if isinstance(o, dict): return {k: strip(v) for k, v in o.items() if not TIMEKEY.match(k)}
    if isinstance(o, list): return [strip(v) for v in o]
    return untime(o) if isinstance(o, str) else o


def near(a, b, rel, ab): return a == b or abs(a - b) <= max(ab, rel * max(abs(a), abs(b)))


def text_near(a, b, rel, ab):
    """same text around the numbers, numbers close"""
    if a == b: return True
    if NUM.split(a) != NUM.split(b): return False
    return all(near(float(x), float(y), rel, ab) for x, y in zip(NUM.findall(a), NUM.findall(b)))


def walk(a, b, rel, ab, where=''):
    """first difference beyond the tolerance, or None"""
    if type(a) is not type(b) and not (isinstance(a, (int, float)) and isinstance(b, (int, float)) and not isinstance(a, bool) and not isinstance(b, bool)): return '%s: %r / %r' % (where, a, b)
    if isinstance(a, dict):
        if a.keys() != b.keys(): return where + ': keys differ: ' + ', '.join(sorted(map(str, set(a) ^ set(b)))[:5])
        for k in a:
            d = walk(a[k], b[k], rel, ab, where + '/' + str(k))
            if d: return d
        return None
    if isinstance(a, list):
        if len(a) != len(b): return where + ': length %d / %d' % (len(a), len(b))
        for i, (x, y) in enumerate(zip(a, b)):
            d = walk(x, y, rel, ab, where + '/' + str(i))
            if d: return d
        return None
    if isinstance(a, bool) or a is None: return None if a == b else '%s: %r / %r' % (where, a, b)
    if isinstance(a, (int, float)): return None if near(a, b, rel, ab) else '%s: %r / %r' % (where, a, b)
    return None if text_near(a, b, rel, ab) else '%s: %.80r / %.80r' % (where, a, b)


def npy(raw):
    """(dtype, shape, values) of a .npy member with little-endian numbers; no object arrays"""
    if raw[:6] != b'\x93NUMPY': raise ValueError('not a .npy member')
    n, off = (struct.unpack('<H', raw[8:10])[0], 10) if raw[6] == 1 else (struct.unpack('<I', raw[8:12])[0], 12)
    h = ast.literal_eval(raw[off:off + n].decode('latin1')); d, body = h['descr'], raw[off + n:]
    f = {'<f8': 'd', '<i8': 'q', '|u1': 'B', '|b1': '?', '<i4': 'i', '<f4': 'f'}.get(d)
    if f is None: raise ValueError('dtype %r' % (d,))
    return d, list(h['shape']), f, body


def npz(a, b, rel, ab):
    with zipfile.ZipFile(a) as A, zipfile.ZipFile(b) as B:
        if sorted(A.namelist()) != sorted(B.namelist()): return 'different', 'members differ'
        same = True
        for n in A.namelist():
            x, y = A.read(n), B.read(n)
            if x == y: continue
            same = False; dx, sx, fx, bx = npy(x); dy, sy, fy, by = npy(y)
            if n == 'tree.npy':
                p, q = strip(json.loads(bx)), strip(json.loads(by)); d = walk(p, q, rel, ab, n)
            elif dx != dy or sx != sy: d = n + ': type or shape'
            else: d = next(('%s[%d]: %r / %r' % (n, i, u, v) for i, (u, v) in enumerate(zip(struct.unpack('<%d%s' % (len(bx) // struct.calcsize(fx), fx), bx), struct.unpack('<%d%s' % (len(by) // struct.calcsize(fy), fy), by))) if not near(u, v, rel, ab)), None)
            if d: return 'different', d
        return ('identical', 'member by member') if same else ('equal within tolerance', '')


def files(stored, new, name):
    a, b = open(stored, 'rb').read(), open(new, 'rb').read()
    if a == b: return 'identical', ''
    rel, ab, why = next((r, s, w) for p, r, s, w in TOLERANCE if re.search(p, name)); why = 'relative %g, absolute %g: %s' % (rel, ab, why)
    try:
        if name.endswith('.npz'):
            v, d = npz(stored, new, rel, ab); return v, why if v == 'equal within tolerance' else d
        if name.endswith('.json'): x, y = strip(json.loads(a)), strip(json.loads(b))
        elif name.endswith('.jsonl'): x, y = [strip(json.loads(l)) for l in a.splitlines()], [strip(json.loads(l)) for l in b.splitlines()]
        else: x, y = [untime(l) for l in a.decode('utf-8').splitlines()], [untime(l) for l in b.decode('utf-8').splitlines()]
    except (ValueError, KeyError, zipfile.BadZipFile) as e: return 'different', 'unreadable: %s' % e
    if repr(x) == repr(y): return 'equal up to timing', ''
    d = walk(x, y, rel, ab); return ('different', d) if d else ('equal within tolerance', why)
