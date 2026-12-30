# Erdos Problem 170, certificate package.  Piece l1audit: Appendix C (replay in ball arithmetic); verify.py group(s): localization.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""replay.py (tag l1audit): strict replay of the whole chain of L1 with the ball-arithmetic core arbv.bound.  No tolerance anywhere: every state is a SUPERSET of what has been deduced here.
  replay.py old FILE            trees of stage1.py / prove.py / prove2.py (hypotheses are printed and the lobes are checked against them)
  replay.py engine              run1.npz            -> data/l1audit/st_engine.npz
  replay.py root                chain_root.npz      -> data/l1audit/st_root.npz
  replay.py piece q1,q2,..      chain_16_q.npz      -> data/l1audit/st_piece_q.npz
  replay.py final q1,q2,..      final_16_q.npz      -> data/l1audit/st_final_q.npz
options D=dir (folder of the certificate files), O=dir (folder of the states st_*.npz); default data/l1fin/bak_K40 for D and data/l1audit for O"""
import sys, math, time, hashlib; sys.path.insert(0, 'code/lib'); import dataio
sys.path.insert(0, 'code/l1audit')
from arbv import *
import arbv
PIF = math.pi; OUT = 'data/l1audit/'; SRC = 'data/l1fin/bak_K40/'
for a in list(sys.argv):
    if a.startswith('D='): SRC = a[2:].rstrip('/') + '/'; sys.argv.remove(a)
    if a.startswith('O='): OUT = a[2:].rstrip('/') + '/'; sys.argv.remove(a)
PADF = 2. ** -40


class Know:
    """proved statements in the strong form; comparisons are exact (grid indices, floats)"""
    def __init__(s, l=()): s.l = [tuple(q) for q in l]

    def ok(s, q):
        k = q[0]
        if k == 'low': return any(p[0] == 'low' and idx(p[1]) <= idx(q[1]) and p[2] >= q[2] for p in s.l)
        if k in ('up', 'sup'): return any(p[0] == k and idx(p[1]) <= idx(q[1]) and idx(p[2]) >= idx(q[2]) and p[3] <= q[3] for p in s.l)
        if k == 'lobe': return s.ok(('low', q[2], q[1]))
        if k == 'cone': _, sd, e, u, v, th = q; return idx(e) + idx(v) <= NC and any(p[0] == 'sup' and idx(p[1]) <= NC - idx(e) - idx(v) and idx(p[2]) == NC and arb(float(th)) * (rat(e) + rat(v) - rat(u) + arb(float(p[3])) / 2) <= rat(e) for p in s.l)
        return False

    def all(s, Q): return [q for q in Q if not s.ok(q)]

    def add(s, cl, v):
        """cl=(kind,u,w,c) with  c*kind[u,w] >= v ; strong form of the conclusion (see the note, lemma on break points)"""
        k, u, w, c = cl; assert k in ('mu', 'sb')
        if k == 'mu' and c == 1. and u == 0: s.l.append(('low', w, v))
        elif c == -1.: s.l.append(('up' if k == 'mu' else 'sup', u, w, -v))


class FailC(Exception): pass


def need(c, *a):
    if not c: raise FailC(a)


stats = []


def rec(kind, v, val, **k): stats.append(dict(kind=kind, v=v, val=val, slack=v - val, **k))


def fullarc(a, b): return b - a + 2 * PADF >= 2 * PIF


def apr(T): return [a[0] for a in T.ap], [a[1] for a in T.ap]


# ---------------------------------------------------------------------------------------------- trees
def old(f):
    d = dataio.load(f); T = Tab.get(d['xis']); K = T.K; NL, NH = apr(T); cor = d['corner']; root = [[-PIF] * K, [PIF] * K]
    if 'meta' in d: iq, claims, nodes = d['meta']['ineqs'], d['meta']['claims'], d['r']['nodes']; cl = {k: ((w if w[0] in ('mu', 'sb') else ('mu',) + tuple(w)), v) for k, (w, v) in claims.items()}
    elif 'dl' in d: iq = []; nodes = d['nodes']; g = lambda z: round(z * 4000) / 4000; cl = dict(left=(('mu', 0, d['dl'], 1.), d['A0']), right=(('mu', g(1 - d['dl']), 1, 1.), d['A0'])); root[1][0] = 0.
    else:
        a = d['args']; A, dl, A2, dl2 = map(float, a[3:7]); nodes = d['r']['nodes']; iq = [('low', dl, A)]
        for hw in (.2, .1):
            c = 1.0
            while c - hw >= dl - 1e-9: iq.append(('lobe', A, dl, hw, round(c * 4000) / 4000)); c -= .05
        if len(a) > 9: iq.append(('up', 0, dl, float(a[9])))
        cl = {'ok': (('mu', 0, dl2, 1.), A2)}
    hyp = [q for q in iq if q[0] != 'lobe']; bad = Know(hyp).all(iq); need(not bad, 'lobe not implied', bad)
    need(list(nodes[0]['lo']) == root[0] and list(nodes[0]['hi']) == root[1], 'root', nodes[0])
    stack = [0]; cnt = {}; seen = set()
    while stack:
        i = stack.pop(); n = nodes[i]; need(i not in seen, 'loop'); seen.add(i); kd = n['kind']; lo, hi = [float(t) for t in n['lo']], [float(t) for t in n['hi']]
        if kd == 'split':
            j, ed, ch = n['j'], [float(t) for t in n['ed']], n['ch']; need(ed[0] <= lo[j] and ed[-1] >= hi[j] and len(ch) == len(ed) - 1 and all(a < b for a, b in zip(ed, ed[1:])), 'split', i)
            for q, c in enumerate(ch):
                m = nodes[c]; need(all(m['lo'][t] <= (ed[q] if t == j else lo[t]) and m['hi'][t] >= (ed[q + 1] if t == j else hi[t]) for t in range(K)), 'child', c); stack.append(c)
            continue
        if kd == 'inf': v = down(bound(T, lo, hi, NL, NH, cor, iq, n['mult'], None) - Smax); need(v > 0, f, 'inf', i, v); rec('inf', v, 0., file=f, node=i)
        else: ob, val = cl[kd]; v = down(bound(T, lo, hi, NL, NH, cor, iq, n['mult'], ob)); need(v >= val, f, kd, i, v, val); rec(kd, v, val, file=f, node=i)
        cnt[kd] = cnt.get(kd, 0) + 1
    print(f, 'K', K, 'nodes', len(seen), 'leaves', cnt, 'HYP', hyp, 'lobes', len(iq) - len(hyp), 'CONCLUSION', {k: v for k, v in cl.items() if k in cnt}, 'min margins', {k: min(s['slack'] for s in stats if s['kind'] == k) for k in cnt}, 'OK', flush=True)


HYP = [('low', .1, .58), ('low', .08, .55), ('up', 0, .1, .655), ('up', .1, .16, .06)]


def engine():
    d = dataio.load(SRC + 'run1.npz'); T = Tab.get(d['xis']); K = T.K; NL, NH = apr(T); cor = d['corner']; know = Know(HYP); nodes = {0: ([-PIF] * K, [PIF] * K)}; alive = {0}
    for n, e in enumerate(d['log']):
        if e[0] == 'hyp0': need(not know.all(e[1]), 'hyp0')
        elif e[0] == 'split':
            _, i, j, ed, ch = e; ed = [float(t) for t in ed]; lo, hi = nodes[i]; need(i in alive and ed[0] == lo[j] and ed[-1] == hi[j] and len(ch) == len(ed) - 1 and all(a < b for a, b in zip(ed, ed[1:])), 'split', i)
            for q, c in enumerate(ch): l, u = list(lo), list(hi); l[j] = ed[q]; u[j] = ed[q + 1]; need(c not in nodes, 'dup'); nodes[c] = (l, u); alive.add(c)
            alive.discard(i)
        elif e[0] == 'inf':
            _, i, iq, mt = e; need(i in alive and not know.all(iq), 'inf hyp', i); v = down(bound(T, *nodes[i], NL, NH, cor, iq, mt, None) - Smax); need(v > 0, 'inf', i, v); rec('inf', v, 0., file='run1', ev=n); alive.discard(i)
        elif e[0] == 'claim':
            _, cl, val, iq, mt = e; need(not know.all(iq) and set(mt) == alive, 'claim hyp', cl)
            for i in alive: v = down(bound(T, *nodes[i], NL, NH, cor, iq, mt[i], cl)); need(v >= val, 'claim', cl, i, v, val); rec('claim', v, float(val), file='run1', ev=n, node=i)
            know.add(cl, float(val)); print('claim', cl, val, 'nodes', len(alive), flush=True)
        else: raise FailC(e[0])
    for i in alive: need(all(float(a) == float(b) for z in (0, 1) for a, b in zip(nodes[i][z], d['nodes'][i][z])), 'node table differs', i)
    dataio.save(dict(know=know.l, alive=[nodes[i] for i in sorted(alive)], xis=[float(x) for x in d['xis']], stats=stats), OUT + 'st_engine.npz'); summary('engine alive %d' % len(alive))


# ---------------------------------------------------------------------------------------------- box contraction
class St:
    pass


def intersect(arc, t, A):
    """hull of {phi in arc (+-PAD): |phi-t|<=A mod 2 pi}; arc None = full circle; returns float arc, or 'empty' (only if certainly empty), or arc itself"""
    if A >= PI: return arc
    if arc is None: return (down(t - A), up(t + A))
    a0, a1 = arc; L = []; k0 = round((((a0 + a1) / 2) - float(t)) / (2 * PIF))
    for k in range(k0 - 2, k0 + 3):
        l, h = down(t + 2 * k * PI - A), up(t + 2 * k * PI + A)
        if h < a0 - 1e-11 or l > a1 + 1e-11: continue
        L.append((max(a0, l), min(a1, h)))
    if not L: return 'empty'
    return min(q[0] for q in L), max(q[1] for q in L)


def piece(log, corner, st, name):
    """st: initial state (superset of the competitors under consideration).  Returns the final state or None (no competitor left)"""
    out = dict(tight=0., union_phase=0., union_N=0., certs=0, empties=[]); T = Tab.get(st.xis)
    for n, e in enumerate(log[1:], 1):
        if e[0] == 'grow':
            xi = [float(x) for x in e[1]]; need(xi[:T.K] == T.xf, 'grow'); k0 = T.K; T = Tab.get(xi); st.xis = xi; k = T.K - k0; st.arc += [None] * k; st.Nlo += [a[0] for a in T.ap[k0:]]; st.Nhi += [a[1] for a in T.ap[k0:]]; continue
        if e[0] == 'empty': print(name, 'log says EMPTY but the box deduced here is not empty', flush=True); raise FailC(name, 'empty', n)
        lo = [-PIF if a is None else a[0] for a in st.arc]; hi = [PIF if a is None else a[1] for a in st.arc]; iq = e[1]; need(not st.know.all(iq), 'hyp', n, st.know.all(iq))
        if e[0] == 'dead':
            v = down(bound(T, lo, hi, st.Nlo, st.Nhi, corner, iq, e[3], None) - Smax); need(v > 0, 'dead', v); rec('dead', v, 0., file=name, ev=n); print(name, 'DEAD margin', v, out, flush=True); return None
        need(e[0] == 'step', e[0]); _, iq, certs, nlo, nhi, nNlo, nNhi, base = e; arc = list(st.arc); NL, NH = list(st.Nlo), list(st.Nhi); know = Know(st.know.l); empty = None; touched = set()
        for m, (cl, val, mt) in enumerate(certs):
            b = bound(T, lo, hi, st.Nlo, st.Nhi, corner, iq, mt, cl); v = down(b); val = float(val); rec(cl[0], v, val, file=name, ev=n, cert=m); out['certs'] += 1; w = v          # w: the bound proved here
            if cl[0] == 'N':
                j = T.xf.index(float(cl[1])); need(cl[2] in (1., -1.), 'N')
                if cl[2] == 1.: NL[j] = max(NL[j], down(T.k[j] + b))
                else: NH[j] = min(NH[j], up(T.k[j] - b))
                if NL[j] > NH[j]: empty = ('N', j, NL[j] - NH[j])
            elif cl[0] == 'tr':
                j = T.xf.index(float(cl[1])); p, q = arb(float(cl[2])), arb(float(cl[3])); rho = (p * p + q * q).sqrt(); t = arb.atan2(q, p); bl = arb(v)                      # bl <= rho |c| cos(arg c-t)
                if v > 0: x = arb(down(bl / (rho * arb(st.Nhi[j]).sqrt())))
                else:
                    if st.Nlo[j] <= 0: continue
                    x = arb(down(bl / (rho * arb(st.Nlo[j]).sqrt())))
                if x > 1: empty = ('tr>1', j, float(x)); continue
                if x <= -1: continue
                a = intersect(arc[j], t, x.acos()); touched.add(j)
                if a == 'empty': empty = ('phase', j, cl, arc[j], float(t), float(x.acos())); arc[j] = arc[j]; break
                arc[j] = a
                if a[1] - a[0] < -1e-11: empty = ('phase', j, a[1] - a[0])
            elif cl[0] in ('mu', 'sb'): know.add(cl, min(w, val))
            else: raise FailC(cl)
        if empty is not None: print(name, 'EMPTY at step', n, 'of', len(log) - 1, empty, 'next event', [z[0] for z in log[n + 1:n + 2]], out, flush=True); return None
        # new state = union of the deduced box and of the box of the log
        for j in range(T.K):
            a, b = float(nlo[j]), float(nhi[j])
            if fullarc(a, b): arc[j] = None if arc[j] is None else arc[j]; continue             # the log claims nothing: keep what is known here
            if arc[j] is None: need(False, 'the log has an arc that is not deduced', n, j, a, b)
            L, H = arc[j]; k = round(((a + b) - (L + H)) / (4 * PIF))
            if k: L, H = down(arb(L) + 2 * k * PI), up(arb(H) + 2 * k * PI)
            out['union_phase'] = max(out['union_phase'], a - L, H - b); arc[j] = (min(a, L), max(b, H))
        for j in range(T.K): a, b = float(nNlo[j]), float(nNhi[j]); out['union_N'] = max(out['union_N'], a - NL[j], NH[j] - b); NL[j] = min(a, NL[j]); NH[j] = max(b, NH[j])
        bad = know.all(base); need(not bad, 'base not implied', n, bad); st.arc, st.Nlo, st.Nhi, st.know = arc, NL, NH, know
    print(name, 'SURVIVES', out, flush=True); return st


def dump(st): return None if st is None else dict(xis=st.xis, arc=st.arc, Nlo=st.Nlo, Nhi=st.Nhi, know=st.know.l)


def loadst(d):
    if d is None: return None
    s = St(); s.xis, s.arc, s.Nlo, s.Nhi, s.know = list(d['xis']), list(d['arc']), list(d['Nlo']), list(d['Nhi']), Know(d['know']); return s


def union_arc(a, b, c, d):
    """[a,b] union (shifted) [c,d], and by how much [c,d] sticks out"""
    k = round(((a + b) - (c + d)) / (4 * PIF)); best = None
    for m in (k - 1, k, k + 1):
        L, H = (c, d) if m == 0 else (down(arb(c) + 2 * m * PI), up(arb(d) + 2 * m * PI)); s = max(a - L, H - b, 0.)
        if best is None or s < best[0]: best = (s, min(a, L), max(b, H))
    return best


def root():
    e = dataio.load(OUT + 'st_engine.npz'); r = dataio.load(SRC + 'chain_root.npz'); R = r['log'][0]; need(R[0] == 'root' and [float(x) for x in R[1]] == e['xis'], 'xis'); T = Tab.get(e['xis']); st = St(); st.xis = e['xis']; know = Know(e['know']); need(not know.all(R[6]), 'root base'); st.know = know
    st.arc = []; out = 0.
    for j in range(T.K):
        a, b = float(R[2][j]), float(R[3][j])
        if fullarc(a, b): st.arc.append(None); continue
        for lo, hi in e['alive']: s, a, b = union_arc(a, b, lo[j], hi[j]); out = max(out, s)
        st.arc.append((a, b))
    st.Nlo = [min(a[0], float(z)) for a, z in zip(T.ap, R[4])]; st.Nhi = [max(a[1], float(z)) for a, z in zip(T.ap, R[5])]
    print('root: largest protrusion of an alive box out of the root box', out, 'N ranges', max(float(z) - a[0] for a, z in zip(T.ap, R[4])), max(a[1] - float(z) for a, z in zip(T.ap, R[5])), 'full arcs', [j for j in range(T.K) if st.arc[j] is None], flush=True)
    s = piece(r['log'], r['corner'], st, 'root'); dataio.save(dict(st=dump(s), stats=stats), OUT + 'st_root.npz'); summary('root')


J0 = 14


def do_piece(q):
    S = loadst(dataio.load(OUT + 'st_root.npz')['st']); f = SRC + f'chain_16_{q}.npz'; raw = open(f, 'rb').read(); p = dataio.load(f); R = p['log'][0]; n = p['n']; ed = [float(t) for t in p['ed']]; need(p['q'] == q and n == 16 and len(ed) == 17 and [float(x) for x in R[1]] == S.xis, 'head')
    need(all(a < b for a, b in zip(ed, ed[1:])), 'ed'); need(not S.know.all(R[6]), 'piece base'); st = loadst(dump(S)); pr = 0.
    for j in range(len(S.xis)):
        a, b = float(R[2][j]), float(R[3][j])
        if S.arc[j] is None or fullarc(a, b): need(S.arc[j] is None or j != J0, 'J'); st.arc[j] = None if fullarc(a, b) else S.arc[j]; need(S.arc[j] is not None or fullarc(a, b), 'arc', j); continue
        if j == J0: need(a == ed[q] and b == ed[q + 1], 'edges'); a = min(ed[0], S.arc[j][0]) if q == 0 else a; b = max(ed[-1], S.arc[j][1]) if q == n - 1 else b; st.arc[j] = (a, b)
        else: s, a, b = union_arc(a, b, *S.arc[j]); pr = max(pr, s); st.arc[j] = (a, b)
    st.Nlo = [min(a, float(z)) for a, z in zip(S.Nlo, R[4])]; st.Nhi = [max(a, float(z)) for a, z in zip(S.Nhi, R[5])]; print('piece', q, 'events', len(p['log']), 'protrusion of the root state', pr, flush=True)
    s = piece(p['log'], p['corner'], st, f'piece{q}'); dataio.save(dict(st=dump(s), stats=stats, ed=ed, sha=hashlib.sha256(raw).hexdigest()), OUT + f'st_piece_{q}.npz'); summary('piece %d' % q); stats.clear()


def final(q):
    d = dataio.load(OUT + f'st_piece_{q}.npz'); s = loadst(d['st']); need(s is not None, 'dead piece'); f = SRC + f'final_16_{q}.npz'; raw = open(f, 'rb').read(); p = dataio.load(f); T = Tab.get(s.xis); need(p['q'] == q, 'q'); res = {}
    lo = [-PIF if a is None else a[0] for a in s.arc]; hi = [PIF if a is None else a[1] for a in s.arc]
    for cl, val, mt, iq in p['claims']:
        need(not s.know.all(iq), 'hyp', cl); v = down(bound(T, lo, hi, s.Nlo, s.Nhi, p['corner'], iq, mt, cl)); rec('final:' + cl[0], v, float(val), file=f'final{q}', cl=cl); res[cl] = min(v, float(val))
    dataio.save(dict(res=res, stats=stats, sha=hashlib.sha256(raw).hexdigest()), OUT + f'st_final_{q}.npz'); summary('final %d' % q); stats.clear()


t0 = time.time()


def summary(name):
    by = {}
    for s in stats: by.setdefault(s['kind'], []).append(s['slack'])
    print(name, {k: (len(v), 'min slack %.3g' % min(v), 'below -1e-9: %d' % sum(x < -1e-9 for x in v)) for k, v in by.items()}, 'time %.0f' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    c = sys.argv[1]
    if c == 'old':
        for f in sys.argv[2:]: old(f); stats.clear()
    if c == 'engine': engine()
    if c == 'root': root()
    if c == 'piece':
        for q in sys.argv[2].split(','): do_piece(int(q))
    if c == 'final':
        for q in sys.argv[2].split(','): final(int(q))
