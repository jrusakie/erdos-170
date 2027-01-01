# Erdos Problem 170, certificate package.  Piece l1audit: Appendix C (replay in ball arithmetic); verify.py group(s): localization.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""deep.py (tag l1audit): ball arithmetic replay of the refinement files of code/l1fin/gen.py (dict parent,cut,log,corner,..) on top of the states st_piece_q.npz computed by replay.py
  deep.py run OUTDIR FILE ...         replays the files (parents first); state of the parent: OUTDIR/st_<parent>.npz or data/l1audit/st_piece_q.npz for chain_16_q.npz
  deep.py tree OUTDIR GDIR            checks that the replayed files are a complete partition tree below the surviving pieces 0..5; prints the leaves
  deep.py final OUTDIR FINDIR ...     final claims of the leaves (dict claims,corner), hypotheses and boxes from OUTDIR"""
import sys, os
sys.path.insert(0, 'code/l1audit'); import replay; from replay import *
base = lambda f: os.path.basename(f)[:-4]


def parent_state(out, par):
    b = base(par)
    f = f'data/l1audit/st_piece_{int(b.split("_")[-1])}.npz' if b.startswith('chain_16_') else f'{out}/st_{b}.npz'
    return loadst(dataio.load(f)['st'])


def run(out, f):
    raw = open(f, 'rb').read(); d = dataio.load(f); st = parent_state(out, d['parent']); need(st is not None, 'parent is dead', f); cut = d['cut']; name = base(f)
    if cut is not None:
        j, ed, i = int(cut[0]), [float(t) for t in cut[1]], int(cut[2]); m = len(ed) - 1; need(0 <= i < m and all(a < b for a, b in zip(ed, ed[1:])) and st.arc[j] is not None and ed[-1] - ed[0] < 2 * PIF, 'cut'); L, H = st.arc[j]; k = round(((ed[0] + ed[-1]) - (L + H)) / (4 * PIF))
        if k: L, H = down(arb(L) + 2 * k * PI), up(arb(H) + 2 * k * PI)
        print(name, 'cut of coordinate', j, 'part', i, 'of', m, ' parent arc sticks out of the edges by', max(ed[0] - L, H - ed[-1], 0.), flush=True); st.arc[j] = (min(ed[0], L) if i == 0 else ed[i], max(ed[-1], H) if i == m - 1 else ed[i + 1])
    s = piece([('root',)] + list(d['log']), d['corner'], st, name); os.makedirs(out, exist_ok=True)
    dataio.save(dict(st=dump(s), stats=list(stats), parent=base(d['parent']), cut=None if cut is None else (int(cut[0]), tuple(float(t) for t in cut[1]), int(cut[2])), sha=hashlib.sha256(raw).hexdigest()), f'{out}/st_{name}.npz'); summary(name); stats.clear()


def tree(out, gdir):
    F = {f[3:-4]: dataio.load(f'{out}/{f}') for f in sorted(os.listdir(out)) if f.startswith('st_') and f.endswith('.npz')}; leaves = []; todo = [f'chain_16_{q}' for q in range(6)]
    if gdir: need(all(hashlib.sha256(open(f'{gdir}/{n}.npz', 'rb').read()).hexdigest() == F[n]['sha'] for n in F), 'files changed since the replay')
    while todo:
        k = todo.pop(0); st = F[k]['st'] if k in F else dataio.load(f'data/l1audit/st_piece_{int(k.split("_")[-1])}.npz')['st']
        if st is None: continue
        ch = [n for n in F if F[n]['parent'] == k]
        if not ch: leaves.append(k); continue
        if len(ch) > 1 or F[ch[0]]['cut'] is not None: C = [F[n]['cut'] for n in ch]; need(all(c is not None and c[:2] == C[0][:2] for c in C) and sorted(c[2] for c in C) == list(range(len(C[0][1]) - 1)), 'incomplete partition below', k, C)
        todo += ch
    print('surviving leaves', leaves, 'dead', [n for n in F if F[n]['st'] is None]); return leaves


if __name__ == '__main__':
    if sys.argv[1] == 'run':
        for f in sys.argv[3:]: run(sys.argv[2], f)
    if sys.argv[1] == 'tree': tree(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else None)
    if sys.argv[1] == 'final':
        out, fin = sys.argv[2:4]
        for n in (sys.argv[4:] or tree(out, None)):
            s = parent_state(out, n + '.npz'); T = Tab.get(s.xis); p = dataio.load(f'{fin}/{n}.npz'); lo = [-PIF if a is None else a[0] for a in s.arc]; hi = [PIF if a is None else a[1] for a in s.arc]; res = {}
            for cl, val, mt, iq in p['claims']: need(not s.know.all(iq), 'hyp', cl); v = down(bound(T, lo, hi, s.Nlo, s.Nhi, p['corner'], iq, mt, cl)); rec('final:' + cl[0], v, float(val), file=n, cl=cl); res[cl] = min(v, float(val))
            dataio.save(dict(res=res, stats=list(stats)), f'{out}/fin_{n}.npz'); summary('final ' + n); stats.clear()
