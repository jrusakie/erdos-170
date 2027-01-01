# Erdos Problem 170, certificate package.  Piece fix3g: Section 9 and Appendix H; verify.py group(s): gap-excess-large.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""fix3g/rungrid.py -- runs perdelta.run (with Gram data) on the rational delta grid of one shape (assemble.delta_grid,
ratio <= 1.05), output data/fix3g/pd_<shape>_<10^6 delta>.json.  VERSION 3 marks the files computed with the budget box (SUMMAX = .6328125).
Usage: python3 code/fix3g/rungrid.py <shape> [first_index] [last_index]      (files already present with the current VERSION are skipped)"""
import sys, os, json, time
sys.path.insert(0, 'code/e2run/g')
from filters import *
from assemble import delta_grid
DAT = 'data/fix3g/'
import perdelta as PD                       # (ycert, star-imported through filters, also defines a function called run)
VERSION = 3                                  # gapL: 2 (box with .632812); fix3g: 3 (box with .6328125)

if __name__ == '__main__':
    nm = sys.argv[1]; S = Shape(nm, verbose=False); G = delta_grid(S)
    i0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0; i1 = int(sys.argv[3]) if len(sys.argv) > 3 else len(G) - 1
    R = RefObjects(verbose=False); t0 = time.time()
    for i in range(i0, i1 + 1):
        dl = G[i]; key = int(dl * 10 ** 6); assert fmpq(key, 10 ** 6) == dl
        out = DAT + 'pd_%s_%d.json' % (nm, key)
        if os.path.exists(out):
            try:
                d = json.load(open(out))
                if d.get('version') == VERSION and 'gramx' in d: print('skip', out, flush=True); continue
            except Exception: pass
        res, sc = PD.run(R, S, dl, out=None, verbose=True, do_gram=True); res['version'] = VERSION
        json.dump(res, open(out, 'w')); print('%s %d/%d dl=%s done (%.0f s, total %.0f s)' % (nm, i, len(G) - 1, dl, res['time'], time.time() - t0), flush=True)
