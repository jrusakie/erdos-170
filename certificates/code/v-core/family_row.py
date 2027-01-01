# Erdos Problem 170, certificate package.  Piece v-core: Section 8 and Appendix G; verify.py group(s): cluster.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""v-core/family_row.py -- the cluster budget for V in (0, 7.184375e-12] with the constants of the uniform kernel theorem (every kernel parameter >= 20000):
p2 <= 11.544913, E S^4/V <= 3.8e-5, leakage <= 7.46e-6 V, sum eta_i |M_i|_1^2 <= 1.1158 (the driver checks that these four decimals dominate data/asym/interface.json).
Uses run_asym of code/core/assemble.py (ball arithmetic) on data/core/{onevar,coupling}.json.  Output: data/v-core/family_row.json."""
import sys, os, json
sys.path.insert(0, 'code/core')
import assemble
from flint import arb
q = assemble.qd; VHI = assemble.TH * (assemble.fmpq(55, 1000) / 20000) ** 2
r = assemble.run_asym(q('11.544913'), q('3.8e-5'), q('7.46e-6'), q('1.1158'), vhi=VHI, label=' (uniform kernel theorem)')
os.makedirs('data/v-core', exist_ok=True); json.dump(dict(vhi_exact=str(VHI), used=dict(p2='11.544913', s4='3.8e-5', leak='7.46e-6', M1sq='1.1158'), row=r), open('data/v-core/family_row.json', 'w'), indent=1, default=str)
print('(0, %.7g]: beta_core >= %.6f  (main %.4f LS0 %.4f leak %.2e ell %.1e alpha %.1e) binding %s' % (r['vhi'], r['beta_core'], r['main/V'], r['LS0/V'], r['leak/V'], r['ell/V'], r['alpha/V'], r['binding']))
