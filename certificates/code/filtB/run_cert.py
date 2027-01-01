# Erdos Problem 170, certificate package.  Piece filtB: Section 6 and Appendix E; verify.py group(s): kernels-mixture.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""filtB/run_cert.py -- run code/filtB/cert.py on the list of two-component kernels (indices i0..i1-1); results APPENDED to data/filtB/cert_all.jsonl
(or to the file named by a third argument): the driver deletes the file first.
Shape i: c_i (even integers, ratio ~1.2), used for V in [V_{i+1}, V_i], V_i = theta (.055/c_i)^2, so lam in [.22/c_{i+1}, .22/c_i];
eta_i = 5 c_i^{-1.5} except eta_0 = .01 (c=100), eta_1 = .0055 (c=120)."""
import sys, json, math
sys.path.insert(0, 'code/filtB')
import cert
CS = [100, 120]
while CS[-1] < 60000: CS.append(2 * int(round(CS[-1] * 1.2 / 2)))
def eta_of(i, c): return {0: 1e-2, 1: 5.5e-3}.get(i, 5 * cert.rb.nearest('eta', c))
if __name__ == '__main__':
    i0, i1 = int(sys.argv[1]), int(sys.argv[2]); out = sys.argv[3] if len(sys.argv) > 3 else 'data/filtB/cert_all.jsonl'
    for i in range(i0, i1):
        c = CS[i]; cn = CS[i + 1]; eta = eta_of(i, c)
        h1 = 0.125; h2 = 0.125 if c <= 300 else 0.5
        a = cert.arb(11) / (50 * cn)
        b = cert.arb(11) / (50 * c)
        r = cert.certify(float(c), eta, cert.rb.lower(a), cert.rb.upper(b), h1, h2)
        r['i'] = i; r['c_next'] = cn
        with open(out, 'a') as fo: fo.write(json.dumps(r) + '\n')
