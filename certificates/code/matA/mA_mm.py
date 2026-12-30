# Erdos Problem 170, certificate package.  Piece matA: Section 7 and Appendix F; verify.py group(s): coercivity.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""matA/mA_mm.py -- the matrix product used by mA_Ks.py and mA_cert.py.  Default: the BLAS library of NumPy.  With MATA_PRODUCTS=loops: three plain loops in
the order of the definition (numba without fastmath: no reordering of the sums), so that the a-priori bound gamma_n |A||B| holds without any assumption on a BLAS library."""
import os
import numpy as np
LOOPS = os.environ.get('MATA_PRODUCTS', 'blas') == 'loops'; SUFFIX = '_loops' if LOOPS else ''
if LOOPS:
    import numba

    @numba.njit
    def _mm(A, BT):
        n, m, p = A.shape[0], BT.shape[0], A.shape[1]; C = np.zeros((n, m))
        for i in range(n):
            for j in range(m):
                s = 0.0
                for k in range(p): s += A[i, k] * BT[j, k]
                C[i, j] = s
        return C

    def mm(A, B): return _mm(np.ascontiguousarray(A, dtype=np.float64), np.ascontiguousarray(B.T, dtype=np.float64))
else:
    def mm(A, B): return A @ B
