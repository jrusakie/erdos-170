# Certificates

One entry for every certificate box of the paper, with the label of the box in the LaTeX source. `cert:digits` (Section 11) belongs to the separate program `constant.py` in the root directory.

The time and memory figures below are historical observations for the respective groups. Read the actual resource records for this edition in the verification output.

All commands are run from the root directory of the package. `python3 verify.py validate --only GROUP` runs the steps of the group in a disposable copy and compares the results with `claims.json` in exact rational arithmetic; add `--full` to recompute everything, `-v` to see every comparison. A group passes only if every step ends without error and every comparison holds.

**Common assumptions.** Ball arithmetic: correctness of FLINT/Arb and of python-flint. Exact arithmetic: correctness of Python integers and of FLINT rationals. Binary64: IEEE 754 arithmetic with rounding to nearest, no flush-to-zero of results in the normal range, and a compiler without "fast-math" transformations (this is assumed of the wheels pinned in `requirements.txt`; the numba functions of the package are compiled without `fastmath`). No certificate needs bitwise reproducible binary64 results: every binary64 result carries an a-priori or a-posteriori error bound that holds for each admissible order of operations.

**How a stored number is compared.** Balls are read as rational intervals; exact dyadic numbers and fractions exactly; a binary64 number in a JSON file is moved two units in the last place in the unfavourable direction first, because some programs store the nearest double of a ball. See the head of `driver/check.py`.

**Time and memory** are wall-clock seconds and peak resident memory of the listed steps, one thread each, on an Apple silicon Mac that was also used for other work. See [the run record](../REPRODUCIBILITY.md) for the runs.

## Group `reference`

Command: `python3 verify.py validate --full --only reference` (19 steps, about 1089 s, peak 1180 MB); `--quick` runs 8 of them (about 39 s). Claims compared: 96.

Negative control: `data/refaudit/approx.json`, one coefficient of the approximant of h_* changed by 1e-20. The altered copy (with its hash updated) must fail at `reference.digits`.

### Residuals and norms of the approximation (`cert:reference-residuals`)

* **Inequality.** The 20 upper bounds of Table `tab:reference-data` (for example eps_1 <= 2.2248e-44, eps_3 <= 9.3499e-34, eps_4 <= 2.6261e-43, eps_5 <= 3.2696e-46), and nu >= 2.301765075817, p(b) >= 5.282904404, w >= 0.1619284 on [b, 1], h' >= 0 on [b, 1], for the approximation.
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits. The approximation is a triple of piecewise polynomials with rational break points and exact decimal coefficients; correlations are computed exactly piece by piece (integration by parts); sup norms by the l1 norm of Chebyshev coefficients or by certified ranges. No quadrature, no sampling, no binary64 operation is trusted.
* **Success.** `criterion.log` prints the bounds; the driver compares them with the 23 claims `reference.data-*`.
* **Used in.** thm:reference-criterion, prop:reference-transfer.
* **Steps.** `ref.resid`, `ref.criterion`; 3.9 s, peak 198 MB.

### Inverse operators (`cert:reference-norms`)

* **Inequality.** R <= 6.51373 and R^T <= 4.44929 for d = 1e-6; R <= 7.72599 and R^T <= 4.98339 for d = 1e-4. Second program (n = 600, own discretisation): norm of (a + S_h^T)^-1 <= 4.3703.
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** The 400 by 400 trial inverse has entries on the grid of step 2^(-80). Each proposed entry must be inside an unambiguous rounding cell. The explicit product test encloses the defect in ball arithmetic at 96 bits and requires a norm below 0.01.
* **Success.** `opnorm.log` gives the matrix norm estimates. `criterion.json` gives the inverse bounds on the two windows. `opnorm2.log` gives the separate 600-cell estimate.
* **Used in.** thm:reference-criterion, lem:auxiliary-Y.
* **Steps.** `ref.opnorm`, `ref.criterion`, `ref2.opnorm2`; 14 s, peak 285 MB.

### The criterion for two windows (`cert:reference-criterion`)

* **Inequality.** Conditions (C1)-(C6) of Theorem `thm:reference-criterion` for d = 1e-6 and d = 1e-4, the constants of Table `tab:reference-criterion`, and the errors E_a <= 8.48e-34, E_b <= 1.47e-33, E_h <= 4.48e-33, E_w <= 9.42e-32, E_m <= 3.03e-43. With the exact value of the approximate mass: |m_* - 1.5610178211032992034381358678503554035819193| < 3.2e-43.
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits. Two programs: `certify.py` and `criterion.py` (the formulas exactly as printed in the paper). Radii are found by iteration and then checked. An `assert` stops the program when a condition fails.
* **Success.** "(C1)-(C6) hold" for both windows and the printed bounds. `negcontrol.log`: changing a by 1e-12 raises E_m to 1.9e-11, -p instead of p is rejected.
* **Used in.** thm:reference.
* **Steps.** `ref.certify`, `ref.criterion`, `ref.negcontrol`, `ref.table`; 40 s, peak 269 MB.

### The explicit window (`cert:reference-window`)

* **Inequality.** sup over [0, 1] of |f^0 - h~| <= 4.4e-4 for the comparison function f^0 of the theorem, and 4 R (1 - b + d)(1 + P/p_0) 0.018 <= 0.9405 for d = 1e-4.
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits, on 960 cells (value at the centre plus half-width times a bound of the derivative).
* **Success.** `window.log`: 4.39971e-4; `criterion.json`: 0.940443. Cross-check, separate from the proof: `cover.py` follows the solution on 537 overlapping windows with b in [0.0880, 0.1925] and finds no other solution.
* **Used in.** thm:reference (i), (iv).
* **Steps.** `ref.window`, `ref.criterion`, `ref.cover0`, `ref.cover1`; 910 s, peak 513 MB.

### Values, derivatives and ranges of the reference functions (`cert:reference-table`)

* **Inequality.** The entries of Tables `tab:reference-transfer` and `tab:reference-values`; in particular sigma(0+) >= 0.2582, sigma(t) >= 1.6123 (b - t), w(b) >= 0.16192, 1 - U(x) >= 3.9537 x^2 on (0, b).
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits; ranges by bisection until the derivative has a certified sign. The transfer constants are stored rounded upwards.
* **Success.** `table.json` holds the enclosures. The Fourier and mode programs are controls of the picture and are not used in the proof.
* **Used in.** prop:feasible, app:auxiliary, sec:cluster, sec:gapexcess.
* **Steps.** `ref.table`, `ref.facts`, `ref.test_facts`, `ref.sanity`, `ref.make_ref`, `ref.modes`, `ref.extra`, `ref.fourier_decay`, `ref.fourier_sign`, `ref.fourier_C`; 142 s, peak 1180 MB.

## Group `auxiliary`

Command: `python3 verify.py validate --full --only auxiliary` (4 steps, about 22 s, peak 198 MB); `--quick` runs 4 of them (about 22 s). Claims compared: 19.

Negative control: `data/ref2/Ytilde.json`, one coefficient of the approximant of Y changed by 1e-20. The altered copy (with its hash updated) must fail at `auxiliary.Y-error`.

### Enclosure of Y and zeta (`cert:auxiliary-Y`)

* **Inequality.** Residual <= 2.58e-30; |Y - Y~| <= 4.8e-26, 8.8e-26, 1.5e-25 on [b, 1], [1, 1 + b], [1 + b, 1.2]; |zeta - zeta~| <= 2.9e-25, first derivative 7.7e-25, second derivative 5.0e-24; |Y' - Y~'| <= 1.3e-24.
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference), `data/ref2/Ytilde.json` (rational coefficients of the approximant of Y).
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits, exact convolutions of piecewise polynomials.
* **Success.** `ycert.json`; both formulas for zeta(b) overlap. `negcontrol.log`: a change of one coefficient by 1e-6 raises the residual to more than 6e-7.
* **Used in.** cert:auxiliary-values, cert:identity-P1 and wherever Y or zeta are used.
* **Steps.** `ref2.ycert`, `ref2.negcontrol`; 11 s, peak 198 MB.

### Values of Y, zeta and weighted norms (`cert:auxiliary-values`)

* **Inequality.** The entries of Table `tab:auxiliary-values`; 3.85625688 <= beta_0 <= 3.85625689, |Y| <= 5.8959 on [b, 1.2].
* **Inputs.** As before.
* **Rounding.** As before; squares of polynomials are integrated against Taylor polynomials of the exponential with the remainder added to the radius.
* **Success.** `ycert.json`.
* **Used in.** sec:identity, sec:cluster, app:cluster.
* **Steps.** `ref2.ycert`, `ref2.q1cert`, `ref2.p1cert`, `ref.table` (some of them belong to the group `reference`); 29 s, peak 180 MB.

### Inequality (H1) (`cert:auxiliary-H1`)

* **Inequality.** min over [0, 0.16] of Q_1''(z) - 2.1528 + 22.6 z^2 >= 3.42e-5.
* **Inputs.** As before.
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits; certified monotone pieces of an exact piecewise polynomial; transfer error subtracted.
* **Success.** `q1cert.log`, item (i).
* **Used in.** prop:cluster-main.
* **Steps.** `ref2.q1cert`; 5.4 s, peak 173 MB.

### Inequality (H2) (`cert:auxiliary-H2`)

* **Inequality.** (a) (w(b) beta x^2 (1 + 2.7 x^2) - theta(x))/x^4 >= 0.00635 on [1e-6, 0.11]; (b) fourth-order coefficient <= 0.83121 against 2.7 w(b) beta >= 0.83898.
* **Inputs.** As before.
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits; cells [u, 1.05 u] with a centred form.
* **Success.** `q1cert.log`, items (ii-a), (ii-b).
* **Used in.** prop:cluster-main.
* **Steps.** `ref2.q1cert`; 5.4 s, peak 173 MB.

### Positivity of the multiplier (P1) (`cert:identity-P1`)

* **Inequality.** The minimum in (P1) over [b, 1] is >= 0.01684 at alpha' = -0.0048 and >= 0.10279 at alpha' = 0.0089; W - alpha' Y >= 0.2097 on [1, 1.2]. The function is concave in alpha', so the ends of the interval suffice.
* **Inputs.** As before.
* **Rounding.** Ball arithmetic (Arb through python-flint), 500 bits; bisection of the interval, first subinterval starting left of b.
* **Success.** `p1cert.log`. The programs `lemmaP` repeat the check in floating point on lattices with n = 200 and 400 (control).
* **Used in.** lem:positivity.
* **Steps.** `ref2.p1cert`, `ident.lemmaP200`, `ident.lemmaP400` (some of them belong to the group `identity`); 6.8 s, peak 180 MB.

## Group `localization`

Command: `python3 verify.py validate --full --only localization` (50 steps, about 3488 s, peak 1192 MB); `--quick` runs 7 of them (about 136 s). Claims compared: 11.

Negative control: `data/l1fin/deep80/fin/b1_0_0.npz`, box b1_0_0: the claimed lower bound of mu([0, 0.0025]) raised by 0.01. The altered copy (with its hash updated) must fail at `the step L1.verify3`.

### Localization, binary64 verifier (`cert:localization-chain`)

* **Inequality.** All 57745 dual certificates are valid: every closed node has a lower bound above 2.43677664 - 2, every claimed bound is proved, every hypothesis was proved before it is used; 12 boxes survive.
* **Inputs.** 64 certificate files `data/l1fin/bak_K40/*.npz`, `data/l1fin/deep80/*.npz`, `data/l1fin/deep80/fin/*.npz` (multipliers, cuts, claimed bounds).
* **Rounding.** IEEE binary64, rounding to nearest. Every sum has fewer than 2000 terms; the a-priori error bound 2.3e-13 times the sum of the absolute values is covered by subtracting 1e-12 (1 + sum of absolute values). Any order of summation is allowed, so the bound does not depend on the BLAS library, on SIMD or on fused multiply-add. The tables of cos and sin are checked against 90-bit balls at run time (error <= 1e-13 required). No fast-math.
* **Success.** Last line of `verify3_K80.log`: `ALL CHECKS PASSED`. The program stops at the first certificate that fails. `scan_inputs.log`: 64 files, `VIOLATIONS 0`.
* **Used in.** thm:localization, prop:loc-coverage, prop:data.
* **Steps.** `L1.verify3`, `L1.scan`, `L1.summary`; 99 s, peak 879 MB.

### Localization, ball-arithmetic verifier (`cert:localization-ball`)

* **Inequality.** The same chain with descriptions deduced by a second program: 57562 certificates (stages 0-8: 22711, stage 9: 32019, stage 10: 2832), none rejected, the same 12 boxes.
* **Inputs.** The same 64 files.
* **Rounding.** 80-bit ball arithmetic throughout. No rounding analysis is needed. The program shares no code with the first one.
* **Success.** Every log line shows `below -1e-9: 0`; the driver counts the certificates and compares the surviving boxes. Smallest margins in stages 0-6: 7.36e-6 (node), 8.8e-6 (claim).
* **Used in.** thm:localization; independent of cert:localization-chain, either one suffices.
* **Steps.** `L1.K40.*`, `L1.arb.*`; 3390 s, peak 1192 MB.

## Group `data`

Command: `python3 verify.py validate --full --only data` (3 steps, about 0.6 s, peak 39 MB); `--quick` runs 3 of them (about 0.6 s). Claims compared: 31.

Negative control: `data/l1fin/table_K80.npz`, box b1_0_0: the bounds of the second moment raised by 2 per cent. The altered copy (with its hash updated) must fail at `data.variance`.

### The data (D1)-(D10) (`cert:data`)

* **Inequality.** The 34 bounds of Proposition `prop:data`, among them V <= 1.6220e-5 (< V_0 = 1.63e-5), 0.621922 <= a_1 <= 0.630288, gamma <= 0.004416, a_1 + gamma <= 0.6328125, |e| <= 5.9053e-4, e([0.2, 1]) <= 2.4125e-4, G((0, 0.02)) <= 5.70 V.
* **Inputs.** `data/l1fin/table_K80.npz` (certified values of the final functionals, output of `L1.summary`).
* **Rounding.** Exact rational arithmetic; the stored binary64 values are read as exact rationals.
* **Success.** `data_exact.json` holds the exact rational bounds; the driver compares them with the claims as fractions. The two programs of `vcert` derive gamma and a_1 + gamma again.
* **Used in.** prop:data and through it sec:cluster, sec:gapexcess, sec:assembly.
* **Steps.** `e2run.data`, `vcert.gamma_joint`, `vcert.gamma_cantelli`; 0.6 s, peak 39 MB.

## Group `identity`

Command: `python3 verify.py validate --full --only identity` (8 steps, about 41 s, peak 81 MB); `--quick` runs 8 of them (about 41 s). Claims compared: 1.

Negative control: `code/ident/disc.py`, group KK: coefficient -1/2 replaced by -1/3. The altered copy (with its hash updated) must fail at `identity.exact-25`.

### Exact lattice control of the identity (`cert:identity-lattice`)

* **Inequality.** On finite lattices (n = 25, 50 and others), for random rational data that satisfy the hypotheses, the two sides of the identity of Proposition `prop:identity` (17 groups) are equal as rational numbers.
* **Inputs.** None (random rational data with fixed seeds).
* **Rounding.** Exact rational arithmetic. `run_ident.py` is an additional control in floating point (residual <= 1e-14).
* **Success.** `ALL EXACTLY ZERO: True`, `FAILURES: 0`; the instances with one violated hypothesis have a nonzero residual (-6.340e-6 and -2.538e-5 for the change of Y(1) by 1/1000). `table17.py` was transcribed separately from the printed table; `python3 certificates/code/ident/table17.py paper/sections/05-identity.tex` also checks that its 17 expressions occur verbatim in the text.
* **Used in.** Transcription check for Proposition `prop:identity`. Sections D.1 to D.5 give the algebraic proof, and Section D.9 describes its formalization in Lean.
* **Steps.** `ident.exact25`, `ident.exact50`, `ident.table17`, `ident.run`, `expchk.part1`, `expchk.part2`; 40 s, peak 57 MB.

## Group `coercivity`

Command: `python3 verify.py validate --full --only coercivity` (24 steps, about 160 s, peak 555 MB); `--quick` runs 11 of them (about 54 s). Claims compared: 16.

Negative control: `code/matB/assemble.py`, weight 0.041 replaced by 0.051. The altered copy (with its hash updated) must fail at `coercivity.first-certificate`.

### The integral I_2 (`cert:coercivity-I2`)

* **Inequality.** I_2 <= 0.8827797, 0.8482037, 0.8817065, 0.8471497 at the four vertices (0.621922, -0.004679), (0.621922, 0.006212), (0.630288, -0.004679), (0.630288, 0.006212).
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference), `Ytilde.json`.
* **Rounding.** Ball arithmetic (Arb through python-flint), 300 bits; undecided cells of total length < 1e-18 are estimated by the constant 9 times the weight.
* **Success.** `coupling.json`, entries `I2 corner ...` (the step belongs to the group cluster).
* **Used in.** lem:formreduction, leakage term of the cluster budget.
* **Steps.** `core.coupling` (some of them belong to the group `cluster`); 11 s, peak 186 MB.

### Coercivity, piecewise linear elements, N = 600 (`cert:coercivity-P1`)

* **Inequality.** With the weights (0.041, 1, 0.25): T >= 0.00593, 0.00684, 0.01076, 0.01158 at the four vertices of [0.6219, 0.6303] x [-0.0048, 0.0071].
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** Integrals, suprema, jumps: ball arithmetic, 200 to 300 bits. The matrices of size 1360 are binary64 with entrywise error bounds. Positive definiteness: Cholesky factorisation and matrix products written out as loops (numba, `njit` without `fastmath`, so no reassociation and no contraction), a-priori bound of Demmel type with the shift included. No BLAS or LAPACK result is trusted.
* **Success.** `cert_N600.json`: `certified: true` at the four vertices and the margins. Runs with N = 480 and N = 360 are controls.
* **Used in.** thm:coercivity.
* **Steps.** `matB.yref`, `matB.yrig`, `matB.galrig600`, `matB.galphi600`, `matB.crude600`, `matB.assemble600`; 42 s, peak 555 MB.

### Coercivity, piecewise constant elements, N = 1252 (`cert:coercivity-P0`)

* **Inequality.** The same inequality: T >= 0.00626, 0.00709, 0.01106, 0.01181 at the four vertices.
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference).
* **Rounding.** Entries, norms and jumps: ball arithmetic, 160 bits. Hilbert-Schmidt norm: binary64 intervals widened outwards after each operation. Matrices of size 1416: binary64 with entrywise error bounds. The Cholesky factor L comes from LAPACK and is not trusted: the residual L L^T - M is computed and bounded a posteriori. The products use BLAS (`dgemm`/`dsyrk`); the error bound gamma_n |A||B| holds for every conventional matrix product, in any order of summation, with or without FMA, but not for Strassen-type algorithms. The step `matA.cert_loops` repeats the certificate with three plain loops instead of BLAS (numba without `fastmath`) and gives the same certified values, so the result does not depend on this property of the library. Norms of error matrices are bounded by the larger one of the maximal row sum and the maximal column sum.
* **Success.** `cert_1252_R0.0410_m1.000_0.250.json`: `eps_T` at the four vertices with positive reserve `chol_slack` >= 1.0e-7. A run with N = 1023 is a control.
* **Used in.** thm:coercivity, as a second proof.
* **Steps.** `matA.Y`, `matA.gal`, `matA.rank2`, `matA.hs`, `matA.cert`, `matA.cert_loops`; 76 s, peak 524 MB.

## Group `kernels-legendre`

Command: `python3 verify.py validate --full --only kernels-legendre` (5 steps, about 70 s, peak 154 MB); `--quick` runs 5 of them (about 70 s). Claims compared: 35.

Negative control: `data/main/f9_t0.95_c13.27_e0.0024.npy`, kernel A: last coefficient increased by 0.01. The altered copy (with its hash updated) must fail at `kernels-legendre.A-K1`.

### Positivity and moments of the five Legendre kernels (`cert:kernels-legendre`)

* **Inequality.** For the kernels A, B, C, G43, G80c and all V in the certified ranges: condition (K1); delta <= 0.055; p_2 equal to the printed fractions; E S^4 = C_4 V^2 with C_4 <= 405.68, 542.39, 716.06, 1712.87, 2174.50; P(|S| >= 0.0602) <= 6.40e-4, 1.36e-4, 6.13e-5, 1.07e-6, 1.75e-8.
* **Inputs.** Five polynomials `data/main/f9_*.npy`, `data/filtA/design/*.npy` (binary64 coefficients, read as exact dyadic rationals).
* **Rounding.** Exact rational arithmetic (Bernstein coefficients). No rounding.
* **Success.** `cert_<kernel>.json`: `F1: true`, `delta_ok: true`. The printed coefficient tables of Appendix E are compared with the data by `python3 certificates/tools/coef_table.py paper/sections/E-kernels.tex positivity`, which also runs the certificate on the decimals as printed.
* **Used in.** thm:kernels (K1)-(K3).
* **Steps.** `filtA.*`; 70 s, peak 154 MB.

### Leakage of the Legendre kernels (`cert:kernels-legendre-leakage`)

* **Inequality.** 0.6303 x 0.8833 x leakage / V <= 0.0938, 0.0718, 0.0976, 0.0253, 0.0129 on the ranges used; <= 0.0938, 0.0718, 0.0976, 0.0982, 0.0996 on the certified ranges.
* **Inputs.** The same.
* **Rounding.** Ball arithmetic with max(200, 2 deg + 100) bits on a cover by rectangles; tail by an explicit bound. The quotient is stored in binary64 (nearest); the driver moves it two units in the last place upwards before comparing.
* **Success.** `F4: true` and the list `leak`.
* **Used in.** thm:kernels (K4).
* **Steps.** `filtA.*`; 70 s, peak 154 MB.

## Group `kernels-mixture`

Command: `python3 verify.py validate --full --only kernels-mixture` (3 steps, about 536 s, peak 274 MB); `--quick` runs 2 of them (about 8.2 s). Claims compared: 10.

Negative control: `code/filtB/run_cert.py`, weight of the second component divided by 1000. The altered copy (with its hash updated) must fail at `kernels-mixture.sample-K1`.

### Positivity of the 26 two-component kernels (`cert:kernels-mixture`)

* **Inequality.** The three inequalities `eq:kernels-cells` on all cells of [0, Delta_i] for i = 1, ..., 26. The weights of the second component exceed the least sufficient ones by a factor of at least 233.
* **Inputs.** None (the list of profiles is part of the program).
* **Rounding.** Node values: ball arithmetic (128 bits), rounded to binary64, radii accounted for. Convolutions: `numpy.convolve` (direct sums, no FFT) with the error bound gamma_n times the sum of absolute values plus the radii of the nodes, valid for any order of summation and with or without FMA. Quadrature error: explicit complex bounds.
* **Success.** 33 records in `cert_all.jsonl`, `ok: true`; the 26 profiles with Delta >= 358 cover [358, 41002] without a gap.
* **Used in.** thm:kernels (K1).
* **Steps.** `filtB.cert`, `filtB.sample`; 530 s, peak 274 MB.

### Moments, leakage and norms of the two-component kernels (`cert:kernels-mixture-leakage`)

* **Inequality.** p_2 <= 11.568050, E S^4 <= 1.20e-4 V, P(|S| >= 0.0602) <= 1.18e-6, 0.6303 x 0.8833 x leakage <= 0.0444 V; integral of |M| <= 1.0568760, of |x||M| <= 5.61e-4, of x^2 |M| <= 2.89e-6.
* **Inputs.** None.
* **Rounding.** Ball arithmetic (Arb through python-flint), 128 bits, including its rigorous adaptive integration; independent of the quadrature of the previous certificate.
* **Success.** `shapes.json`, `filt.json` (`all_ok: true`).
* **Used in.** thm:kernels (K2)-(K4), eq:kernels-H.
* **Steps.** `asym.shapes`, `fix3s.filt` (some of them belong to the group `gap-excess-small`); 6.7 s, peak 32 MB.

## Group `kernels-uniform`

Command: `python3 verify.py validate --full --only kernels-uniform` (5 steps, about 5.1 s, peak 42 MB); `--quick` runs 5 of them (about 5.1 s). Claims compared: 42.

Negative control: `data/asym/consts.json`, lower constant of the autocorrelation of the first component divided by 100. The altered copy (with its hash updated) must fail at `kernels-uniform.regions`.

### Constants of the profile (`cert:kernels-profile`)

* **Inequality.** The constants a_i, b_i, m_i, E_X of the table in the certificate box; r >= 0.9999999 on [0, 1]; max r <= 41.1271; integral of the profile <= 0.51280538; y^4 a(y) >= 6.37665 for y >= 300.
* **Inputs.** None.
* **Rounding.** Ball arithmetic (Arb through python-flint), 128 bits.
* **Success.** `consts.json`, `family_c20000.json`.
* **Used in.** sec:kernels-two and following.
* **Steps.** `asym.consts`, `asym.family`; 2.5 s, peak 42 MB.

### The range 0 <= v <= 400 (`cert:kernels-uniform-near`)

* **Inequality.** Limit autocorrelation >= 1.6286e-10; for Delta = 20000 the left side of the inequality is at least 7.33 times the right side.
* **Inputs.** `consts.json`.
* **Rounding.** Lower bound: ball arithmetic. Upper bound: discrete convolution of nonnegative binary64 numbers (direct sums), multiplied by 1 + 2 (n + 4) 2^-53.
* **Success.** `regionA_c20000.json`: `ok: true`, `min_ratio` 7.3347.
* **Used in.** thm:kernels-uniform (K1), v <= 400.
* **Steps.** `asym.regionA`; 2.2 s, peak 41 MB.

### The range 400 <= v <= Delta (`cert:kernels-uniform`)

* **Inequality.** (a) the corner bound is positive for the parameters 20000 (7.0930e6 after scaling) and 19999 (7.0916e6); (b) S(t, 20000) > 0 for t in [0.02, 0.6]; (c) S > 0 for t in [0.6, 1].
* **Inputs.** `consts.json`.
* **Rounding.** Ball arithmetic (Arb through python-flint), 128 bits; 1807 and 800 closed cells.
* **Success.** `regionB_c20000.json`: `ok: true`, no failed cell; least scaled values 76.68 and 0.013119.
* **Used in.** thm:kernels-uniform (K1), 400 <= v <= Delta.
* **Steps.** `asym.regionB`; 0.3 s, peak 41 MB.

### Constants of the uniform family (`cert:kernels-uniform-moments`)

* **Inequality.** For every parameter >= 20000: p_2 <= 11.544913, E S^4 <= 3.8e-5 V, P(|S| >= 0.0602) <= 5.02e-11, 0.6303 x 0.8833 x leakage <= 7.46e-6 V, sum of eta_i |M_i|_1^2 <= 1.1158.
* **Inputs.** `consts.json`.
* **Rounding.** Closed formulas in ball arithmetic; the driver compares V_u = 7.184375e-12 as an exact rational.
* **Success.** `family_c20000.json`, `interface.json`.
* **Used in.** thm:kernels-uniform (K2)-(K4).
* **Steps.** `asym.family`, `asym.interface`; 2.1 s, peak 42 MB.

## Group `cluster`

Command: `python3 verify.py validate --full --only cluster` (10 steps, about 266 s, peak 315 MB); `--quick` runs 9 of them (about 147 s). Claims compared: 8.

Negative control: `data/filtB/leak_budget.json`, leakage of the kernel with parameter 358 multiplied by 1.5. The altered copy (with its hash updated) must fail at `cluster.beta-small`.

### One-variable constants of the cluster budget (`cert:cluster-onevariable`)

* **Inequality.** The bounds of Tables `tab:cluster-constants` and `tab:cluster-ranges`; p > 0 on [b, 0.37], (S_h p)' > 0 and zeta' > 0 on [b - 0.11, b].
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference), `Ytilde.json`.
* **Rounding.** Ball arithmetic (Arb through python-flint), 200 to 500 bits, closed cells that cover each interval; widened by 1e-12 for the passage to the exact functions.
* **Success.** `onevar.json`; the program asserts the signs and prints three identities as controls.
* **Used in.** prop:cluster-KKLS to prop:cluster-C, prop:cluster-PsiB, prop:cluster-Pos.
* **Steps.** `core.onevar`; 115 s, peak 315 MB.

### Norms and slope jumps (`cert:cluster-couplings`)

* **Inequality.** The bounds of Tables `tab:cluster-kinks` and `tab:cluster-couplings`, suprema over all shifts |v| <= 0.105 and |v| <= 0.055.
* **Inputs.** The same.
* **Rounding.** Ball arithmetic (Arb through python-flint), 300 bits, 2100 cells of shifts; 1e-9 is added to each norm for the passage to the exact functions.
* **Success.** `coupling.json`. The bound for H_A decreases under refinement: 102.68, 102.22, 102.1892 for 84, 840, 2100 cells.
* **Used in.** prop:cluster-couplings, app:cluster-zero.
* **Steps.** `core.coupling`, `core.coupling84`, `core.coupling840`; 21 s, peak 186 MB.

### Functionals of the kernels (`cert:cluster-functionals`)

* **Inequality.** The bounds of Table `tab:cluster-legendre` and the values of p_2, C_4, M_eff^2 of Table `tab:cluster-two`.
* **Inputs.** The kernel polynomials, `cert_*.json`, `cert_all.jsonl`, `leak_budget.json`.
* **Rounding.** Exact rational arithmetic for the polynomials, ball arithmetic for tails and two-component moments.
* **Success.** `filters.json`; assertions that p_2 and C_4 agree with the certified kernels.
* **Used in.** cert:cluster-evaluation.
* **Steps.** `core.filters`; 1.9 s, peak 44 MB.

### Evaluation of the cluster budget (`cert:cluster-evaluation`)

* **Inequality.** beta_cl >= 0.3042 on [V_s, V_0], beta_cl >= 0.2086 on [V_m, V_s], beta_cl >= 0.250501 on (0, 7.184375e-12]; c_2^+ >= 1.594, c_2^- >= 1.885; at V = 0 the two brackets are >= 1.906 and >= 2.122.
* **Inputs.** `onevar.json`, `coupling.json`, `filters.json`.
* **Rounding.** Ball arithmetic (Arb through python-flint), 200 bits, on 360 closed intervals of V whose end points are exact rationals. The driver checks with rationals that they cover [V_m, V_0], and that the declared leakage constants of `leak_budget.json` dominate the rigorous ones of `shapes.json`.
* **Success.** `assembly.json` (360 rows), `family_row.json`. Minimum 0.208666003... (Delta = 358), 0.304243074... (kernel A), 0.250501724... `printed_formula.py` evaluates the formula of Section 8 with the rounded coefficients as printed: 0.20866584, 0.30424135, 0.25050162.
* **Used in.** thm:cluster (b).
* **Steps.** `core.assemble`, `v-core.family`, `core.printed_formula`, `lat5.core_map`; 9.5 s, peak 291 MB.

### Lattice control of the regrouping (`cert:cluster-lattice`)

* **Inequality.** On ten grids with 16 <= n <= 50 the regrouped form equals the original one exactly, for 900 random instances.
* **Inputs.** None (fixed seeds).
* **Rounding.** Exact rational arithmetic.
* **Success.** `lattice.txt`: `UNEXPECTED RESULTS: 0`; controls with a violated hypothesis or an omitted term are detected.
* **Used in.** Finite algebra check for the regrouping in prop:cluster-regrouping. Section G.2 proves the identity.
* **Steps.** `lat5.lattice`; 118 s, peak 74 MB.

## Group `gap-excess-large`

Command: `python3 verify.py validate --full --only gap-excess-large` (13 steps, about 6370 s, peak 255 MB); `--quick` runs 7 of them (about 96 s). Claims compared: 7.

Negative control: `data/fix3g/pd_A_54968.json`, kernel A: lower bounds of the linear gap coefficient on the cell at 0.02 lowered by 5e-4. The altered copy (with its hash updated) must fail at `gap-excess-large.gap-ratio`.

### Gap and excess integrands, V in [V_s, V_0] (`cert:gapexcess-large`)

* **Inequality.** gamma Q*(L_x) <= 0.58779 n_k(x) and n_k(x) >= 8.5318e-4 for 0.02 <= x < b; gamma Q*(L_x) - n_k(x) <= 4.4696e-4 for 0 < x <= 0.02; e_0 Q*(E_t) <= 0.14622 C_e(t) and C_e(t) >= 0.081493 for b <= t <= 1; W' > 0 on [b, b + 0.11].
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference), `Ytilde.json`, the kernel polynomials.
* **Rounding.** Ball arithmetic (Arb through python-flint), 400 bits; convolutions and scalar products of piecewise polynomials computed exactly piece by piece, exponentials by Taylor polynomials with remainder; 75 grid values of delta, closed cells in all variables, coverage checked with rationals. 1e-12 is subtracted from linear coefficients and added to square roots for the passage to the exact functions.
* **Success.** `assembly_<kernel>.json`: `n_bad = 0`, `Ce_bad = 0` and the extreme values; `checks_g.txt`: coverage `True`.
* **Used in.** thm:gap (ii), (iii), thm:excess (ii).
* **Steps.** `fix3g.grid.*`, `fix3g.jumps`, `e2run.asm.*`, `e2run.checks`, `e2run.xi_cell`; 6370 s, peak 255 MB.

## Group `gap-excess-small`

Command: `python3 verify.py validate --full --only gap-excess-small` (8 steps, about 1043 s, peak 177 MB); `--quick` runs 4 of them (about 62 s). Claims compared: 16.

Negative control: `data/fix3s/coup_gap.jsonl`, quadratic form of the couplings at gap position 0.02 multiplied by 16. The altered copy (with its hash updated) must fail at `gap-excess-small.gap-ratio`.

### Gap and excess integrands, V in [0, V_s] (`cert:gapexcess-small`)

* **Inequality.** The same with 0.32720, 8.5889e-4, 2.1847e-4, 0.21558, 0.081938, for every kernel with (H0)-(H3); integral of |m| <= 1.0741 and of x^2 |m| <= 14.406 over [-100, 100].
* **Inputs.** The same.
* **Rounding.** Ball arithmetic (Arb through python-flint); 641 cells of x, 1680 of t, 1879 parameter cells. Extreme values are stored as exact dyadic balls and compared exactly.
* **Success.** `fix3s_finalx.json`: all `conditions` true and the extreme values. Two sensitivity runs (inputs inflated, bound of Y doubled) are controls: ratios 0.56613 and 0.21952.
* **Used in.** lem:gap-moments, thm:gap (ii), (iii), thm:excess (ii).
* **Steps.** `fix3s.*`, `e2run.final`, `e2run.final_yfac2`, `e2run.final_sens`; 1043 s, peak 177 MB.

## Group `assembly`

Command: `python3 verify.py validate --full --only assembly` (2 steps, about 2.3 s, peak 44 MB); `--quick` runs 2 of them (about 2.3 s). Claims compared: 7.

Negative control: `data/e2run/assembly_A.json`, constant C_0 of kernel A replaced by 0.0006. The altered copy (with its hash updated) must fail at `assembly.large`.

### Constants of the assembly (`cert:assembly`)

* **Inequality.** 0.041 - 0.0158 - 0.010 - 0.004416 - 0.00894 - 0.00107 = 0.000774 >= 0, 1 - 0.5 - 0.3 >= 0, 0.25 - 0.20 - 0.05 = 0; beta_cl - 5.70 C_0 >= 0.301695 on [V_s, V_0], >= 0.207420 on [V_m, V_s], >= 0.249256 on (0, V_u]; the cubic excess coefficient is <= 1.0386765e-3 <= 0.00107; every component of every kernel has integral 1.
* **Inputs.** Outputs of the groups cluster, gap-excess-large, gap-excess-small.
* **Rounding.** Exact rational arithmetic in the driver; ball arithmetic in `bookkeeping.py` and `filter_norm.py`.
* **Success.** `bookkeeping.log`: `ALL CHECKS PASSED`; the driver repeats the subtraction with exact fractions, once from the computed outputs and once from the rounded constants of the theorems.
* **Used in.** sec:assembly.
* **Steps.** `referee2.book`, `coreT4.filters`; 2.3 s, peak 44 MB.

## Group `transfer`

Command: `python3 verify.py validate --full --only transfer` (9 steps, about 53 s, peak 271 MB); `--quick` runs 9 of them (about 53 s). Claims compared: 18.

Negative control: `data/refaudit/table.json`, bound of |W'' - approximant| multiplied by 10^14. The altered copy (with its hash updated) must fail at `transfer.site-margin`.

### Transfer for the cluster budget (`cert:cluster-transfer`)

* **Inequality.** At all 39 places where 1e-12, 1e-9, 1e-20 or 1e-26 is added in the certificates of the cluster budget, the added number is at least 83 times the certified distance between approximate and exact functions. Second estimate, without itemisation: all errors of second derivatives <= 3.92e-22 (allowance 1e-12).
* **Inputs.** `data/refaudit/approx.json` (exact decimals of the approximate reference), `Ytilde.json`, `table.json`, `ycert.json`.
* **Rounding.** Ball arithmetic (Arb through python-flint); the lists of terms are generated symbolically by two differentiation rules.
* **Success.** `transfer_items.json`: 39 sites with bound and margin; `second_estimate.json`: nine correlations.
* **Used in.** cert:cluster-onevariable, cert:cluster-couplings, cert:coercivity-I2.
* **Steps.** `coreT4.items`, `coreT4.second`; 16 s, peak 200 MB.

### Transfer constants for the gap and excess certificates (`cert:transfer`)

* **Inequality.** The effect of replacing the exact functions by the approximations is <= 3.0807e-26 (n_k), 4.4684e-27 (C_e), 2.1826e-15 (square root of Q*) for V in [V_s, V_0], against the allowance 1e-12; for V in [0, V_s] <= 1.3257e-25, 4.9838e-26, 1.8969e-15, 1.4988e-15, and relative 8.4419e-13, 5.1397e-13, below the bounds 1.4e-25, 5.0e-26, 1.9e-15, 1.5e-15, 8.5e-13, 5.2e-13 of `thm:transfer-small`. Also |p'' - p~''| <= 2.921e-28, |Y'' - Y~''| <= 3.322e-23, sup |W''''| <= 396.2.
* **Inputs.** The same and the assemblies of the group gap-excess-large.
* **Rounding.** Ball arithmetic (Arb through python-flint); break-point labels in exact integers.
* **Success.** `xfer.json`, `slack.json`, `transfer.json`, `breaks.json`, `vmono.json`, `wfour.json`; the program `slack.py` also checks that the allowance occurs exactly at the five places of `e2run/g/assemble.py`.
* **Used in.** cert:gapexcess-large, cert:gapexcess-small, cert:cluster-transfer.
* **Steps.** `xfer4.*`, `loose5.*`, `fix3s.transfer` (some of them belong to the group `gap-excess-small`); 40 s, peak 271 MB.

## Numbers of the certificate boxes that the driver does not compare

The driver compares 317 claims (inequalities) and 113 further printed decimals (section `printed` of `claims.json`). The remaining numbers printed in the boxes are of three kinds.

* Parameters of the programs: widths and numbers of cells, bits of precision, ranges of parameters, split points (for example 1/4000, 1680, 1879, 0.0005, 1600, 3200, 1500). They are constants in the source files named in the entries.
* Places where an extremum is attained (for example x in [0.02, 0.02025], [1.592, 1.630]e-5). They are printed in the logs.
* Secondary figures that no proof uses: the part 5.1e-7 that belongs to x_1 in `cert:auxiliary-H2`; the smallest difference 3.8e-12 between the two localization programs in stage 10 (printed by `L1.summary`, which stops if a difference is negative); the half-widths 8.1e-8 and 5.1e-8 in `cert:identity-P1` and the rounding term 1.43e-20 in `cert:kernels-legendre` (printed in the logs of `ref2.p1cert` and `filtA.*`); the remark on 9.4e-4 in `cert:kernels-mixture-leakage`.
