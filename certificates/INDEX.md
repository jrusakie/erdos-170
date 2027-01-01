# Index: directories, sections, certificates, groups

The directories `code/<tag>` and `data/<tag>` carry short tags that go back to the working files of the project. The table gives the place of each tag in the paper. A certificate `x-y` in the third column has the label `cert:x-y` in the LaTeX source and an entry in `CERTIFICATES.md`.

| tag | paper | certificates | group of `verify.py` | content | code files | data files (MB) |
|---|---|---|---|---|---|---|
| `refaudit` | Sec. 3, App. A | reference-residuals, -norms, -criterion, -window, -table | `reference` | the reference (a, b, h, w, p): residuals, a posteriori criterion, tables | 27 | 25 (0.36) |
| `ref` | App. A | (control) | `reference` | independent decimal data for one comparison in `refaudit/test_facts.py` | 1 | 0 (0.00) |
| `ref2` | App. B | auxiliary-*, identity-P1; second program of reference-norms | `auxiliary`, `reference` | Y, zeta, (H1), (H2), (P1) | 7 | 10 (0.08) |
| `l1fin` | Sec. 4, App. C | localization-chain; table for data | `localization` | first verifier (binary64), certificate files, summary table | 2 | 149 (82.18) |
| `l1audit` | App. C | localization-ball | `localization` | second verifier (ball arithmetic) | 3 | 24 (0.66) |
| `iface` | App. C | localization-chain | `localization` | scan of the certificate files for inadmissible hypotheses | 1 | 1 (0.00) |
| `vcert` | Sec. 4 | data | `data` | second and third derivation of the bounds of gamma and a_1 + gamma | 2 | 3 (0.02) |
| `e2run` | Sec. 4, 9, App. C, H | data, gapexcess-large, gapexcess-small | `data`, `gap-excess-large`, `gap-excess-small` | exact data; final combination of gap and excess (`g/` large variance, `s/` small variance) | 11 | 20 (0.28) |
| `ident` | Sec. 5, App. D | identity-lattice; control of identity-P1 | `identity`, `auxiliary` | exact and floating-point lattice instances of the identity | 6 | 6 (0.03) |
| `expchk` | App. D | identity-lattice | `identity` | per-unit-mass expansions on lattices | 7 | 4 (0.08) |
| `lat5` | App. G | cluster-lattice, cluster-evaluation | `cluster` | lattice control of the cluster regrouping; map between the coefficients of the program and of the paper | 5 | 4 (0.06) |
| `matA` | Sec. 7, App. F | coercivity-P0 | `coercivity` | piecewise constant elements | 9 | 11 (1.35) |
| `matB` | Sec. 7, App. F | coercivity-P1 | `coercivity` | piecewise linear elements | 6 | 30 (2.04) |
| `main` | Sec. 6, App. E | kernels-legendre | `kernels-legendre` | data only: polynomials of the kernels A, B, C | 0 | 3 (0.00) |
| `filtA` | Sec. 6, App. E | kernels-legendre, -legendre-leakage | `kernels-legendre` | five Legendre kernels | 3 | 12 (0.03) |
| `filtB` | Sec. 6, App. E | kernels-mixture | `kernels-mixture` | 26 two-component kernels | 3 | 5 (0.04) |
| `asym` | Sec. 6, App. E | kernels-profile, -mixture-leakage, -uniform-near, -uniform, -uniform-moments | `kernels-mixture`, `kernels-uniform` | constants of the profile, uniform family, moments and leakage of the two-component kernels | 8 | 7 (0.28) |
| `core` | Sec. 8, App. G | cluster-onevariable, -couplings, -functionals, -evaluation; coercivity-I2 | `cluster` | cluster budget | 6 | 14 (0.30) |
| `v-core` | Sec. 8, App. G | cluster-evaluation | `cluster` | cluster budget with the uniform family | 1 | 2 (0.00) |
| `fix3g` | Sec. 9, App. H | gapexcess-large | `gap-excess-large` | grid data of gap and excess, large variance | 2 | 76 (20.29) |
| `fix3s` | Sec. 9, App. H, I | gapexcess-small, transfer | `gap-excess-small` | couplings, functions, kernel moments and transfer, small variance | 5 | 12 (2.82) |
| `referee2` | Sec. 10 | assembly | `assembly` | interfaces between the parts | 1 | 1 (0.00) |
| `coreT4` | Sec. 10, App. G | assembly, cluster-transfer | `assembly`, `transfer` | normalisation of the kernels; transfer for the cluster budget | 3 | 6 (0.57) |
| `xfer4` | App. I | transfer | `transfer` | transfer for the gap and excess budgets, large variance | 4 | 8 (0.27) |
| `loose5` | App. I | transfer | `transfer` | monotonicity in V, break points, fourth derivative of W | 3 | 6 (0.04) |

`code/lib/dataio.py` is the common reader and writer of the `.npz` containers (see `PROCEDURE.md`).

## Tags in comments and in printed output

Comments and log lines of the programs cite working notes, with or without square brackets: `[refaudit-01]`, `[ref2-01]`, `[local-01]`, `[l1audit-01]`, `[iface-01]`, `[vcert-01]`, `[ident-01]`, `[matA-01]`, `[matB-01]`, `[filtA-01]`, `[filtB-01]`, `[asym-01]`, `[core-01]`, `[coreT4-01]`, `[budA-01]`, `[budB-01]`, `[gapL-01]`, `[smallv-01]`, `[fix3g-01]`, `[fix3s-01]`, `[xfer4-01]`, `[loose5-01]`, `[main-05]`, `[main-06]`, `[referee-01]` and similar ones. These notes are not distributed. The statements they contain are proved in the paper; the table above tells where: the note of a tag corresponds to the sections of the same tag; `budA` and `budB` are the cluster and the gap/excess budgets (Sections 8 and 9), `gapL` and `smallv` the gap/excess certificates for large and small variance (Appendix H), `main` the assembly (Section 10). Names such as (F1)-(F4) in the kernel programs are the conditions (K1)-(K4) of Section 6.

Symbols used by the programs: `a0`, `b` for a_*, b_*; `Fh` for U_h; `sig` for sigma_a; `F` for U; `W*`, `h*`, `Y*` for exact functions and `W~`, `h~`, `Y~` for the stored approximations; `Om` = sqrt(theta/V); `c` for the kernel parameter Delta; `leak` for the leakage.

## Files that govern the run

* `MANIFEST.json`: SHA-256 and size of every distributed file of the package (`verify.py` and `certificates/`).
* `steps.json`: 165 steps with command, inputs, outputs, group, kind (`decisive`, `cross-check`, `generator`), time and memory.
* `claims.json`: 317 numerical claims of the paper as decimals and as fractions, with the LaTeX label, and 13 constants.
* `driver/check.py` (comparison with the claims), `driver/compare.py` (comparison of outputs), `driver/controls.py` (negative controls), `driver/manifest.py` (hashes).
* `tools/convert.py`, `tools/conversion.json`: evidence for the conversion of the localization certificates (see `NOTES.md`).
