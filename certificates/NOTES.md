# Notes on the data

These notes explain four points where an earlier version of a file differed from the distributed one, and the conversions made for this package. None of them changes a bound that the proof uses; six figures printed by one certificate change in the fourth digit (section 4).

## 1. The certificate of the kernel G43 (`data/filtA/cert_G43.json`)

An earlier table of files flagged this certificate as different from the one recorded with the first runs. The earlier file had been written before the last change of the rounding in the leakage program; the program was then run again for this kernel:

| | earlier file | file used by all consumers |
|---|---|---|
| SHA-256 | `732eae78dee58c5a57deef6a483555d97af3af2d649b5d1475b49003f1c350ba` | `e4f5981338300376812166ccfd04b7c64fe3abd58de6acc8719ad0544099472d` |

The certified suprema of the leakage in the second file are larger by 8.2e-12 to 8.4e-12 relative; the kernel, the subdivision, the moments and all verdicts are equal. The cluster budget computed from either file is the same in every bit (`beta_core`, minimum 0.20866600382709807). The distributed file is the output of `code/filtA/certify.py` in this package: `verify.py regenerate --only kernels-legendre` recomputes it. Its text differs from the second file above only by the removal of two fields (`budget`, `budget_min`) that referred to an earlier splitting of the budget and that no program reads.

## 2. The log of the two-component kernels (`data/filtB/cert_all.jsonl`)

There were two logs of the same 33 profiles (26 of them are used in the paper): an older one and one regenerated with the present program. They agree exactly in every field that another program reads (weight, moments, tails, norms, verdict). The differences are the times and, in 17 records, the figures on the reserve (`eta_needed_by_bounds`, `worst_C1`, `worst_C2`, `worst_C3`), because the older log was written by an earlier version of the program: `worst_C1` and `worst_C2` by at most 0.05 %, `worst_C3` by at most 1.1 %, the needed weight by at most 67 %. No verdict changes. The figures quoted in `cert:kernels-mixture` are those of the regenerated log. Only the regenerated log is distributed. `validate` recomputes three profiles (`filtB.sample`) in the quick mode and all of them in the full mode (`filtB.cert`).

The leakage of the two-component kernels enters the cluster budget through declared constants, `data/filtB/leak_budget.json`: a double-precision value of the analytic bound times 1.01 for each profile. They are inputs, not results. The driver compares them with the rigorous bounds of `data/asym/shapes.json`, which are smaller in all 26 cases.

## 3. The monotonicity table (`data/loose5/vmono.json`)

An earlier version quoted lines of source files, cut after a fixed number of characters; since the quotations contained the location of the working directory, the text changed when the package was moved. The present program quotes nothing: it refers to files by their path inside the package. The mathematical content is the same: all 198 entries other than the elapsed time (constants, direction of monotonicity, windows, needed and used values, controls) are equal to the earlier ones as text; only the entry with the quotations was dropped.

## 4. The transfer constants (`data/refaudit/table.json`)

The table contains 16 constants that bound the distance between the exact reference functions and their approximations. They used to be stored rounded to nearest with four digits, so that 9 of them were below the certified value, by at most 1.7e-4 relative. Now they are rounded upwards:

| constant | before | now | | constant | before | now |
|---|---|---|---|---|---|---|
| E1h | 5.030e-32 | 5.031e-32 | | EF2 | 5.473e-29 | 5.473e-29 |
| E2h | 8.307e-31 | 8.307e-31 | | EW | 2.972e-27 | 2.973e-27 |
| E1phi | 2.859e-32 | 2.860e-32 | | EW1 | 2.271e-26 | 2.271e-26 |
| E2phi | 5.130e-31 | 5.131e-31 | | EW2 | 2.159e-25 | 2.160e-25 |
| E1w | 1.070e-29 | 1.071e-29 | | Aerr | 8.473e-34 | 8.474e-34 |
| E2w | 3.254e-26 | 3.254e-26 | | Berr | 1.462e-33 | 1.463e-33 |
| EF | 9.443e-32 | 9.444e-32 | | Herr | 4.479e-33 | 4.479e-33 |
| EF1 | 5.725e-31 | 5.725e-31 | | Werr | 9.408e-32 | 9.408e-32 |

All programs that read the table were run again with the new values (groups `auxiliary`, `cluster`, `gap-excess-small`, `transfer` and the programs of the other groups that load `code/ref2/base.py`).

What changed:

* The six effects of the transfer for V in [0, V_s] printed by `code/fix3s/transfer.py` grew by at most 3.5e-4 relative: from 1.3252e-25, 4.9821e-26, 1.8965e-15, 1.4985e-15, 8.4390e-13, 5.1379e-13 to 1.3257e-25, 4.9838e-26, 1.8969e-15, 1.4988e-15, 8.4419e-13, 5.1397e-13 (rounded upwards). They stay below the bounds 1.4e-25, 5.0e-26, 1.9e-15, 1.5e-15, 8.5e-13, 5.2e-13 that Theorem `thm:transfer-small` states and that the proof uses.
* The worst ratios of the gap and excess inequalities for V in [0, V_s] (`data/e2run/fix3s_finalx.json`) change by at most 2.5e-16 relative; no printed digit changes.
* The certified errors printed by the programs of the group `auxiliary` (`data/ref2`) and the 39 itemised transfer errors of `data/coreT4/transfer_items.json` grow by at most 6.9e-4 relative. They stay below their allowances by factors of at least 83, as before.
* The cluster coefficients, couplings and budgets (`data/core/assembly.json`, `coupling.json`) are equal in every digit that is stored: the allowances used there are fixed numbers, not the constants of this table.
* `code/xfer4/xfer.py` computes the 16 constants again and compares: it now reports "stored >= exact" for all of them.

No inequality of the proof is affected.

## 5. Conversion of the certificate files

The certificate files of the localization (64 files, 267,487,991 bytes) were produced as Python pickles. They were converted to `.npz` containers that hold only numbers and text (80,563,385 bytes, the largest 4,643,765 bytes; the inputs that are distributed are in `data/l1fin`). `tools/convert.py` is the converter. The equality of each pair was tested in two ways:

* `dataio.equal`: both objects are loaded and compared recursively, with the same types of containers, the same keys in the same order, and binary64 numbers compared as bit patterns;
* a digest of the content computed by a second, separately written function from each of the two objects.

`tools/conversion.json` lists for each file the SHA-256 of the original, the SHA-256 of the converted file and the digest. One field was not converted: the name of the directory in which a file had been written, which no program reads. The field `args` was kept: it is the command line of the search program that proposed the subdivision. That program is not distributed, because the certificates do not depend on it.

The encoding (`code/lib/dataio.py`): the member `tree.npy` holds a JSON text that describes the nested containers; arrays and long lists of numbers are separate members of the archive; numbers outside arrays are stored in a form that reproduces them exactly. The reader uses `allow_pickle=False` and rejects object arrays.

## 6. Programs added for this package

`code/refaudit/criterion.py` and `code/refaudit/window.py` evaluate the criterion of Appendix A and the comparison function of the theorem exactly as printed; `code/core/printed_formula.py` evaluates the formula of Section 8 with the rounded coefficients as printed; `code/ident/table17.py` evaluates the table of the 17 groups as printed; `code/ref2/negcontrol.py` is a negative control; `code/e2run/xi_cell.py` prints the ingredients of the bound for the cluster width in the critical cell of the gap certificate; `code/coreT4/second_estimate.py` is a second, cruder estimate of the transfer errors of the cluster budget; `code/matA/mA_mm.py` replaces the matrix products of one coercivity certificate by plain loops. Changes to earlier programs that affect a number: the inverse operators of the reference now include the term 2 j for the jumps of the approximation (about 1e-43, no printed digit changes); the norms of error matrices in the second coercivity certificate are bounded by the larger one of the maximal row sum and the maximal column sum (relative change of the reserve below 1e-12).

## 7. What `regenerate` tolerates

Files must be reproduced byte for byte, or byte for byte after removal of elapsed times, except for the tolerances declared in `driver/compare.py`: relative 1e-6 for the matrices of the coercivity certificates and 1e-9 for binary64 convolutions (the last bits depend on the BLAS library and on the compiler; the a-priori rounding bounds of the certificates cover any of these values), relative 1e-9 for the candidates, 1e-12 for everything else, and 1e-2 for a few printed diagnostics (sizes of defects of floating-point inverses) that are no bounds of the proof. The result of the last comparison, file by file, is summarised in [the run record](../REPRODUCIBILITY.md).
