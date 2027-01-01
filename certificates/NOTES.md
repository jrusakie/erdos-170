# Numerical data and conventions

## Inputs and comparison

There are two trials. The 55-place coefficients read by Lean and the short checks are in `checks/candidates/fixed` at the repository root. The two higher-precision inputs for the numerical archive are `data/refaudit/approx.json` and `data/ref2/Ytilde.json`. Run the respective checks on their designated inputs. Uniqueness in the common window identifies the mathematical solution. The two sets of polynomial coefficients need not be equal.

The [inverse calculation](code/refaudit/opnorm.py) chooses a candidate on a dyadic grid and bounds the defect using balls. The two certified windows use the explicit widths supplied by `criterion.py`. In the separate check on the 600-cell grid, the upper endpoint of the computed interval must lie below the claimed bound. The additional [integer tests](../arithmetic170/precision.py) check products, residuals, and the margin for the second inverse.

The [shape check](driver/shape_strict.py) for the numerical archive tests all 13 polynomial pieces and all 12 interior joins. The fixed trial is analysed piece by piece with an allowance for jumps. Monotonicity of the limiting solution is distinct from monotonicity of an approximation.

## Localization and kernels

The localization tables and filters use a specified order of summation. A stored binary64 operand is interpreted as the exact dyadic value it represents. For the two-component kernels, each required parameter interval is enclosed outwards. A midpoint and its error bound travel together. The three sampled profiles must agree exactly with their entries in the full table of 33. See the [independent checks](../arithmetic170/independent.py).

For D7 the bound in use is `81/128`. The sharper joint upper estimate is at most `0.6328124467`. The six-place truncation `0.632812` is too small to report this upper estimate. The [separate rational test](code/vcert/gamma_joint.py) checks this distinction. It does not assert a lower bound for the underlying quantity.

The 16 transfer constants in `data/refaudit/table.json` are rounded upwards. The transfer program recomputes them against the enclosure. The [directed comparisons](../arithmetic170/directed.py) also retain the bounds used before decimal display. Display rounding is insufficient for deciding the inclusion of interval endpoints.

## Conversion of the certificate files

The certificate files of the localization (64 files, 267,487,991 bytes) were produced as Python pickles. They were converted to `.npz` containers that hold only numbers and text (80,563,385 bytes, the largest 4,643,765 bytes; the inputs that are distributed are in `data/l1fin`). `tools/convert.py` is the converter. The equality of each pair was tested in two ways:

* `dataio.equal`: both objects are loaded and compared recursively, with the same types of containers, the same keys in the same order, and binary64 numbers compared as bit patterns;
* a digest of the content computed by a second, separately written function from each of the two objects.

`tools/conversion.json` lists for each file the SHA-256 of the original, the SHA-256 of the converted file and the digest. One field was not converted: the name of the directory in which a file had been written, which no program reads. The field `args` was kept: it is the command line of the search program that proposed the subdivision. That program is not distributed, because the certificates do not depend on it.

The encoding (`code/lib/dataio.py`): the member `tree.npy` holds a JSON text that describes the nested containers; arrays and long lists of numbers are separate members of the archive; numbers outside arrays are stored in a form that reproduces them exactly. The reader uses `allow_pickle=False` and rejects object arrays.

## Regeneration

The manifests identify the programs, comparison claims, input files and derived results. File comparison uses only named elapsed-time fields as described in [PROCEDURE.md](PROCEDURE.md). Rerunning the numerical calculation is separate from checking the formal theorem in Lean.
