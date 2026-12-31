# Historical arithmetic records for Erdős problem 170

These records accompany the [preprint revision](https://github.com/jrusakie/erdos-170/tree/b2b41f2e5a9de7dc0a283f394e9df7194c43fa28).
The archive contains four reports, the two files documenting a historical guard change, and 205 recomputed outputs.
The original reader checks that the historical guard change affected only the empty-directory requirement in the control tool.
It uses the original revision for all other inputs, checks the 165 dependency digests, replays the 527 comparisons, and checks the 17 negative controls and nine reader self-tests.
Only identified elapsed times may change. The historical records are checked with the original numerical limits and zero comparison tolerances.

One local directory prefix in the traceback of the deliberate localization failure in
`report-controls.json` was replaced with `<WORK_TREE>`. The relative file name, line, operands and rejection are preserved.
The original file has SHA-256 `34f68c486ae28c51780eb7f80dfd2e1e28e3c678835cd8bd37bb62e6ef85150f`.
The distributed copy has SHA-256 `2d80b12a14a0c4a8c08746cde6bea6b8ef5660f971ef6fa521f6ccb481f4fd24`.
The two versions produced identical output from the strict reader. The remaining records are byte-for-byte copies.

With a clean checkout of the original revision in `../subject`, run the following command from the root of this verification branch with Python 3.12 or later.

```sh
python3 -IB ci/check_historical.py ../subject archive
```

This checks the archived run. It does not regenerate the floating-point candidates on the reader's host.
The separate [Linux regeneration](https://github.com/jrusakie/erdos-170/actions/runs/52799185944/job/163651164296) and [Apple silicon sample](https://github.com/jrusakie/erdos-170/actions/runs/52957444088) produced numerical differences.
Their results remain separate. This report does not imply external mathematical review.
