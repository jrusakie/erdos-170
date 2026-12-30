# Local Lean runs preceding the release check

These are the observations on 27 December 2026 that determined the resource budget and the regression tests. **For a particular source tree use the `REPORT.md` produced by [the clean driver](../ci/review.sh).** A replay on one revision cannot certify an extra lemma on a later revision. Instructions, version pins and the table of aggregate digests are in the [reproduction guide](../REPRODUCIBILITY.md).

All three trials started with no compiled project files. Each used its own checkout of the eleven dependencies, the official Mathlib cache (9,117 files) and one Lean thread. The measurements are per command, rounded on display, on a shared Apple M5 Pro, 24 GB, macOS 27.2.1, arm64, Lean 4.36.0. They include ordinary replay, the small kernel replay, Nanoda and, last, separate runs of `lake env leanchecker -v --fresh ROOT`. Peak resident memory is the process maximum reported by the OS, not the sum over concurrent children. A row is the result of that command. The two exceptions below matter for interpreting the tables.

| Trial | Project modules built, replayed by Lake | Named roots | Local declarations in audit | In closure | Outcome |
|---|---:|---:|---:|---:|---|
| First local reduction | 44, 0 | 250 | 1,317 | 55,796 | Complete at this stage |
| Intermediate analytic proof | 173, 0 | 540 | 3,941 | 69,645 | All measured phases exited 0. First summary failed |
| Published Short170 tree | 27, 0 | 223 | 1,044 | 75,487 | Complete after resuming ordinary replay |

* **Summary reader.** The intermediate run emitted `NANODA PASS 69645 declarations, 5 selected theorems, 10 altered inputs rejected`. A reader incorrectly expected the selection count at the beginning of a line. The corrected [reader](checks/summary.py) requires the full line, counts and individual rejections. It accepted a copy of the original evidence, with the original inventory. The initial failure is retained. The final package uses more targets.
* **Ordinary replay on the historical revision.** The first ordinary pass failed after about 15 s. In Lean 4.36, `leanchecker -v Short170` also selects files below `Short170/`. The process crashed on this group. We retained its log, resumed at that phase and ran each child separately. For the umbrella module the [driver](../ci/legacy.py) also compares the three binary parts, copies them under an isolated file name with no matching children and invokes ordinary replay there. No historical source or compiled file is patched. The fresh check then passed on the original name `Short170` with all its imports. Earlier build and statement logs were kept. Only the successful retry is in the phase table.
* The published tree is [the revision reviewed for frwc5c](https://github.com/jrusakie/erdos-170/tree/c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac), tree `40bc742935203f19b3b448f053d61a6fbd55c071`. All 408 files and three inventories were checked. This run rebuilt Short170. The archived R1 and Ruler170 folders were checked for integrity. Their historical logs are separate evidence.

## First local reduction

| Phase | UTC start | Seconds | Max RSS, MiB | Exit |
|---|---|---:|---:|---:|
| `clean` | 04:29:01.476 | 0.1 | 3 | 0 |
| `sources` | 04:29:01.652 | 7.2 | 50 | 0 |
| `scan` | 04:29:08.984 | 0.2 | 19 | 0 |
| `prepare` | 04:29:09.271 | 191.6 | 687 | 0 |
| `build` | 04:32:43.750 | 759.1 | 2818 | 0 |
| `axioms` | 04:45:22.924 | 137.6 | 3995 | 0 |
| `statement` | 04:47:40.600 | 145.0 | 3895 | 0 |
| `comparator` | 04:56:37.811 | 467.0 | 5224 | 0 |
| `leanchecker` | 05:04:24.885 | 1232.5 | 4088 | 0 |
| `kernel` | 05:24:57.496 | 156.1 | 3442 | 0 |
| `nanoda` | 05:27:34.226 | 27.8 | 373 | 0 |
| `external` | 05:28:02.099 | 212.8 | 4441 | 0 |
| `controls` | 05:31:34.981 | 894.7 | 3803 | 0 |
| `fresh-Ruler170.Limit` | 05:46:29.743 | 1258.1 | 5667 | 0 |
| `fresh-Ruler170.Attainment` | 06:07:27.935 | 1286.1 | 5435 | 0 |

`Ruler170.Limit` finished at 06:07:27.867Z. User CPU 1007.638 s, system CPU 58.549 s, peak 5,803,024 KiB. Log SHA-256 `fc32dac3ac5502bb313d947c9d79550aa77c57149bd2de90c13d9f072e93d767`.

`Ruler170.Attainment` finished at 06:28:53.991Z. User CPU 1008.898 s, system CPU 60.063 s, peak 5,565,728 KiB. Log SHA-256 `4d518adf7ab5e86d0f347e046c33eb3212f0b8f60de92b5cd03902ffdbc81826`.


## Intermediate analytic proof

| Phase | UTC start | Seconds | Max RSS, MiB | Exit |
|---|---|---:|---:|---:|
| `clean` | 11:23:38.222 | 0.0 | 3 | 0 |
| `sources` | 11:23:38.285 | 3.8 | 60 | 0 |
| `scan` | 11:23:42.172 | 0.1 | 19 | 0 |
| `prepare` | 11:23:48.116 | 162.0 | 836 | 0 |
| `build` | 11:26:30.177 | 646.7 | 2828 | 0 |
| `axioms` | 11:37:16.874 | 40.1 | 6502 | 0 |
| `statement` | 11:37:57.009 | 12.6 | 5835 | 0 |
| `comparator` | 11:38:09.691 | 103.1 | 6054 | 0 |
| `leanchecker` | 11:39:52.874 | 1589.4 | 5177 | 0 |
| `kernel` | 12:06:22.302 | 64.0 | 7738 | 0 |
| `nanoda` | 12:07:26.359 | 17.2 | 376 | 0 |
| `external` | 12:07:43.630 | 323.3 | 6180 | 0 |
| `controls` | 12:13:07.009 | 94.7 | 7720 | 0 |
| `fresh-Ruler170.Limit` | 12:14:41.721 | 871.9 | 7939 | 0 |
| `fresh-Ruler170.Attainment` | 12:29:13.664 | 913.9 | 7243 | 0 |

`Ruler170.Limit` finished at 12:29:13.608Z. User CPU 828.032 s, system CPU 18.587 s, peak 8,130,016 KiB. Log SHA-256 `fc32dac3ac5502bb313d947c9d79550aa77c57149bd2de90c13d9f072e93d767`.

`Ruler170.Attainment` finished at 12:44:27.546Z. User CPU 838.572 s, system CPU 24.494 s, peak 7,416,928 KiB. Log SHA-256 `4d518adf7ab5e86d0f347e046c33eb3212f0b8f60de92b5cd03902ffdbc81826`.


## Published Short170 tree

| Phase | UTC start | Seconds | Max RSS, MiB | Exit |
|---|---|---:|---:|---:|
| `sources` | 12:48:38.331 | 0.2 | 28 | 0 |
| `prepare` | 12:50:57.761 | 88.1 | 834 | 0 |
| `build` | 12:52:41.470 | 490.1 | 2832 | 0 |
| `axioms` | 13:00:51.618 | 18.5 | 5816 | 0 |
| `statement` | 13:01:10.147 | 9.0 | 5847 | 0 |
| `leanchecker` | 13:02:47.334 | 241.7 | 5154 | 0 |
| `kernel` | 13:06:49.058 | 85.0 | 7479 | 0 |
| `nanoda` | 13:08:14.047 | 17.2 | 377 | 0 |
| `external` | 13:08:31.314 | 61.7 | 6395 | 0 |
| `controls` | 13:09:33.014 | 0.1 | 26 | 0 |
| `fresh-Short170` | 13:09:33.123 | 876.3 | 7656 | 0 |

`Short170` finished at 13:24:09.432Z. User CPU 828.776 s, system CPU 19.593 s, peak 7,839,920 KiB. Log SHA-256 `22d0e426d76018bef4b0a9fae6e4a4f2a0f34a818fc1eb11d0ba1874dfec1852`.

## Reading the numbers

The two analytic trials also ran the Formal Conjectures comparator. It exports both the challenge and the solution and checks the comparison with the default kernel and Nanoda. The historical Short170 tree has its own statement and replay code. The source checks, generated challenges and selection of declarations differ. A larger closure by itself says nothing about which theorem is stronger.

Each successful axiom check excludes any axiom outside `propext`, `Classical.choice` and `Quot.sound`. A hypothesis of a theorem is part of its type and is not an axiom. In particular these checks cannot dispose of the inputs to [the analytic identification](LEAN.md).
