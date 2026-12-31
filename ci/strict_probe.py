"""Stop before a full archive run if numerical outputs already differ.
Uses stored inputs outside the sample. This is never a full validation.
Run from the pristine subject tree with a separate output directory.
"""
from pathlib import Path
import argparse
import json
import shutil
import sys

subject = Path.cwd().resolve()
sys.path[:0] = [str(subject), str(subject / "checks")]
import verify as v
import audit_certificates as audit
import compare

# Includes the pair of generators in dependency order, after the other steps.
IDS = ("L1.verify3", "L1.summary", "e2run.data", "vcert.gamma_joint",
       "ref.modes", "ref.table", "fix3s.transfer", "ref.hpsolve", "ref2.ysolve")
MANIFEST = "d80baf6136692b2e7705ff44d18630c0944514fd17fbd09a1a66b3ae03ba06ec"


def strict(baseline, actual, name, generator):
    verdict, detail = compare.files(str(baseline), str(actual), name)
    if verdict == "identical":
        audit.need(baseline.read_bytes() == actual.read_bytes(), "nonidentical bytes")
        return 0
    audit.need(not generator and verdict == "equal up to timing",
               f"{name}: {verdict} {detail}")
    return audit.time_only(name, baseline.read_bytes(), actual.read_bytes())


def main(destination):
    cert = subject / "certificates"
    audit.need(__debug__ and audit.digest(cert / "MANIFEST.json") == MANIFEST
               and v.integrity(), "source identity")
    destination = destination.resolve()
    audit.need(not destination.exists() and subject not in destination.parents,
               "new external directory required")
    root = destination / "raw"
    root.mkdir(parents=True)
    work, state = v.open_work(argparse.Namespace(work=str(destination / "work"),
                                                 resume=False), "regenerate")
    versions = v.probe(sys.executable, work)
    print(versions, flush=True)
    audit.need(versions["pinned_versions"] and versions["python"] == "3.12.14"
               and versions["system"] == "Darwin" and versions["machine"] == "arm64"
               and versions["flint"] == "3.6.0"
               and all(versions[x].split()[0] == "accelerate" for x in ("blas","lapack")),
               "expected pinned Darwin arm64 / Accelerate environment")
    runner = v.Runner(work, state, sys.executable, 2, 3600)
    steps = v.pick(v.steps_table(), None, IDS)
    audit.need(len(steps) == len(IDS), "sample membership")
    errors, records = [], []
    for generator in (False, True):
        group = [s for s in steps if (s["kind"] == "generator") == generator]
        for row in runner.run(group):
            audit.need(row["result"] == "passed" and row["exit"] == 0,
                       "failed computation " + row["id"])
            for rel, expected in row["outputs"].items():
                actual = root / rel
                actual.parent.mkdir(parents=True, exist_ok=True)
                audit.need(not actual.exists(), "duplicate output")
                shutil.copyfile(runner.path(rel), actual)
                audit.need(audit.digest(actual) == expected, "changed output " + rel)
                rec = dict(step=row["id"], file=rel, sha256=expected)
                try:
                    rec["elapsed_fields"] = strict(cert / rel, actual, rel, generator)
                except audit.Failure as exc:
                    errors.append(rel)
                    rec["error"] = str(exc)
                records.append(rec)
    audit.need(len(records) == sum(len(s["outputs"]) for s in steps)
               and v.integrity(), "coverage")
    v.save_json(dict(scope="restricted", versions=versions, manifest=MANIFEST,
                     files=records, differences=errors), str(root / "probe.json"))
    audit.need(not errors, "archive differences " + ", ".join(errors))
    print("STRICT PROBE ONLY. Proceed to full clean validation.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
