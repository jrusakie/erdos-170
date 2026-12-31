"""Audit fresh validation of the published inputs and separately compute a refined pair.

Run with Python 3.12 from the pinned subject checkout. The supplementary pair
never enters the original full validation or its negative controls.
"""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SUBJECT = Path.cwd()
sys.path[:0] = [str(HERE), str(SUBJECT), str(SUBJECT / "checks")]
import verify as v
import audit_certificates as audit
from audit_certificates import need, digest, read, index, check
import exact

CERT = SUBJECT / "certificates"
MANIFEST = "d80baf6136692b2e7705ff44d18630c0944514fd17fbd09a1a66b3ae03ba06ec"
PAIR = {
    "data/refaudit/approx.json": "5484fc87217cd486f7d12ed51d756b78ff05fe984cc3c63a70a6d93f993c088f",
    "data/ref2/Ytilde.json": "3b2683c6b37dbfcbd4a7479d80efe34241e768ac58960d5a6b5c3a555bb766a2",
}
STEPS = index(v.steps_table())
PUBLISHED = {p[13:]: z["sha256"] for p, z in read(CERT / "MANIFEST.json")["files"].items()
             if p.startswith("certificates/")}
FULL = [s for s in STEPS.values() if s["kind"] != "generator"]
REFINED = [s for s in FULL if s["group"] in ("reference", "auxiliary") and s["inputs"]]
FRESH = {p for s in FULL for p in s["outputs"]}
SUPPORT = {p for s in REFINED for p in s["outputs"]}
COVERS = {"data/refaudit/cover_0.log", "data/refaudit/cover_1.log"}


def baseline():
    need(__debug__ and sys.version_info[:2] == (3,12), "use CPython 3.12 with assertions")
    need(digest(CERT / "MANIFEST.json") == MANIFEST and v.integrity(), "source identity")
    need(len(FRESH) == 367 and len(REFINED) == 21 and len(FULL) == 163, "plan")
    need(set(PAIR) == {p for s in STEPS.values() if s["kind"] == "generator"
                       for p in s["outputs"]}, "declared generators")
    need(not FRESH.intersection(PAIR) and not SUPPORT.intersection(COVERS), "overlap")
    need(all(set(s["inputs"]) <= SUPPORT | PAIR.keys() for s in REFINED), "unbound input")


def save(path, obj):
    with path.open("x") as f:
        json.dump(obj, f, indent=2, allow_nan=False)
        f.write("\n")


def verify_steps(rows, plan, tree, extra=None):
    need(rows.keys() == {s["id"] for s in plan}, "step set")
    hashes = PUBLISHED | (extra or {})
    generated = {}
    for key, row in rows.items():
        spec = STEPS[key]
        need(row["result"] == "passed" and row["exit"] == 0 and
             all(row[k] == spec[k] for k in ("kind","group","id")), key)
        need(row["outputs"].keys() == set(spec["outputs"]) and
             not generated.keys() & row["outputs"].keys(), "output list " + key)
        generated.update(row["outputs"])
    hashes.update(generated)
    for p, h in (generated | (extra or {})).items():
        need(digest(tree / p) == h, "actual bytes " + p)
    for key, row in rows.items():
        s = STEPS[key]
        paths = sorted(set([s["script"]] + s["code"] + s["inputs"]) - set(s["outputs"]))
        payload = [s["script"], s["args"], s["env"], [(p, hashes[p]) for p in paths]]
        need(hashlib.sha256(json.dumps(payload).encode()).hexdigest() == row["basis"],
             "input digest " + key)
    return generated


def replay(tree, groups, rows, available):
    result = []
    for group in groups:
        checks, used = check.run(group, str(tree), str(CERT), set(rows))
        need(set(used) <= available, "unverified file opened in " + group + ": " + str(set(used)-available))
        result.extend(checks)
    return result


def full(root):
    report = read(root / "report-validate-full.json")
    rows = audit.check_run(report, STEPS, read(CERT / "claims.json"), MANIFEST)
    audit.check_negatives(report, read(root / "report-controls.json"), MANIFEST)
    tree = root / "tree"
    generated = verify_steps(rows, FULL, tree, {k: PUBLISHED[k] for k in PAIR})
    need(generated.keys() == FRESH, "stored output set")
    checks = replay(tree, report["groups"], rows, FRESH | PAIR.keys())
    need(checks == report["checks"], "exact replay")
    print("Published inputs: 163 steps, 367 raw outputs, 527 checks and 17 controls verified.")
    return report


def select(tree, dest, files):
    for name in sorted(files):
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        need(not path.exists(), "overwrite " + name)
        shutil.copyfile(tree / name, path)


def emit_full(work, target):
    target.mkdir()
    select(work / "long/tree", target / "tree", FRESH | PAIR.keys())
    for directory, name in (("long","validate-full"),("controls","controls")):
        file = "report-" + name + ".json"
        shutil.copyfile(work / directory / file, target / file)
    full(target)
    from l1 import certify
    save(target / "l1.json", certify(target / "tree"))


def generate(work, target, jobs, memory):
    target.mkdir()
    tree = work / "tree"
    shutil.copytree(CERT / "code", tree / "code")
    for folder in ("log","numba","mpl","tree/data/refaudit","tree/data/ref2"):
        (work / folder).mkdir(parents=True, exist_ok=True)
    env = v.child_env(str(work))
    versions = v.probe(sys.executable, str(work))
    need(versions["pinned_versions"], "package versions")
    print(versions)
    need(not list((tree / "data").rglob("*.*")), "nonempty generator input")
    for script in (HERE/"portable_h.py", Path("code/refaudit/table.py"), HERE/"portable_y.py"):
        subprocess.run([sys.executable, "-IBu", str(script)], cwd=tree, env=env, check=True)
    select(tree, target / "tree", PAIR)
    for p, h in PAIR.items():
        print(p, digest(tree / p))
        need(digest(tree / p) == h, "witness differs from independent Linux pilot " + p)
    # This first table is needed by Y. The unmodified runner deletes and rebuilds it.
    table = tree / "data/refaudit/table.json"
    first = digest(table)
    state = {"command":"supplementary", "done":{}}
    runner = v.Runner(str(work), state, sys.executable, jobs, memory)
    runner.fail_fast = True
    reports = runner.run(REFINED)
    save(target / "steps.json", dict(versions=versions, first_table=first, steps=reports))
    need(digest(table) == first, "changed Y input")
    select(tree, target / "tree", SUPPORT)
    refined(target)
    save(target / "exact.json", exact.verify(target / "tree", CERT))


def refined(root):
    report = read(root / "steps.json")
    need(report["versions"]["pinned_versions"], "refinement versions")
    tree = root / "tree"
    rows = index(report["steps"])
    need(verify_steps(rows, REFINED, tree, PAIR).keys() == SUPPORT, "supplementary outputs")
    need(report["first_table"] == digest(tree / "data/refaudit/table.json"), "Y input")
    return rows


if __name__ == "__main__":
    baseline()
    command, work, dest = sys.argv[1:4]
    if command == "validate":
        emit_full(Path(work), Path(dest))
    elif command == "generate":
        generate(Path(work), Path(dest), int(sys.argv[4]), int(sys.argv[5]))
    else:
        raise ValueError(command)
    baseline()
