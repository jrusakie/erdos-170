#!/usr/bin/env python3
"""Bind a complete numerical run to this distribution. Standard library only.

Run against the three unedited JSON reports and a tree from verify.py or
against the archived evidence. Rehash every output. In strict mode only
explicitly identified elapsed times may differ from the distributed bytes.
This checks provenance and reruns the exact comparisons. It does not replace
running the certificate algorithms.
"""
import argparse
from collections import Counter
import copy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
sys.path.insert(0, str(CERT / "driver"))
import check
import compare
import controls
import manifest

OLD = "fee96467795b499ea523799ae69cbfe4ec6c65f2d5f0188b7978412106a26efe"
GUARD = "certificates/driver/controls.py"
NUMBER = re.compile(rb"[-+]?(?:\d+\.\d*|\.\d+|\d+)(?:[eE][-+]?\d+)?")
TIME_HEAD = re.compile(rb'(?i)(?:\b(?:time|total|elapsed|seconds)\s*[=:]?|"(?:time|time_init)":)\s*$')
TIME_KEYS = {
    "time", "t_nodes", "t_conv", "t_total", "t_K", "t_H", "total.time",
    "total.time_init", "res.time", "shapes.seconds", "filtB.shapes.secs", "filtB.time",
    *("times." + s for s in ("scalars_gap", "scalars_exc", "n0", "law", "C", "gram_gap", "gram_exc")),
}


class Failure(ValueError):
    pass


def need(test, why):
    if not test:
        raise Failure(why)


def unique(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "duplicate JSON key " + k)
        out[k] = v
    return out


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def index(rows, name="id"):
    result = {r[name]: r for r in rows}
    need(len(result) == len(rows), "duplicate " + name)
    return result


def volatile_lines(a, b):
    """Match the same syntax, with only nonnegative durations changed."""
    need(NUMBER.split(a) == NUMBER.split(b), "non-numeric log difference")
    count = 0
    for m, n in zip(NUMBER.finditer(a), NUMBER.finditer(b), strict=True):
        if m[0] == n[0]:
            continue
        lead = a[max(0, m.start()-36):m.start()]
        need(TIME_HEAD.search(lead) or re.match(rb"\s?s\b", a[m.end():m.end()+3]),
             "unlabelled log change " + repr(lead))
        need(0 <= float(m[0]) < math.inf and 0 <= float(n[0]) < math.inf, "bad time")
        count += 1
    return count


def durations(a, b, path=""):
    if type(a) is type(b) and a == b:
        return 0
    if isinstance(a, list) and isinstance(b, list):
        need(len(a) == len(b), "array size changed")
        return sum(durations(x, y, path) for x, y in zip(a, b))
    if isinstance(a, dict) and isinstance(b, dict):
        need(a.keys() == b.keys(), "JSON fields changed")
        return sum(durations(a[k], b[k], (path + "." if path else "") + k) for k in a)
    if path == "log" and isinstance(a, str) and isinstance(b, str):
        return volatile_lines(a.encode(), b.encode())
    need(path in TIME_KEYS, "non-time JSON change " + path)
    need(all(type(v) in (float, int) and 0 <= v < math.inf for v in (a, b)), "bad time")
    return 1


def time_only(p, a, b):
    # Compare every non-numeric byte as well, including whitespace and keys.
    need(NUMBER.split(a) == NUMBER.split(b), "syntax changed " + p)
    if p.endswith((".json", ".jsonl")):
        parse = lambda value: json.loads(value, object_pairs_hook=unique)
        if p.endswith(".jsonl"):
            n = durations(list(map(parse, a.splitlines())), list(map(parse, b.splitlines())))
        else:
            n = durations(parse(a), parse(b))
        raw = sum(x != y for x, y in zip(NUMBER.findall(a), NUMBER.findall(b), strict=True))
        need(n == raw, "unclassified numeric change " + p)
    else:
        n = volatile_lines(a, b)
    need(n > 0, "missing time difference " + p)
    return n


def check_run(a, cfg, claims, mhash):
    need(a["manifest_sha256"] == mhash, "wrong validation manifest")
    need(a["program"] == "verify.py" and a["command"] == "validate" and
         a["versions"]["pinned_versions"] and a["result"] == "passed", "bad validation")
    need(a["mode"] == "full" and a["clean"] and a.get("complete") is True
         and not a["resume"] and not a["restricted"], "not a clean full run")
    steps = index(a["steps"])
    groups = {z["group"] for z in cfg.values()}
    need(len(groups) == 14 and groups == set(a["groups"]), "missing group")
    need({k for k, z in cfg.items() if z["kind"] != "generator"} == set(steps),
         "incomplete step set")
    ids = index(a["checks"])
    need(len(ids) == 527, "wrong check count")
    for g, summary in a["groups"].items():
        rows = [r for r in steps.values() if r["group"] == g]
        need(summary["result"] == "passed" and summary["steps_run"] == len(rows)
             and not any(summary[k] for k in ("steps_failed", "checks_failed",
                 "not_recomputed", "stored_results_of_other_groups")), "coverage " + g)
        need(summary["checks"] == sum(k.startswith(g + ".") for k in ids), "check count " + g)
        need(summary["peak_megabytes"] == max(t["peak_megabytes"] for t in rows), "RSS " + g)
    target = claims["claims"] | claims["printed"]
    need(len(target) == 430 and target.keys() <= ids.keys(), "incomplete claim set")
    labels = set(re.findall(r"\\label\{([^}]+)\}", "\n".join(
        p.read_text() for p in (ROOT / "paper").rglob("*.tex"))))
    for k, item in ids.items():
        need(item["ok"] is True, "failed check " + k)
        if k not in target:
            need(item["relation"] == "is" and item["claimed"] == "true", "logical test " + k)
            continue
        q = target[k]
        need(item["claimed"] == q["value"] and item["relation"] == q.get("relation", "prints as")
             and q["text"] == item["text"] and q["paper"] == item["paper"]
             and Fraction(q["value"]) == Fraction(q["rational"]), "target mismatch " + k)
        need(all(p.strip().split()[0] in labels for p in item["paper"].split(",")), "label " + k)
    return steps

def validate_reports(a, r, conf, claims, files, release, orig):
    steps = check_run(a, conf, claims, orig)
    need(r["manifest_sha256"] == release and r["command"] == "regenerate" and
         r["result"] == "passed" and r["versions"] == a["versions"], "bad regeneration")
    data = index(r["steps"])
    need(data.keys() == conf.keys() and r["groups"].keys() == a["groups"].keys(), "missing step")
    stored = {k[13:] for k, v in files.items() if v["role"] == "stored"}
    hashes = {k[13:]: v["sha256"] for k, v in files.items() if k.startswith("certificates/")}
    generated = {}
    owners = {}
    for k, row in data.items():
        spec = conf[k]
        need(row["result"] == "passed" and row["exit"] == 0 and
             all(row[name] == spec[name] for name in ("id", "kind", "group")), "step " + k)
        need(row["outputs"].keys() == set(spec["outputs"]), "output mismatch " + k)
        need(not (row["outputs"].keys() & owners.keys()), "duplicate output")
        owners.update({p: k for p in row["outputs"]})
        if k in steps:
            need(row == steps[k], "step changed during regeneration " + k)
            generated.update(row["outputs"])
    need(set(generated) == stored and len(stored) == 367 and len(owners) == 369,
         "incomplete stored results")
    hashes.update(generated)
    for k, z in conf.items():
        paths = sorted(set([z["script"]] + z["code"] + z["inputs"]) - set(z["outputs"]))
        need(set(paths) <= hashes.keys(), "unknown input " + k)
        obj = [z["script"], z["args"], z["env"], [(p, hashes[p]) for p in paths]]
        need(data[k]["basis"] == hashlib.sha256(json.dumps(obj).encode()).hexdigest(),
             "wrong step basis " + k)
    records = index(r["outputs"], "file")
    need(records.keys() == owners.keys(), "missing comparison")
    for p, k in owners.items():
        item = records[p]
        need(item["step"] == k and item["group"] == conf[k]["group"]
             and item["verdict"] in ("identical", "equal up to timing", "equal within tolerance"),
             "bad comparison " + p)
    for g, s in r["groups"].items():
        counts = Counter(j["verdict"] for j in records.values() if j["group"] == g)
        need(s["verdicts"] == dict(counts) and not s["steps_failed"] and s["result"] == "passed",
             "regeneration summary " + g)
    return data, records, hashes


def check_negatives(a, n, release):
    need(n["command"] == "controls" and n["manifest_sha256"] == release and
         n["versions"] == a["versions"] and n["unaltered_passes"] is True and
         n["result"] == "passed", "bad controls")
    tests = n["controls"]
    cases = index([t for t in tests if t["group"] != "integrity"], "group")
    need(len(tests) == 17 and set(cases) == set(a["groups"]), "missing controls")
    for g, path, what, _, steps, expected, message in controls.CONTROLS:
        z = cases[g]
        need(z["ok"] and z["integrity_accepts_the_copy"] and z["exit"] == 1
             and z["file"] == path and z["steps"] == steps and z["altered"] == what
             and z["expected"] == (expected or message), "incorrect attack " + g)
        if expected:
            need(any(v.split(":")[0] in expected for v in z["violated"]), "wrong violation " + g)
        else:
            # The runner compares the full line, then retains just its last
            # 600 characters. Check the actual exception and its operands.
            need(steps == ["L1.verify3"] and len(z["stopped"]) == 1, "wrong failed step")
            tail = z["stopped"][0]
            m = re.fullmatch(r"AssertionError: \('data/l1fin/deep80/b1_0_0\.npz', "
                r"\('mu', 0, 0\.0025, 1\.0\), (?:np\.float64\()?([0-9.]+)\)?, ([0-9.]+)\)",
                z["reason"])
            need(m and tail.endswith(m[0]) and "/l1fin/verify3.py" in tail
                 and "in claims_leaf" in tail and Fraction(m[1]) < Fraction(m[2])
                 and re.search(message.split(": ", 1)[1], tail), "wrong failure " + g)
    bad = {z["altered"]: z for z in tests if z["group"] == "integrity"}
    for kind, reason in {
        "changed file": "changed: certificates/data/refaudit/approx.json",
        "missing file": "missing: certificates/steps.json",
        "additional file": "not in the manifest: certificates/data/extra.json",
    }.items():
        z = bad[kind]
        need(z["ok"] and z["exit"] == 1 and z["reason"] == reason, "wrong integrity rejection " + kind)


def originals(folder, a, files, release):
    if a["manifest_sha256"] == release:
        return release
    # The archived clean run predates the new empty-directory requirement in
    # the mutation tool. No other change, even to a comment, is accepted.
    old = folder / "core" / "MANIFEST.json"
    code = folder / "core" / "controls.py"
    need(digest(old) == OLD == a["manifest_sha256"], "unexpected historical run")
    hist = read(old)
    need(hist.keys() == files.keys() and hist["README"] == files["README"]
         and hist["files"].keys() == files["files"].keys(), "historical schema")
    need([k for k in files["files"] if files["files"][k] != hist["files"][k]] == [GUARD]
         and hist["files"][GUARD]["sha256"] == digest(code), "guard-only change")
    second = read(folder / "report-final-manifest.json")
    need(second["resume"] and not second["clean"] and not second["restricted"]
         and second["manifest_sha256"] == release and second["mode"] == "full"
         and all(second[k] == a[k] for k in ("steps", "checks", "groups", "result", "versions")),
         "unequal final recheck")
    print("Historical guard change only. All steps, checks and versions identical.")
    return OLD


def check_raw(tree, a, data, records, hashes, strict):
    for p, h in hashes.items():
        if p.startswith(("data/", "code/")):
            need((tree / p).is_file() and digest(tree / p) == h, "wrong raw file " + p)
    changed = 0
    for p, z in records.items():
        k = z["step"]
        if data[k]["kind"] == "generator":
            # Regeneration restores the distributed input before returning.
            need(data[k]["outputs"][p] == hashes[p] and z["verdict"] == "identical",
                 "generator differs, keep the generated candidate separately " + p)
        verdict, detail = compare.files(str(CERT / p), str(tree / p), p)
        need(verdict == z["verdict"] and detail == z["detail"], "unreproducible comparison " + p)
        if strict and verdict != "identical":
            need(verdict == "equal up to timing", "tolerance needed " + p)
            changed += time_only(p, (CERT / p).read_bytes(), (tree / p).read_bytes())
    passed = {x["id"] for x in a["steps"]}
    results = []
    for group in a["groups"]:
        rows, used = check.run(group, str(tree), str(CERT), passed)
        need(set(used) <= hashes.keys(), "unknown file used by " + group)
        results.extend(rows)
    need(results == a["checks"], "exact comparison replay mismatch")
    print("Raw files and all 527 comparisons replayed.")
    if strict:
        print("Strict comparison OK. Changed durations", changed, "numeric tolerances used 0")


def replay_archived(folder, a, data, records, hashes, strict):
    import shutil
    overlay = folder / "recomputed"
    changed = {p for p, z in records.items() if z["verdict"] != "identical"}
    need(changed == {str(p.relative_to(overlay)) for p in overlay.rglob("*") if p.is_file()},
         "wrong set of archived changes")
    with tempfile.TemporaryDirectory(prefix="replay170-") as tmp:
        tree = Path(tmp)
        for p in hashes:
            if not p.startswith(("data/", "code/")):
                continue
            dst = tree / p
            dst.parent.mkdir(exist_ok=True, parents=True)
            src = (overlay if p in changed else CERT) / p
            shutil.copyfile(src, dst)
        check_raw(tree, a, data, records, hashes, strict)


def suite(a, r, conf, claims, files, release, orig, negatives):
    def reject(expected, f):
        try:
            f()
        except Failure as err:
            need(expected in str(err), "unrelated error " + str(err))
            print("REJECTED", str(err))
        else:
            raise Failure("accepted mutation " + expected)
    def attack(key, mutate, reason):
        z = copy.deepcopy(a if key == "v" else r)
        mutate(z)
        reject(reason, lambda: validate_reports(z if key == "v" else a,
            r if key == "v" else z, conf, claims, files, release, orig))
    attack("v", lambda z: z["steps"].pop(), "incomplete step set")
    attack("v", lambda z: z["checks"].append(z["checks"][0]), "duplicate id")
    attack("v", lambda z: z.update(resume=True), "not a clean full run")
    attack("r", lambda z: z["outputs"].pop(), "missing comparison")
    attack("r", lambda z: next(s for s in z["steps"] if s["kind"] == "generator").update(
        basis="0"*64), "wrong step basis")
    reject("non-time JSON change", lambda: time_only("test.json", b'{"t":1}', b'{"t":2}'))
    reject("unlabelled log change", lambda: time_only("test.log", b"e=1 time 2", b"e=3 time 4"))
    if negatives is not None:
        z = copy.deepcopy(negatives)
        next(row for row in z["controls"] if row["group"] == "reference")["violated"] = []
        reject("wrong violation reference", lambda: check_negatives(a, z, release))
        z = copy.deepcopy(negatives)
        next(row for row in z["controls"] if row["group"] == "localization")["stopped"][0] = "AssertionError"
        reject("wrong failure localization", lambda: check_negatives(a, z, release))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="directory with reports and optional recomputed/ overlay")
    parser.add_argument("--tree", type=Path, help="work/tree of the clean run, instead of overlay")
    parser.add_argument("--allow-tolerance", action="store_true", help="permit declared comparison tolerances")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    folder = args.folder
    need(not manifest.compare(str(ROOT)), "distribution does not match manifest")
    release = digest(CERT / "MANIFEST.json")
    files = read(CERT / "MANIFEST.json")
    claims = read(CERT / "claims.json")
    conf = index(read(CERT / "steps.json")["steps"])
    need(Counter(z["kind"] for z in conf.values()) ==
         {"decisive": 116, "cross-check": 47, "generator": 2}, "step classifications")
    a = read(folder / "report-validate-full.json")
    r = read(folder / "report-regenerate.json")
    orig = originals(folder, a, files, release)
    data, records, hashes = validate_reports(a, r, conf, claims, files["files"], release, orig)
    print("COVERAGE OK 14 groups, 163 validation steps, 2 generators, 165 dependency digests")
    print("OUTPUTS", dict(Counter(z["verdict"] for z in records.values())))
    if args.tree:
        check_raw(args.tree, a, data, records, hashes, not args.allow_tolerance)
    else:
        replay_archived(folder, a, data, records, hashes, not args.allow_tolerance)
    negatives = read(folder / "report-controls.json")
    check_negatives(a, negatives, release)
    print("MUTATIONS OK 14 targeted, 3 integrity, positive baseline")
    if args.self_test:
        suite(a, r, conf, claims, files["files"], release, orig, negatives)
    print("CERTIFICATE REPORTS OK", release)


if __name__ == "__main__":
    main()
