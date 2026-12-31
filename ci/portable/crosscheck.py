"""Independently read two fresh validations and two auxiliary calculations.

This measures strict file identity and never equates it with validation.
An auxiliary result is not a replacement for the published input.
"""
from pathlib import Path
import os
import sys
import tempfile
sys.path.insert(0, str(Path(__file__).resolve().parent))
import record as r
from record import need, digest, read, save, audit, exact
from l1 import certify


def measure(a, b, paths):
    differences = {}
    for p in sorted(paths):
        left, right = (a/p).read_bytes(), (b/p).read_bytes()
        if left == right:
            continue
        verdict, detail = audit.compare.files(str(a/p),str(b/p),p)
        item = dict(left=digest(a/p), right=digest(b/p), verdict=verdict, detail=detail,
                    strict_match=False)
        if verdict == "equal up to timing":
            try:
                item["time_fields"] = audit.time_only(p, left, right)
                item["strict_match"] = True
            except (audit.Failure, ValueError, UnicodeError) as e:
                item["error"] = str(e)
        differences[p] = item
    failures = sum(not z["strict_match"] for z in differences.values())
    return dict(total=len(paths), byte_identical=len(paths)-len(differences),
                strict_mismatches=failures, strict_match=failures == 0, differences=differences)


def pair(primary, supplement, dest, tag):
    report = r.full(primary)
    rows = r.refined(supplement)
    tree = primary / "tree"
    other = supplement / "tree"
    versions = read(supplement/"steps.json")["versions"]
    for info in (versions, report["versions"]):
        want = {"apple":("Darwin","arm64","accelerate"), "linux":("Linux","x86_64","scipy-openblas")}[tag]
        need((info["system"],info["machine"],info["blas"].split()[0]) == want, "unexpected host")
        need(info["flint"]=="3.6.0" and info["python"].startswith("3.12."), "versions")
    need(certify(tree) == read(primary/"l1.json"), "L1 record")
    test = exact.verify(other, r.CERT)
    need(test == read(supplement/"exact.json"), "rational replay")
    # Only the two input-independent cover logs come from the full run on the same host.
    with tempfile.TemporaryDirectory() as tmp:
        overlay = Path(tmp)
        r.select(other, overlay, r.SUPPORT | r.PAIR.keys())
        r.select(tree, overlay, r.COVERS)
        checks = r.replay(overlay, ["reference","auxiliary"], set(rows) | {"ref.cover0","ref.cover1"},
                          r.SUPPORT | r.PAIR.keys() | r.COVERS)
    failed = [z["id"] for z in checks if z["ok"] is not True]
    save(dest / (tag+"-supplementary-checks.json"),
         dict(scope="supplementary substitution diagnostic only", checks=checks,
              failed=failed, substitution_passed=not failed, exact=test))
    need(len(r.index(checks)) == 146, "supplementary group coverage")
    # The literal inclusion test and the rounding test are different statements.
    # Require the fixed input to pass all 527 checks, including literal inclusion.
    # Never authorize the refined witness as a substitute if any of the 146 fail.
    need("reference.table-m_star" in r.index(checks), "missing literal diagnostic")
    need(r.index(checks)["reference.table-m_star"]["ok"] == test["literal_containment"],
         "literal diagnostic disagrees with exact arithmetic")
    # These are two different decisions. Record the full, unfiltered list of
    # failed predicates. A successful measurement never approves a substitution.
    if failed:
        print("::warning::" + tag + " supplementary substitution REJECTED by " + ", ".join(failed))
    return report, failed


def compare(first, second, dest):
    r.baseline()
    dest.mkdir()
    tests, failed, raw = {}, {}, {}
    for tag in ("linux","apple"):
        primary, supplement = first/tag, second/tag
        for path, mode in ((primary, "validate"), (supplement, "generate")):
            need((path/"origin.txt").read_text().splitlines() ==
                 [os.environ[k] for k in ("TARGET_SHA","TARGET_TREE","WORKFLOW_SHA",
                                           "GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")] + [mode, tag],
                 "run identity")
        full, failed[tag] = pair(primary, supplement, dest, tag)
        tests[tag] = r.index(full["checks"])
        raw[tag+"-published"] = measure(r.CERT, primary/"tree", r.FRESH)
    for name in r.PAIR:
        need((second/"linux/tree"/name).read_bytes() == (second/"apple/tree"/name).read_bytes(),
             "fresh generator mismatch " + name)
    need(tests["linux"].keys() == tests["apple"].keys(), "claim set")
    changed = {}
    for key, left in tests["linux"].items():
        right = tests["apple"][key]
        need({k:v for k,v in left.items() if k != "found"} ==
             {k:v for k,v in right.items() if k != "found"}, "different claim " + key)
        if left["found"] != right["found"]:
            changed[key] = [left["found"], right["found"]]
    raw["linux-apple"] = measure(first/"linux/tree", first/"apple/tree", r.FRESH)
    raw["supplementary-linux-apple"] = measure(second/"linux/tree", second/"apple/tree", r.SUPPORT)
    for label, item in raw.items():
        if not item["strict_match"]:
            print(f"::warning::{label} failed strict raw identity ({item['strict_mismatches']} differences)")
    save(dest/"identity.json", dict(
         published_inputs_validated=True,
         same_supplementary_witnesses=True,
         supplementary_substitution_passed=all(not ids for ids in failed.values()),
         strict_raw_match={key: item["strict_match"] for key,item in raw.items()},
         historical_generator_reproduction="not established"))
    save(dest/"comparison.json", dict(manifest=r.MANIFEST, published_checks_per_platform=527,
         controls_per_platform=17, changed_displays=changed, measured=raw, refined_pair=r.PAIR,
         rejected_substitution=failed, historical_generator_reproduction_claimed=False))
    lines = ["## Published input validation on Linux and macOS",
             "**Historical reproduction remains unestablished. No replacement is approved.**",
             "Each fresh run passed 527 comparisons and 17 controls on the unchanged distribution.",
             f"Different displayed results among the 527 checks: {len(changed)}.",
             "Both new high-precision input files agree byte for byte across the two platforms.",
             "The refined mass enclosure lies strictly in the rounding cell of the printed decimal.",
             "This is separate from replay of the historical generators."]
    for name, result in raw.items():
        lines.append(f"- {name} has {result['strict_mismatches']} strict discrepancies among {result['total']} outputs.")
    for name, ids in failed.items():
        if ids:
            lines.append(f"- {name} substitution REJECTED by " + ", ".join(ids))
    lines.append("This job does not clear the original failed archive job or assert external mathematical acceptance.")
    text = "\n\n".join(lines)+"\n"
    print(text)
    (dest/"REPORT.md").write_text(text)
    r.baseline()


if __name__ == "__main__":
    compare(*map(Path,sys.argv[1:]))
