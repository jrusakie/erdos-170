"""Check the supplied historical records against an unmodified preprint checkout."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import argparse
import re
import subprocess
import sys
import tempfile
import zipfile

BUNDLE = "a30867503e952f69031dfd728034062a2eb3def9d9a211f3216f259f142068ca"
INDEX = "1a2e95a1ac55f766198a0c5de117b70996683c118994acac1ba395dfb0d0e671"
MANIFEST = "d80baf6136692b2e7705ff44d18630c0944514fd17fbd09a1a66b3ae03ba06ec"
TARGET = "b2b41f2e5a9de7dc0a283f394e9df7194c43fa28"
TREE = "5a0413791d862904691a5c0847f4a90152fa2330"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(subject, archive):
    require(__debug__ and sys.version_info >= (3, 12), "Python 3.12+ with assertions required")
    for arg, expected in (("HEAD", TARGET), ("HEAD^{tree}", TREE)):
        value = subprocess.check_output(["git", "rev-parse", arg], cwd=subject, text=True)
        require(value.strip() == expected, "source revision")
    subprocess.run([sys.executable, "-IB", "ci/facts.py", "check", "."],
                   cwd=subject, check=True, stdout=subprocess.DEVNULL)
    require(sha256((subject/"certificates/MANIFEST.json").read_bytes()).hexdigest() == MANIFEST,
            "certificate manifest")
    raw = (archive/"SHA256SUMS").read_bytes()
    require(sha256(raw).hexdigest() == INDEX, "archive inventory")
    items = {}
    for line in raw.decode().splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9._/-]+)", line)
        require(m is not None, "malformed entry")
        digest, name = m.groups()
        path = PurePosixPath(name)
        require(name not in items and not path.is_absolute() and ".." not in path.parts
                and str(path) == name, "unsafe or duplicate entry")
        items[name] = digest
    require(len(items) == 211, "incomplete inventory")
    f = archive/"records.zip"
    require(sha256(f.read_bytes()).hexdigest() == BUNDLE, "archive digest")
    with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(f) as z:
        require(sorted(z.namelist()) == sorted(items), "unexpected archive entries")
        for path, digest in items.items():
            b = z.read(path)
            require(sha256(b).hexdigest() == digest, "changed record " + path)
            p = Path(tmp)/path
            p.parent.mkdir(parents=True, exist_ok=True)
            with p.open("xb") as out:
                out.write(b)
        logs = subprocess.check_output([sys.executable, "-IB", "checks/audit_certificates.py",
                                        tmp, "--self-test"], cwd=subject, text=True)
    print(logs, end="")
    required = ("COVERAGE OK 14 groups, 163 validation steps, 2 generators, 165 dependency digests",
                "Raw files and all 527 comparisons replayed.",
                "Strict comparison OK. Changed durations 1132 numeric tolerances used 0",
                "MUTATIONS OK 14 targeted, 3 integrity, positive baseline",
                "CERTIFICATE REPORTS OK " + MANIFEST)
    require(all(line in logs.splitlines() for line in required), "incomplete replay")
    require(sum(s.startswith("REJECTED ") for s in logs.splitlines()) == 9, "reader self-tests")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "."], cwd=subject, check=True)
    print("Historical records verified against", TARGET)
    print("This is a strict replay of records. Fresh regeneration on other hardware remains unresolved.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("subject", type=Path)
    cli.add_argument("archive", type=Path)
    args = cli.parse_args()
    verify(args.subject.resolve(strict=True), args.archive.resolve(strict=True))
