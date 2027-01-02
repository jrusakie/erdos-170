#!/bin/bash
# One stage of the verification on a standard GitHub-hosted runner.
#
# review/run.py performs the stage. This script installs the pinned Lean release
# and Python packages, restores the working directory left by the earlier jobs of
# the same run, and packs the directory for the next job. Everything restored is
# first compared with the SHA-256 digest that the earlier job reported.
set -euo pipefail
umask 077
case "$STAGE" in lean|independent|arithmetic|fresh|close) ;; *) exit 20;; esac
[[ "$GITHUB_SHA" =~ ^[0-9a-f]{40}$ && "$GITHUB_RUN_ID" =~ ^[1-9][0-9]*$ ]] || exit 23
[[ "$(uname -sm)" = 'Linux x86_64' ]] || exit 23
# The same absolute paths in every job. The records name them.
area="$RUNNER_TEMP/erdos170"
work="$area/work"
python="$area/numeric/bin/python"
digest() { sha256sum "$1" | cut -d ' ' -f 1; }
matches() { printf '%s  %s\n' "$1" "$2" | sha256sum --strict --quiet -c -; }
packages() {
  python3.12 -m venv "$area/$1"
  "$area/$1/bin/python" -m pip install --quiet --disable-pip-version-check --no-cache-dir \
    --require-hashes --only-binary=:all: -r "$2"
  "$area/$1/bin/python" -m pip check
}
case "$1" in
  prepare)
    mkdir "$area"
    for entry in ${STATES:-}; do
      file="$RUNNER_TEMP/states/state-${entry%%:*}.tar.zst"
      matches "${entry#*:}" "$file"
      tar --zstd -xpf "$file" -C "$area"
      rm "$file"
      printf 'Restored the working directory of %s\n' "${entry%%:*}"
    done
    if [[ "$STAGE" != arithmetic ]]; then
      read -r hash name < <(python3.12 -IBc 'import json,sys
d=json.load(open(sys.argv[1]))["linux"]
print(d["sha256"],d["distribution"])' review/spec/distributions.json)
      curl --fail --silent --show-error --location --retry 4 --proto '=https' -o "$area/$name" \
        "https://github.com/leanprover/lean4/releases/download/v4.36.0/$name"
      matches "$hash" "$area/$name"
      tar --zstd -xf "$area/$name" -C "$area"
      rm "$area/$name"
      python3.12 -IB review/platform_probe.py --directory "$area"
    fi
    packages numeric certificates/requirements.txt
    [[ "$STAGE" != independent ]] || packages document paper/requirements.txt
    df -h "$area"
    ;;
  run)
    options=(--work "$work" --commit "$GITHUB_SHA" --run "$GITHUB_RUN_ID" --jobs "$(nproc)" --memory 9200)
    case "$STAGE" in
      lean) options+=(--toolchain "$area/lean-4.36.0-linux");;
      independent) options+=(--document-python "$area/document/bin/python");;
    esac
    latest() { ls -t "$work/trace/$STAGE/"*.log 2>/dev/null | head -n 1 || true; }
    "$python" -IBu review/run.py "$STAGE" "${options[@]}" &
    driver=$!
    minutes=0
    while sleep 60 && kill -0 "$driver" 2>/dev/null; do
      minutes=$((minutes+1))
      (( minutes % 5 == 0 )) || continue
      log=$(latest)
      [[ -z "$log" ]] || printf 'Progress · %s · %s\n' "$(basename "$log" .log)" "$(tail -n 1 "$log" | cut -c 1-200)"
    done
    if ! wait "$driver"; then
      log=$(latest)
      [[ -z "$log" ]] || { printf 'Last lines of %s\n' "$(basename "$log")"; tail -n 40 "$log" | sed 's/^/| /'; }
      exit 21
    fi
    ;;
  save)
    out="$RUNNER_TEMP/out"
    record="erdos170-$STAGE.tar.gz"
    mkdir "$out"
    cp "$work/packs/$record" "$out/$record"
    printf 'hash=%s\n' "$(digest "$out/$record")" >> "$GITHUB_OUTPUT"
    printf 'Record SHA-256 %s\n' "$(digest "$out/$record")"
    if [[ "$STAGE" != close ]]; then
      # The pax format keeps fractions of a second in the modification times,
      # which the close stage compares with the recorded compilation times.
      state="$out/state-$STAGE.tar.zst"
      tar --format=posix --use-compress-program='zstd -T0 -3' -cf "$state" -C "$area" work
      printf 'state=%s\n' "$(digest "$state")" >> "$GITHUB_OUTPUT"
      ls -l "$state"
    fi
    ;;
  *) exit 22;;
esac
