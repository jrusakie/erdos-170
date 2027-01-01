#!/bin/bash
# Single-stage mailbox for an isolated, single-job runner. The local worker
# checks the same immutable revision and executes only review/run.py for this
# stage. Paths, credentials, command strings and inputs are never accepted.
set -euo pipefail
umask 077
case "$STAGE" in lean|independent|arithmetic|fresh|close) ;; *) exit 20;; esac
[[ "$GITHUB_REPOSITORY" = jrusakie/erdos-170 ]] || exit 23
[[ "$GITHUB_ACTOR" = jrusakie && "$GITHUB_TRIGGERING_ACTOR" = jrusakie ]] || exit 23
[[ "$GITHUB_REF" = refs/heads/verification/edition-4 ]] || exit 23
[[ "$GITHUB_EVENT_NAME" = push && "$GITHUB_SHA" =~ ^[0-9a-f]{40}$ ]] || exit 23
[[ "$GITHUB_RUN_ID" =~ ^[1-9][0-9]*$ && "$GITHUB_RUN_ATTEMPT" =~ ^[1-9][0-9]*$ ]] || exit 23
[[ "$RUNNER_OS" = macOS && "$RUNNER_ARCH" = ARM64 ]] || exit 23
box="$ERDOS170_RELAY"
request="$GITHUB_SHA $GITHUB_RUN_ID $GITHUB_RUN_ATTEMPT $STAGE"
name="erdos170-$STAGE.tar.gz"
[[ -d "$box" && ! -L "$box" && -r "$box/expected" ]] || exit 23
[[ "$(cat "$box/expected")" = "$request" ]] || exit 23
case "$1" in
  start)
    [[ ! -e "$box/request" && ! -e "$box/receipt" ]] || exit 23
    printf '%s\n' "$request" > "$box/prepared"
    mv "$box/prepared" "$box/request"
    printf 'Requested %s at %s\n' "$STAGE" "$GITHUB_SHA"
    ;;
  observe)
    until [[ -e "$box/receipt" ]]; do
      [[ ! -e "$box/failed" ]] || { echo 'Verification stopped before approval'; exit 21; }
      if [[ -s "$box/status" ]]; then
        printf 'Progress %s\n' "$(head -c 230 "$box/status")"
      fi
      if (( SECONDS >= 13500 )); then
        echo 'Observation interval complete. The same computation continues.'
        exit 0
      fi
      sleep 20
    done
    echo 'Verification record available.'
    ;;
  collect)
    [[ ! -e "$box/failed" && -f "$box/receipt" && ! -L "$box/receipt" ]] || exit 23
    read -r hash < "$box/receipt"
    [[ "$hash" =~ ^[0-9a-f]{64}$ && -f "$box/$name" && ! -L "$box/$name" ]] || exit 23
    mkdir record
    cp "$box/$name" "record/$name"
    printf '%s  %s\n' "$hash" "record/$name" | shasum -a 256 -c -
    printf 'hash=%s\n' "$hash" >> "$GITHUB_OUTPUT"
    printf 'Record SHA-256 %s\n' "$hash"
    ;;
  *) exit 22;;
esac
