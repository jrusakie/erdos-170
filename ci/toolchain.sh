#!/usr/bin/env bash
# Install only in a new GitHub runner directory. Both inputs are independently pinned.
set -euo pipefail
test "$#" = 1
test "$(uname -s)-$(uname -m)" = Linux-x86_64
mkdir "$1"
cd "$1"
root=$PWD
export ELAN_HOME=$root/elan-home
sha_elan=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
sha_lean=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
elan_archive=elan-x86_64-unknown-linux-gnu.tar.gz
lean_archive=lean-4.36.0-linux.tar.zst
download170() {
  local url=$1 file=$2 wanted=$3
  curl -fsSL --proto '=https' --proto-redir '=https' --retry 3 "$url/$file" -o "$file"
  printf '%s  %s\n' "$wanted" "$file" | sha256sum -c -
  printf 'SHA256 %s %s\n' "$file" "$wanted"
}
download170 https://github.com/leanprover/elan/releases/download/v4.5.0 "$elan_archive" "$sha_elan"
tar -xzf "$elan_archive" elan-init
./elan-init -y --no-modify-path --default-toolchain none
elan=$ELAN_HOME/bin/elan
"$elan" --version | grep -F 'elan 4.5.0'
download170 https://github.com/leanprover/lean4/releases/download/v4.36.0 "$lean_archive" "$sha_lean"
tar --zstd -xf "$lean_archive"
rm -- "$lean_archive" "$elan_archive"
"$elan" toolchain link pinned436 "$root/lean-4.36.0-linux"
prefix=$("$elan" run pinned436 lean --print-prefix)
test "$(realpath "$prefix")" = "$(realpath "$root/lean-4.36.0-linux")"
for tool in lean lake leanchecker leanexport nanoda_bin; do test -x "$prefix/bin/$tool"; done
"$prefix/bin/lean" --version | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
# Use the actual binaries for hashing and for the checks, independent of global overrides.
printf '%s\n' "$prefix/bin" >> "$GITHUB_PATH"
printf 'ELAN_HOME=%s\n' "$ELAN_HOME" >> "$GITHUB_ENV"
