#!/bin/sh
# Before calling this, set PATH for Lean 4.33.0 and LEAN_PATH for the pinned Mathlib.
set -eu
: "${LEAN_PATH:?set LEAN_PATH to the libraries of a Mathlib build}"
source_dir=$(CDPATH="" cd -- "$(dirname "$0")" && pwd)
build_dir=${1:-$(mktemp -d)}
mkdir -p "$build_dir"
build_dir=$(CDPATH="" cd -- "$build_dir" && pwd)
printf 'Proof build directory %s\n' "$build_dir"
for item in Renewal Upper Profile Equalizer PriceConstant; do
    cp "$source_dir/$item.lean" "$build_dir/"
done
cd "$build_dir"
export LEAN_PATH="$build_dir:$LEAN_PATH"
lean --version
for item in Renewal Upper Profile Equalizer PriceConstant; do
    lean -o "$item.olean" "$item.lean"
done
leanchecker --verbose Renewal Upper Profile Equalizer PriceConstant
leanchecker --fresh --verbose PriceConstant
