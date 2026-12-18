#!/bin/sh
set -eu
cd "$(dirname "$0")"
if test -n "${LEAN_BIN:-}"; then PATH="$LEAN_BIN:$PATH"
elif test -x "$HOME/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean"; then
  PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.0/bin:$PATH"
fi
export PATH
LIB_ROOT=${LIB_ROOT:-"$PWD/.lake/packages"}
test -d "$LIB_ROOT/mathlib/.lake/build/lib/lean" || {
  echo "Provide the parent directory of the prebuilt mathlib specified in README.md."
  exit 2
}
work=$(mktemp -d "${TMPDIR:-/tmp}/check-bilateral.XXXXXXXX")
export LEAN_PATH="$work:$(printf '%s:' "$LIB_ROOT"/*/.lake/build/lib/lean)"
export LEAN_NUM_THREADS=2
lean --version
for file in PathDraw PureLottery Contact BlockPricing BudgetEnvelope Guard Closure; do
  lean -DwarningAsError=true -o "$work/$file.olean" "$file.lean"
  leanchecker -v "$file"
done
if test "${FULL_REPLAY:-0}" = 1; then
  leanchecker --fresh -v Closure
fi
