#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [[ -n "${MATHLIB_ROOT:-}" ]]; then
  base="$(cd "$MATHLIB_ROOT" && pwd)"
  export LEAN_PATH="$base/.lake/build/lib/lean"
  for sub in "$base"/.lake/packages/*/.lake/build/lib/lean; do
    if [[ -d "$sub" ]]; then export LEAN_PATH="$LEAN_PATH:$sub"; fi
  done
fi
: "${LEAN_PATH:?Provide absolute Mathlib library paths or MATHLIB_ROOT}"
build="$(mktemp -d "${TMPDIR:-/tmp}/forecast.XXXXXXXX")"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in Market Monotone Bound Foresight Right Offer Policy FloorSlopes PriceDual PriceContact FloorData FloorLower FloorUpper FloorCases FloorTheorem FloorRoot IntenseData IntenseGap IntenseUpper Intense ContactSupport ContactPeak Contact PowersGrowth Powers Saving Long FeeCompare Household; do
  cp "$here/$mod.lean" .
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker --verbose "$mod"
done
leanchecker --fresh --verbose Household
echo "Household and all dependencies passed fresh kernel replay."
