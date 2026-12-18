#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -f "$out"/*.out
rmdir "$out"' EXIT
python_exe="${PYTHON:-python3}"
"$python_exe" -B -c 'import sys
assert __debug__ and sys.version_info >= (3,9)
print(sys.version.split()[0])'
for program in check_ears check_signs check_bridge
do
    "$python_exe" -B "$program.py" > "$out/$program.out"
    cmp "$program.out" "$out/$program.out"
    printf "%s\n" "$program verified"
done
