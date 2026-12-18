"""Check the source hashes, execute all rational certificates and compare their output."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROGRAMS = ("downward_example", "scalar_check", "low_return_check", "two_step")

def verify_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        if not path.resolve().is_relative_to(ROOT) or name in seen:
            raise SystemExit(f"Invalid manifest entry {name}")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Digest mismatch for {name}")
        seen.add(name)
    for p in PROGRAMS:
        if not {f"code/{p}.py", f"code/expected/{p}.txt"} <= seen:
            raise SystemExit(f"Manifest incomplete for {p}")

def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled")
    verify_files()
    for p in PROGRAMS:
        result = subprocess.run(
            [sys.executable, "-IBS", "-X", "utf8", str(ROOT / "code" / f"{p}.py")],
            cwd=ROOT, capture_output=True, encoding="utf-8", check=False
        )
        if result.returncode:
            print(result.stderr, file=sys.stderr)
            raise SystemExit(f"Certificate failed in {p}")
        target = (ROOT / "code" / "expected" / f"{p}.txt").read_text(encoding="utf-8")
        if result.stdout != target:
            raise SystemExit(f"Unexpected output from {p}\n{result.stdout}")
        print(f"\n{p}.py\n{result.stdout}", end="")
    print("\nSource hashes and arithmetic certificates agree. See README.md for the written and Lean proofs.")

if __name__ == "__main__":
    main()
