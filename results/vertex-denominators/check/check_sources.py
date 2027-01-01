#!/usr/bin/env python3
"""Verify the bundled versions of Parker's two proofs against Git blob IDs.
No download, writes or Git installation required. Python 3.9+.
"""
from pathlib import Path
from hashlib import sha1

ORIGIN = "https://github.com/Mind37/queens-vertex-denominators/tree/908bbcfe158210450c9df74a4e85bd8ad8b0e47b/lean"
BLOBS = {9: "246862927e5b4c6d461cc6d8bf8ace8da58a8eda",
         11: "0092327ef89d76efb8bd6496c1164fe4bbf0525e"}
MODULES = b"""import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
"""

def original(raw):
    if raw.count(MODULES) != 1:
        raise ValueError("Unexpected imports")
    return raw.replace(MODULES, b"import Mathlib\n")

def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

if __name__ == "__main__":
    print(ORIGIN)
    for n, expected in BLOBS.items():
        path = Path(__file__).resolve().parents[1] / "lean" / f"Queens{n}Vertex.lean"
        data = original(path.read_bytes())
        if git_blob(data) != expected:
            raise SystemExit(f"Source mismatch after import restoration in {path.name}")
        if git_blob(data + b" ") == expected:
            raise SystemExit("Corruption control failed")
        print(f"{path.name} reconstituted Git blob {expected} OK")
    print("Both match after restoring the single import. One-byte changes detected.")
