#!/bin/sh
# Rebuild from the archived source after fetching its pinned dependencies.
set -eu
cd "$(dirname "$0")/squares_lean"
: "${LEAN_NUM_THREADS:=1}"
export LEAN_NUM_THREADS
python3 - <<'PY'
import hashlib, json
from pathlib import Path
manifest = json.loads(Path('verification.json').read_text())
expected = manifest['source_sha256']
files = [*Path('.').glob('*.lean'), *Path('Squares').glob('*.lean'), *Path('ExternalPNT').glob('*.lean')]
if {str(p) for p in files} != set(expected):
    raise SystemExit('Project Lean file set differs from the archived manifest.')
for name,digest in expected.items():
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit('File changed since the archived audit: '+name)
print('All', len(expected), 'Lean files match the archived SHA-256 hashes.')
PY
lean --version
lake build
lake build +Mathlib.Data.Nat.Nth +Mathlib.Data.Nat.PrimeFin
lake env lean Audit.lean
lake env lean ../PaperStatements.lean
lake env lean ../ManuscriptTail.lean
