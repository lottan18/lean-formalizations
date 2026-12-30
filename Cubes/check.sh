#!/bin/sh
# Run from anywhere with the pinned Lean toolchain available.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build LottTheorems
lake env lean Audit.lean
lake env lean CheckStatements.lean
