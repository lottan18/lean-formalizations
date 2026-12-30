#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build Progressions Progressions.Obstruction Maynard
lake env lean LatticeExample.lean
lake env lean Audit.lean
