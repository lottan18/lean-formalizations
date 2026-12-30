#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build TwoSquares
lake env lean Audit.lean
