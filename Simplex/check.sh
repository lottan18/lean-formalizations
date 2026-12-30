#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build LottTheorems
lake env lean Audit.lean
