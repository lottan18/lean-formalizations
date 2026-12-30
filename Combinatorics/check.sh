#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build Early
lake env lean Audit.lean
