#!/bin/sh
# Build one or more independent theorem packages and audit their declarations.
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  set -- Vinogradov WeylSums Freiman Kneser RamseyFour KimMeans Kitaoka FunctionFieldInverse PolynomialSzemeredi FiniteTransference
fi
for name do
  case "$name" in
    Vinogradov|WeylSums|Freiman|Kneser|RamseyFour|KimMeans|Kitaoka|FunctionFieldInverse|PolynomialSzemeredi|FiniteTransference) ;;
    *) printf 'Unknown theorem package %s\n' "$name" >&2; exit 2 ;;
  esac
  (
    cd "$name"
    printf '\nChecking %s\n' "$name"
    lake exe cache get
    lake build
    lake env lean Audit.lean
  )
done
