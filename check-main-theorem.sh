#!/usr/bin/env bash
set -euo pipefail

CDPATH= cd -- "$(dirname -- "$0")"

for file in MainStatements.lean VerifyAxioms.lean; do
  output=$(lake env lean "$file" 2>&1) || { printf '%s\n' "$output" >&2; exit 1; }
  printf '%s\n' "$output"
  if [[ "$output" == *'declaration uses `sorry`'* ]]; then
    printf 'Unfinished proof in %s\n' "$file" >&2
    exit 1
  fi
done
