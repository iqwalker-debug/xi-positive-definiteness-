#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo 'c5624baf8c521b4484c0f0a878e64c9ecc59b7cb  PaperIX.lean' | while read -r expected file; do
  test "$(git hash-object "$file")" = "$expected"
done
lake update
lake exe cache get
lake env lean PaperIX.lean 2>&1 | tee lean.log
if grep -E 'sorryAx|declaration uses.*sorry' lean.log; then exit 1; fi
grep -Fx "'PaperIX.Theorem51.theorem_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]" lean.log
