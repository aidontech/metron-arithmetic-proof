#!/usr/bin/env bash
# Checks this repository with the Lean version pinned in lean-toolchain:
#   1. the files are the published ones (SHA256SUMS);
#   2. Proof.lean is accepted, with no sorry and only Lean's three standard axioms;
#   3. Control.lean, which has one law changed on purpose, is rejected.
set -euo pipefail
cd "$(dirname "$0")"

fail() { echo "FAILED: $*" >&2; exit 1; }

command -v lean >/dev/null 2>&1 || fail "lean not found. Install elan: https://github.com/leanprover/elan"
command -v sha256sum >/dev/null 2>&1 || fail "sha256sum not found"

echo "Lean: $(lean --version)"
sha256sum --check --quiet SHA256SUMS || fail "a file differs from SHA256SUMS"
echo "Files: match SHA256SUMS"

echo
echo "1/2  Proof.lean (must be accepted)"
start=$EPOCHREALTIME
if ! lean Proof.lean > proof_output.txt 2>&1; then
    grep -E "error" proof_output.txt | head -20 >&2 || true
    fail "Lean rejected Proof.lean (full output in proof_output.txt)"
fi
elapsed=$(awk -v a="$start" -v b="$EPOCHREALTIME" 'BEGIN { printf "%.1f", b - a }')
grep -q "sorryAx" proof_output.txt && fail "the proof depends on sorry"
axiom_lines=$(grep -c "depends on axioms" proof_output.txt || true)
[ "$axiom_lines" -eq 6 ] || fail "expected 6 axiom reports, found $axiom_lines"
while IFS= read -r line; do
    axioms=$(printf '%s\n' "$line" | sed -E 's/.*\[(.*)\].*/\1/' | tr -d ' ' | tr ',' '\n' | LC_ALL=C sort | paste -sd' ' -)
    [ "$axioms" = "Classical.choice Quot.sound propext" ] \
        || fail "unexpected axioms in: $line"
    echo "  $line"
done < <(grep "depends on axioms" proof_output.txt)
echo "Accepted in ${elapsed} s. Six theorems, no sorry, only the three standard axioms."

echo
echo "2/2  Control.lean (must be rejected)"
if lean Control.lean > control_output.txt 2>&1; then
    fail "Lean accepted Control.lean, but one law in it is wrong"
fi
errors=$(grep -c "error" control_output.txt || true)
echo "Rejected, with ${errors} error line(s) (see control_output.txt)."

echo
echo "OK"
