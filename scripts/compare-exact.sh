#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for m in Challenge Solution; do
  cp "scripts/audit/Exact${m}.lean.txt" "$tmp/Exact${m}.lean"
  lake env lean "$tmp/Exact${m}.lean" > "$tmp/${m}.txt"
  test "$(grep -c '^TYPE ' "$tmp/${m}.txt")" -eq 27
  test "$(grep -c '^VALUE ' "$tmp/${m}.txt")" -eq 24
done
diff -u "$tmp/Challenge.txt" "$tmp/Solution.txt"
echo 'PASS: 27 exact types and 24 concrete values.'
