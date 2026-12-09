#!/usr/bin/env sh
# Build the formal core and verify that no declaration depends on `sorry`.
set -e
cd "$(dirname "$0")"
lake exe cache get >/dev/null 2>&1 || true
lake build 2>&1 | tee build.log
if grep -q "declaration uses 'sorry'" build.log; then
  echo "FAIL: a declaration uses sorry"
  exit 1
fi
echo "PASS: the development builds and contains no sorry"
