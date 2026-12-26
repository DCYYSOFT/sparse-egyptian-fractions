#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp)
lake env python3 rebuild.py --jobs "${1:-4}" | tee "$log"
python3 check.py "$log"
out=$(awk '/^Fresh output directory /{print $4}' "$log")
lake env bash -c 'LEAN_PATH="$PWD/$1:$LEAN_PATH" lean Statements.lean' _ "$out"
