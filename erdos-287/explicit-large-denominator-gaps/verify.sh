#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp ./replay.XXXXXX)
lake env python3 rebuild.py --jobs "${1:-4}" | tee "$log"
python3 check.py "$log"
