#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=${1:?"Pass the fresh build directory printed by check.sh"}
test -f "$root/Erdos287/ExtensionAudit.olean"
export LEAN_PATH="$root:${ERDOS287_MATHLIB_PATH:?Set the pinned dependency path first}"
lean -j1 -s 131072 --stdin <<'LEAN'
import Erdos287.ExtensionAudit
#print axioms Erdos287.R9.finite_R9
#print axioms Erdos287.R72.increment
#print axioms Erdos287.R72.finite_R72
#print axioms Erdos287.R72.frozen_statement
#print axioms Erdos287.R72.finite_extra_row
#check Erdos287.R72.extension_eq
#check Erdos287.R72.value_decimal
#check Erdos287.R72.rowLimit_eq
#check Erdos287.R72.row_decimal
#check Erdos287.R72.join_order
#check Erdos287.R72.gain
#print Erdos287.R72.finite_R72
#print Erdos287.R72.finite_extra_row
LEAN
