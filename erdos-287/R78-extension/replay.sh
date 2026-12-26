#!/bin/sh
# Build only the extension. The base library must come from ../R78/check.py.
set -eu
cd "$(dirname "$0")"
: "${R78_LIB:?Set R78_LIB to the absolute path of the base replay lib directory}"
test -f "$R78_LIB/Erdos287/R78.olean"
if [ -z "${ERDOS287_MATHLIB_PATH:-}" ]; then
  ERDOS287_MATHLIB_PATH=$(cd ../R78 && python3 -B -c 'import check, os; print(os.pathsep.join(map(str, check.dependencies())))')
fi
lean --version | grep '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
D=$(mktemp -d "${TMPDIR:-/tmp}/r78-extension.XXXXXXXX")
echo "Build directory $D"
export LEAN_PATH="$D:$R78_LIB:$ERDOS287_MATHLIB_PATH"
build() {
    name=$1
    audit=$2
    echo "Checking $name"
    lean -j1 -s 131072 -o "$D/$name.olean" "$name.lean"
    lean -j1 -s 131072 "$audit.lean" > "$D/$name.log"
    cat "$D/$name.log"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$D/$name.log")" -eq "$3"
}
build Extended Audit 3
cd up
for f in Step*.lean; do
    last=${f#Step}
    last=${last%.lean}
    build "Step$last" "Audit$last" 5
done
test "$last" = 3290
lean -j1 -s 131072 Check64.lean
python3 -B inspect.py
