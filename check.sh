#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# By default, obtain both paths from the project's Lake configuration.
# A prepared environment can instead supply Lean and mathlib directly.
if [[ "${PREPARED_LEAN:-0}" != 1 ]]; then
  libpath="$(lake env printenv LEAN_PATH)"
  binpath="$(lake env printenv PATH)"
  export LEAN_PATH="$libpath"
  export PATH="$binpath"
fi
: "${LEAN_PATH:?Set up mathlib before starting the check}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p build
export LEAN_PATH="$PWD/build:$LEAN_PATH"
lean --version | tee build/version.log
modules=(Honeycomb39 StatementCheck Density Rectangle Orbit Pattern Frequency
  FullTriangle TriangleParity Sweep SweepOrder SweepLabels SweepRank SweepCount ShortCount
  LensIntegral LensArea Area78 Bounds78 Consequences78 Statement78 Article78 Audit)
echo "Checking ${#modules[@]} modules with --trust=0"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)([^[:alnum:]_]|$)' ./*.lean; then
  echo 'Review forbidden proof shortcuts or external dependencies above.' >&2
  exit 1
fi
for name in "${modules[@]}"; do
  echo "Checking $name"
  lean --trust=0 -j"$LEAN_NUM_THREADS" -s 65536 -o "build/$name.olean" "$name.lean" 2>&1 | tee "build/$name.log"
done
# Check that each declared target has a report, and reject unexpected axioms.
# Some finite certificates use a proper subset of the three permitted axioms.
while read -r cmd kind target; do
  [[ "$cmd" == '#print' && "$kind" == axioms ]] || continue
  report="$(grep -F "'$target' " build/Audit.log)"
  case "$report" in
    "'$target' does not depend on any axioms") continue ;;
    "'$target' depends on axioms: ["*"]") ;;
    *) echo "Missing or malformed report for $target" >&2; exit 1 ;;
  esac
  deps="${report#*\[}"
  deps="${deps%\]}"
  for ax in ${deps//,/ }; do
    case "$ax" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Unexpected axiom: $ax in $target" >&2; exit 1 ;;
    esac
  done
done < Audit.lean
echo "Axiom audit passed for $(grep -c '^#print axioms ' Audit.lean) targets"
leanchecker -v "${modules[@]}" 2>&1 | tee build/replay.log
if [[ "${FRESH:-0}" == 1 ]]; then
  echo "Replaying Audit with all its imports in a fresh environment"
  leanchecker -v --fresh Audit 2>&1 | tee build/fresh.log
fi
echo 'Verified both scales, Cartesian windows, finite area and deficits, 25/26 <= alpha <= 77/78, and liminf missed >= 1/78.'
