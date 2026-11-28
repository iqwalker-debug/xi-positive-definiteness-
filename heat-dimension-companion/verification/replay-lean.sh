#!/usr/bin/env bash
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply the path to the pinned Mathlib checkout}"
pin=f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git rev-parse HEAD)" = "$pin"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
echo "Mathlib $pin"
lake env lean --version
lake env bash -eu -o pipefail -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in HeatChecks HermiteRoots HermiteScale AnalyticBridges XiDecay FourierGram RadialWalk SpectralSign RadialSpectrum QuarticSpectrum QuarticMarginal QuarticDimension; do
    echo "Checking $module"
    lean -R "$2" -o "$1/$module.olean" "$2/$module.lean" | tee "$1/$module.log"
    if grep -Eq "sorryAx|declaration uses .sorry." "$1/$module.log"; then exit 1; fi
  done
' _ "$build" "$sources"
echo "All twelve modules passed."
