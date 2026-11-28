#!/usr/bin/env bash
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?supply the pinned Mathlib checkout}" && pwd)
mathlib_pin=6dc31c12d6ffdc9a63ebddee67264ea348cc06f8
bochner_pin=3576537112413586da071d1aaf450fd109abe92d
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT

if [[ $# -gt 1 ]]; then
  bochner=$(cd "$2" && pwd)
else
  bochner="$build/upstream"
  git init -q "$bochner"
  git -C "$bochner" fetch -q --depth=1 https://github.com/mrdouglasny/bochner.git "$bochner_pin"
  git -C "$bochner" checkout -q --detach FETCH_HEAD
fi
test "$(git -C "$bochner" rev-parse HEAD)" = "$bochner_pin"
git -C "$bochner" diff --quiet HEAD -- Bochner
cd "$mathlib"
test "$(git rev-parse HEAD)" = "$mathlib_pin"
echo "Mathlib $mathlib_pin"
echo "Douglas Bochner $bochner_pin"
lake env lean --version

mkdir -p "$build/Bochner"
lake env bash -eu -o pipefail -c '
  build=$1
  sources=$2
  bochner=$3
  export LEAN_PATH="$build:$LEAN_PATH"
  check() {
    local root=$1 module=$2
    echo "Checking $module"
    lean -R "$root" -o "$build/$module.olean" "$root/$module.lean" | tee "$build/$module.log"
    if grep -Eq "sorryAx|declaration uses .sorry." "$build/$module.log"; then exit 1; fi
  }
  for module in Bochner/PositiveDefinite Bochner/FejerPD Bochner/Main; do check "$bochner" "$module"; done
  for module in HeatChecks HermiteRoots HermiteScale AnalyticBridges XiDecay FourierGram RadialWalk SpectralSign RadialSpectrum QuarticSpectrum QuarticMarginal QuarticDimension QuarticGramCutoff; do check "$sources" "$module"; done
  for theorem in quartic_gram_iff quartic_negative_witness; do
    grep -F "HeatChecks.$theorem" "$build/QuarticGramCutoff.log" | grep -Fq "depends on axioms: [propext, Classical.choice, Quot.sound]"
  done
' _ "$build" "$sources" "$bochner"
echo "All thirteen companion modules and three Bochner modules passed."
