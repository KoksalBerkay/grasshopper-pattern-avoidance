#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN:-lean}
version=$("$lean_bin" --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.36.0"*) ;;
  *) echo "Use Lean 4.36.0 from lean-toolchain." >&2; exit 1 ;;
esac

check_file() {
  module=$1
  dependencies=$2
  shift 2
  if ! report=$("$lean_bin" -DwarningAsError=true "$module.lean" 2>&1); then
    printf '%s\n' "$report" >&2
    return 1
  fi
  printf '%s\n' "$report"
  for declaration in "$@"; do
    if ! printf '%s\n' "$report" | grep -Fxq "'$module.$declaration' depends on axioms: [$dependencies]"; then
      printf 'Unexpected axiom report for %s.%s\n' "$module" "$declaration" >&2
      return 1
    fi
  done
}

check_file BinaryGrasshopper 'propext, Classical.choice, Quot.sound' \
  goodWords_growth decode_factor general_avoidance labelled_avoidance problem23
check_file Grasshopper 'propext, Quot.sound' \
  source_free pattern_bound infinite_solution finite_solution conjecture_26 sharp_here
printf '%s\n' 'PASS: both Lean files compiled and all 11 axiom reports matched.'
