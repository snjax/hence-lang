#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
revision=0f94f095e23802f6f9b0f09d276c642e31e2bb94
mkdir -p .work
if [[ ! -d .work/jaune/.git ]]; then
  git init -q .work/jaune
  git -C .work/jaune fetch --depth=1 https://github.com/skbaek/jaune.git "$revision"
  git -C .work/jaune checkout -q --detach FETCH_HEAD
fi
cd .work/jaune
test "$(git rev-parse HEAD)" = "$revision"
cmp lean-toolchain ../../lean-toolchain
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if [[ ! -f .lake/build/lib/lean/Jaune.olean || ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Topology/Order/IntermediateValue.olean ]]; then
  lake exe cache get Mathlib.Data.Nat.Basic Mathlib.Data.List.Lemmas Mathlib.Data.List.TakeDrop \
    Mathlib.Data.List.TakeWhile Mathlib.Data.UInt Mathlib.Tactic.NormNum Mathlib.Data.List.Chain \
    Mathlib.Topology.Order.IntermediateValue Mathlib.Topology.Instances.Real.Lemmas \
    Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
  lake build Jaune
fi
lake env printenv LEAN_PATH > ../leanpath
