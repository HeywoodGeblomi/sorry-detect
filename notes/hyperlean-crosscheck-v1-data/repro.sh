#!/usr/bin/env bash
# Reproduce the 8 headline declarations' `#print axioms` output.
# Needs elan (Lean toolchain is picked from fc/lean-toolchain = leanprover/lean4:v4.33.1) and ~5 GB of disk.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout 599cfdfc8758de33186b134b3da34563305b7e9c
cd fc
lake exe cache get          # Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474 (v4.33.1)
lake build 'FormalConjectures.Arxiv.«2507.17780».«4»' FormalConjectures.ErdosProblems.«394» \
  FormalConjectures.ErdosProblems.«686» FormalConjectures.ErdosProblems.«340» \
  FormalConjectures.Wikipedia.SteinerSystem FormalConjectures.WrittenOnTheWallII.GraphConjecture103 \
  FormalConjectures.WrittenOnTheWallII.GraphConjecture36 FormalConjectures.Wikipedia.Selfridge
cp "$HERE/Repro8.lean" .
lake env lean Repro8.lean
