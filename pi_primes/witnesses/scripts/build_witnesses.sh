#!/usr/bin/env bash
# Rebuild the kernel certificates and print axiom lists.
# Run from anywhere: bash pi_primes/witnesses/scripts/build_witnesses.sh
# Or, from this package: bash scripts/build_witnesses.sh
set -euo pipefail
export PATH="${HOME}/.elan/bin:${PATH}"
cd "$(dirname "$0")/.."

echo "toolchain: $(cat lean-toolchain)"
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not on PATH. Install elan and the toolchain in lean-toolchain." >&2
  exit 1
fi

# Mathlib oleans: `lake exe cache get` after `lake update` on a fresh clone.
if [[ ! -d .lake/packages/mathlib ]]; then
  lake update
fi

mods=(
  PiPrimes.Witnesses.Small
  PiPrimes.Witnesses.Frac
  PiPrimes.Witnesses.Pratt
  PiPrimes.Witnesses.ArctanSeries
  PiPrimes.Witnesses.Prime38
  PiPrimes.Witnesses.Prefix38
  PiPrimes.Witnesses.ModExp
  PiPrimes.Witnesses.Pocklington
  PiPrimes.Witnesses.BinarySplit
  PiPrimes.Witnesses.Pock40
  PiPrimes.Witnesses.Axioms
  PiPrimes
)

total0=$(date +%s)
for mod in "${mods[@]}"; do
  s=$(date +%s)
  lake build "$mod"
  echo "${mod} $(( $(date +%s) - s ))s"
done
echo "TOTAL $(( $(date +%s) - total0 ))s"

echo "----- #print axioms -----"
lake env lean PiPrimes/Witnesses/Axioms.lean
