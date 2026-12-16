import UncheckedClaim

/-
A normal theorem on top of the planted one. `leanchecker` without `--fresh`
trusts the import. `leanchecker --fresh` replays it.
-/
theorem importedUnchecked : False := plantedUnchecked
