#!/bin/sh
# Export selected declarations and their dependencies for separate type checkers.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
lake build
lake env leanexport Shell -- \
  Shell.Sizes.weighted \
  Shell.Sizes.of_endpoints \
  Shell.Sizes.band_iff \
  Shell.Aggregate.total_sum \
  Shell.Rankin.above_sum_le \
  Shell.Exponents.v03 \
  Shell.Exponents.sieve_low \
  Shell.Exponents.Bounds.bin \
  Shell.Ordered.ordered_count \
  Shell.Moment.fixed_modulus \
  Shell.Bins.moment_le \
  Shell.Margins.main_range \
  Shell.Margins.short_range \
  Shell.Margins.small_k \
  Shell.Margins.middle_k \
  Shell.Margins.last_range \
  Shell.Margins.short_low \
  Shell.Margins.short_high \
  Shell.Margins.top_band \
  Shell.Margins.bin_cost \
  Shell.Margins.bin_powers \
  Shell.Margins.main_budget \
  Shell.Margins.short_budget \
  Shell.Bridge.witness \
  Shell.Counting.count_le \
  Shell.ClosePairs.Reduction.unique > .lake/proofs.ndjson

echo "Replaying the export with the paranoid Lean kernel"
lake env leanchecker-paranoid --from-export .lake/proofs.ndjson
echo "Replaying the export with lean4lean"
lake env lean4lean --import .lake/proofs.ndjson
echo "Replaying the export with Nanoda"
lake env nanoda_bin nanoda.json
echo "All three export checks passed."
