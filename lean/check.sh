#!/bin/sh
# Run from the repository root or from inside lean/.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "Install Lean via elan, then rerun this script. See lean/README.md." >&2
  exit 127
fi

lean --version
lake build
lake env lean -DwarningAsError=true Tests.lean
echo "Regression proofs passed."
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Shell
echo "Kernel replay passed. Running the finite example."
lake env lean -DwarningAsError=true --run Explore.lean "$@"
