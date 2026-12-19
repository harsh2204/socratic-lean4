#!/usr/bin/env bash
set -euo pipefail

if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.37.1
fi

# shellcheck disable=SC1090
source "$HOME/.elan/env"

cd "$(dirname "$0")/.."
lake build
(cd web && npm ci)
