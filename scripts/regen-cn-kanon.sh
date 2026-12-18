#!/usr/bin/env bash
# Regenerate lib/kanon_bv/{types,rules,typed}.ml using Kanon from Soteria's
# Lean-verified bool.kn + bv.kn + var.kn specs.
#
# Usage:
#   scripts/regen-cn-kanon.sh [extra kanon ocaml flags...]
# Examples:
#   scripts/regen-cn-kanon.sh
#   scripts/regen-cn-kanon.sh --disable-group=R8
#   scripts/regen-cn-kanon.sh --no-rules
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CN_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
KANON_BIN="${KANON_BIN:-/home/opale/solver-paper/worktrees/kanon/_build/default/src/main.exe}"
DEFAULT_GROUP_MAP="${KANON_GROUP_MAP:-/home/opale/solver-paper/data/rule-group-map.txt}"
OUT_DIR="$CN_ROOT/lib/kanon_bv"
KNL="$OUT_DIR/cn_bv.knl"

if [[ ! -x "$KANON_BIN" ]]; then
  echo "error: kanon binary not found or not executable: $KANON_BIN" >&2
  exit 1
fi

EXTRA_ARGS=("$@")
HAS_GROUP_FLAG=0
HAS_GROUP_MAP=0
for arg in "${EXTRA_ARGS[@]}"; do
  case "$arg" in
    --disable-group=*|--only-group=*) HAS_GROUP_FLAG=1 ;;
    --group-map=*) HAS_GROUP_MAP=1 ;;
  esac
done

if [[ "$HAS_GROUP_FLAG" -eq 1 && "$HAS_GROUP_MAP" -eq 0 && -f "$DEFAULT_GROUP_MAP" ]]; then
  EXTRA_ARGS=("--group-map=$DEFAULT_GROUP_MAP" "${EXTRA_ARGS[@]}")
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

"$KANON_BIN" ocaml "${EXTRA_ARGS[@]}" "$TMP_DIR" "$KNL"

cp "$TMP_DIR/Generated/types.ml" "$OUT_DIR/types.ml"
cp "$TMP_DIR/Generated/rules.ml" "$OUT_DIR/rules.ml"
cp "$TMP_DIR/Generated/typed.ml" "$OUT_DIR/typed.ml"

echo "Regenerated $OUT_DIR/{types,rules,typed}.ml"
