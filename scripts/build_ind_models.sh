#!/usr/bin/env bash
# Build nomeata/lean-inductive-models at the commit named by
# leanprover/lean-kernel-arena checkers/ind-models.yaml.
# The arena runs: .lake/build/bin/lean-inductive-models --quiet --type-check-input --no-output "$IN"
set -euo pipefail

REV=86caadd58c70f0cfc8455748994a781402276164
REPO=https://github.com/nomeata/lean-inductive-models.git
DEST="${IND_MODELS_SRC:-${HOME}/.cache/sorry-detect/ind-models}"
BIN="$DEST/.lake/build/bin/lean-inductive-models"

export PATH="${HOME}/.elan/bin:${PATH}"

cache_hit=0
install_toolchain() {
  local tc
  tc=$(tr -d '[:space:]' < "$DEST/lean-toolchain")
  echo "ind-models toolchain: ${tc}"
  local start
  start=$(date +%s)
  elan toolchain install "$tc"
  echo "IND_MODELS_TOOLCHAIN_SECONDS=$(( $(date +%s) - start ))"
}

if [[ ! -d "$DEST/.git" ]] || [[ "$(git -C "$DEST" rev-parse HEAD 2>/dev/null || true)" != "$REV" ]]; then
  start_fetch=$(date +%s)
  rm -rf "$DEST"
  mkdir -p "$(dirname "$DEST")"
  git clone --filter=blob:none "$REPO" "$DEST"
  git -C "$DEST" fetch --depth 1 origin "$REV"
  git -C "$DEST" checkout --detach FETCH_HEAD
  echo "IND_MODELS_FETCH_SECONDS=$(( $(date +%s) - start_fetch ))"
fi
got=$(git -C "$DEST" rev-parse HEAD)
if [[ "$got" != "$REV" ]]; then
  echo "ind-models checkout ${got} != ${REV}" >&2
  exit 1
fi
install_toolchain
if [[ -x "$BIN" ]]; then
  cache_hit=1
  echo "ind-models cache hit at ${REV}"
  echo "IND_MODELS_BUILD_SECONDS=0"
else
  start=$(date +%s)
  # This Lake has no --jobs flag. One package, one executable target.
  (cd "$DEST" && lake build lean-inductive-models)
  echo "IND_MODELS_BUILD_SECONDS=$(( $(date +%s) - start ))"
fi

test -x "$BIN"
echo "IND_MODELS_CACHE_HIT=${cache_hit}"
echo "IND_MODELS_REV=${REV}"
echo "IND_MODELS_BIN=${BIN}"
echo "IND_MODELS_SRC=${DEST}"

if [[ -n "${GITHUB_ENV:-}" ]]; then
  {
    echo "IND_MODELS_BIN=${BIN}"
    echo "IND_MODELS_SRC=${DEST}"
    echo "IND_MODELS_REV=${REV}"
  } >> "$GITHUB_ENV"
fi

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  {
    echo "### ind-models build"
    echo ""
    echo "- rev: \`${REV}\`"
    echo "- cache hit: ${cache_hit}"
    echo "- binary: \`${BIN}\`"
  } >> "$GITHUB_STEP_SUMMARY"
fi
