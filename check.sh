#!/usr/bin/env bash
# Builds the Lean proofs and checks them: no declaration uses `sorry`, and every result that
# Audit.lean prints depends only on Lean's standard axioms. Needs elan, which installs the
# toolchain pinned in lean-toolchain. Extra arguments are passed to `lake build`.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
log="$(mktemp)"
lake build "$@" 2>&1 | tee "$log"
if grep -q "declaration uses 'sorry'" "$log"; then
  echo "error: a declaration uses sorry" >&2
  exit 1
fi
bad="$(grep -o 'depends on axioms: \[[^]]*\]' "$log" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
  | tr -d ' ' | grep -vx -e propext -e Classical.choice -e Quot.sound || true)"
if [ -n "$bad" ]; then
  echo "error: non-standard axioms: $bad" >&2
  exit 1
fi
want="$(grep -c '^#print axioms' Audit.lean)"
got="$(grep -c -e 'depends on axioms: \[' -e 'does not depend on any axioms' "$log" || true)"
if [ $# -eq 0 ] && [ "$got" -ne "$want" ]; then
  echo "error: Audit.lean printed $got of $want axiom lists" >&2
  exit 1
fi
echo "ok: no sorry, and the $got results in Audit.lean use only propext, Classical.choice, Quot.sound"
