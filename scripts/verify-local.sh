#!/usr/bin/env bash
# Trusted local sources only: macOS cannot use the Linux bubblewrap sandbox.
# The checked-in comparator.json is the file to select for the official service.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/stable-count-exports.XXXXXXXX")
cleanup() {
  rm -f -- "$work/config.json" "$work/challenge.ndjson" "$work/solution.ndjson"
  rmdir -- "$work"
}
trap cleanup EXIT
prefix=$(lean --print-prefix)
python3 - comparator.json "$work/config.json" "$prefix" <<'PY'
import json, pathlib, sys
source, dest, prefix = map(pathlib.Path, sys.argv[1:])
c = json.loads(source.read_text())
names = ["StableMatchingCount.concentration", "StableMatchingCount.no_fixed_lognormal_limit"]
assert c == dict(challenge_module="Challenge", solution_module="Solution", theorem_names=names,
                 permitted_axioms=["propext", "Quot.sound", "Classical.choice"])
c["external_kernels"] = {"nanoda": [str(prefix/"bin"/"nanoda_bin")],
                         "con-ron": [str(prefix/"bin"/"con-ron")]}
dest.write_text(json.dumps(c))
PY
lake --wfail build Solution
lake build Challenge
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  StableMatchingCount.concentration StableMatchingCount.no_fixed_lognormal_limit
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)
for module in Challenge Solution; do
  case "$module" in Challenge) out=challenge;; Solution) out=solution;; esac
  LEAN_ABORT_ON_PANIC=1 lake env leanexport "$module" -- "${targets[@]}" > "$work/$out.ndjson"
done
lake comparator --config "$work/config.json" \
  --challenge-from-export "$work/challenge.ndjson" \
  --solution-from-export "$work/solution.ndjson" --inadvisably-no-sandbox
