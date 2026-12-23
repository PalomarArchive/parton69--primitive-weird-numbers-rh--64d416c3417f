#!/usr/bin/env bash
# Local reproducibility checks. No registration or publication commands.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-build}
case "$mode" in
  build|replay|compare) ;;
  *) echo 'Usage: bash scripts/verify.sh [build|replay|compare]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
python3 scripts/check_sources.py
if [[ "$mode" == build ]]; then
    mapfile -t imports < mathlib-imports.txt
    lake exe cache get "${imports[@]}"
fi
lake build Challenge Solution Checks RH470 PrimeNumberTheoremAnd SchoenfeldRH
case "$mode" in
  build)
    lake env lean Solution.lean
    lake env lean Checks/Verify.lean
    ;;
  replay)
    # Release the memory held by imported environments between small groups.
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
    export LEAN_NUM_THREADS="${RH470_REPLAY_THREADS:-2}"
    python3 - <<'REPLAY'
import json
from pathlib import Path
import subprocess
names = [r["module"] for r in json.loads(Path("sources.json").read_text())["files"] if r["module"] != "Challenge"]
order = sorted(names, key=lambda x: (not x.startswith("PrimeNumberTheoremAnd."), not x.startswith("SchoenfeldRH."), x))
for start in range(0, len(order), 5):
    subprocess.run(["leanchecker", "--verbose", *order[start:start + 5]], check=True)
print(f"Lean replayed {len(names)} local modules.")
REPLAY
    ;;
  compare)
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    mapfile -t targets < scripts/export-targets.txt
    for m in Challenge Solution; do
        lake env leanexport "$m" -- "${targets[@]}" >"$work/$m.ndjson"
    done
    (cd "$work" && sha256sum Challenge.ndjson Solution.ndjson)
    lake comparator --config comparator.json \
        --challenge-from-export "$work/Challenge.ndjson" \
        --solution-from-export "$work/Solution.ndjson"
    prefix=$(lean --print-prefix)
    "$prefix/bin/con-ron" --jobs=4 --verified "$work/Solution.ndjson"
    python3 - "$work" <<'PY'
import json
from pathlib import Path
import sys
work = Path(sys.argv[1]).resolve()
conf = json.loads(Path("comparator.json").read_text())
(work / "nanoda.json").write_text(json.dumps({
    "use_stdin": False, "export_file_path": str(work / "Solution.ndjson"),
    "permitted_axioms": conf["permitted_axioms"], "unpermitted_axiom_hard_error": False,
    "num_threads": 4, "nat_extension": True, "string_extension": True
}))
PY
    "$prefix/bin/nanoda_bin" "$work/nanoda.json"
    ;;
esac
