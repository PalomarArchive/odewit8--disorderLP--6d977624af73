#!/usr/bin/env bash
# Run from a fresh checkout on Linux with bubblewrap available.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null
prefix=$(lean --print-prefix)
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$prefix" "$config" <<'PY'
import json
import sys
from pathlib import Path

prefix, destination = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text())
config["external_kernels"] = {
    name: [str(prefix / "bin" / executable)]
    for name, executable in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]
}
destination.write_text(json.dumps(config))
PY
lake exe cache get
lake comparator --config "$config"
