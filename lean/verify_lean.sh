#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH || true

# Clean-room multi-kernel Lean 4.36.0 verification harness:
#   Run 1: Official Lean 4.36.0 kernel (`lake --wfail build SupermarketRefrigCert`)
#   Axiom gate: Strict duplicate-rejecting `#print axioms` check (`{propext, Classical.choice, Quot.sound}`)
#   Run 2: Fresh official Lean 4.36.0 kernel replay (`leanchecker --fresh -v SupermarketRefrigCert`)
#   Run 3: Independent Rust kernel (`nanoda_bin` with strict 3-axiom allowlist)
#   Run 4: Independent verified Rust kernel (`con-ron --verified --jobs=2`)
#
# Operates purely on an isolated temporary copy of `lean/` so the release tree remains read-only.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
OUT_DIR="${1:-}"
if [ -z "$OUT_DIR" ]; then
  echo "Usage: $0 <external-output-dir>" >&2
  exit 2
fi
mkdir -p "$OUT_DIR"
OUT="$(cd "$OUT_DIR" && pwd -P)"

if [ -n "${LEAN_TOOLCHAIN_DIR:-}" ]; then
  TOOLCHAIN_DIR="$LEAN_TOOLCHAIN_DIR"
elif [ -d "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0" ]; then
  TOOLCHAIN_DIR="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
elif command -v lean >/dev/null 2>&1; then
  TOOLCHAIN_DIR="$(cd "$SCRIPT_DIR" && lean --print-prefix)"
else
  echo "ERROR: Lean v4.36.0 toolchain not found. Set LEAN_TOOLCHAIN_DIR or install via elan." >&2
  exit 1
fi
TOOLCHAIN="$TOOLCHAIN_DIR/bin"
export PATH="$TOOLCHAIN:$PATH"

if ! "$TOOLCHAIN/lean" --version | grep -Eq '^Lean \(version 4\.36\.0,'; then
  echo "ERROR: Expected Lean 4.36.0, found: $("$TOOLCHAIN/lean" --version)" >&2
  exit 1
fi

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/refrig_lean.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
case "$TMP_WORK" in
  "$TMP_BASE"/*) ;;
  *) echo "ERROR: Resolved temporary workspace $TMP_WORK escapes $TMP_BASE" >&2; exit 1 ;;
esac
trap 'rm -rf "$TMP_WORK"' EXIT

WORK="$TMP_WORK/lean_work"
mkdir -p "$WORK/.lake"
cp "$SCRIPT_DIR/lean-toolchain" "$WORK/"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK/"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK/"
cp "$SCRIPT_DIR/SupermarketRefrigCert.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckAxioms.lean" "$WORK/"
cp -R "$SCRIPT_DIR/SupermarketRefrigCert" "$WORK/"

if [ -n "${LEAN_PACKAGES_CACHE:-}" ] && [ -d "${LEAN_PACKAGES_CACHE}" ]; then
  ln -s "$LEAN_PACKAGES_CACHE" "$WORK/.lake/packages"
else
  (cd "$WORK" && "$TOOLCHAIN/lake" exe cache get)
fi

: > "$OUT/summary.log"

echo "=== [0/5] Tool provenance, manifest check, and pre-gate source hashes ==="
{
  echo "# Lean / External Kernel Tool Provenance"
  echo "# All six binaries are bundled with the leanprover/lean4:v4.36.0 toolchain distribution."
  "$TOOLCHAIN/lean" --version
  "$TOOLCHAIN/lake" --version
  echo ""
  echo "# Binary SHA-256 Hashes (basenames)"
  for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
    h="$(shasum -a 256 "$TOOLCHAIN/$bin" | awk '{print $1}')"
    echo "$h  $bin"
  done
  echo ""
  echo "# .lake/packages Git Revisions (checked against lake-manifest.json)"
} > "$OUT/tool_versions.log"

python3 -O -B - "$WORK" >> "$OUT/tool_versions.log" <<'PY'
import json, pathlib, subprocess, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

root = pathlib.Path(sys.argv[1])
manifest = json.loads((root / "lake-manifest.json").read_text())
require(manifest.get("name") == "supermarket_refrig_cert", f"Unexpected manifest name: {manifest.get('name')}")
pkgs_expected = {p["name"]: p["rev"] for p in manifest.get("packages", [])}
pkgs_dir = root / ".lake" / "packages"
found = {}
for p in sorted(pkgs_dir.iterdir(), key=lambda x: x.name):
    if (p / ".git").exists():
        rev = subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"], text=True).strip()
        dirty = len(subprocess.check_output(["git", "-C", str(p), "status", "--porcelain"], text=True).splitlines())
        found[p.name] = (rev, dirty)
        require(p.name in pkgs_expected, f"Unexpected package {p.name}")
        require(rev == pkgs_expected[p.name], f"Rev mismatch for {p.name}: {rev} != {pkgs_expected[p.name]}")
        require(dirty == 0, f"Dirty package {p.name}: {dirty} files")
        print(f"{p.name}  {rev}  manifest_match=OK  dirty_files={dirty}")
require(set(found.keys()) == set(pkgs_expected.keys()), "Package set mismatch")
print(f"MANIFEST_DEPENDENCY_CHECK: PASS ({len(found)}/{len(pkgs_expected)} packages match lake-manifest.json)")
PY

(cd "$SCRIPT_DIR" && find . -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"
echo "GATE_0_PROVENANCE_AND_MANIFEST: PASS" | tee -a "$OUT/summary.log"

echo "=== [1/5] Run 1 — Official Lean 4.36.0 kernel (lake --wfail build) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build SupermarketRefrigCert) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/5] Strict duplicate-rejecting #print axioms gate ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) 2>&1 | tee "$OUT/axioms.log"
python3 -O -B - "$OUT/axioms.log" <<'PY' | tee -a "$OUT/axioms.log"
import pathlib, re, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

txt = pathlib.Path(sys.argv[1]).read_text().strip()
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = [
    "SupermarketRefrigCert.matrix_injective_of_weighted_perturbation_lt_one",
    "SupermarketRefrigCert.left_factor_injective_of_weighted_perturbation_lt_one",
    "SupermarketRefrigCert.krawczyk_maps_box_of_mean_value",
    "SupermarketRefrigCert.krawczyk_existence_uniqueness",
    "SupermarketRefrigCert.complex_matrix_invertible_of_residual_lt_one",
    "SupermarketRefrigCert.complex_gershgorin",
    "SupermarketRefrigCert.similarity_eigenvalue",
    "SupermarketRefrigCert.spectral_stability_of_gershgorin",
    "SupermarketRefrigCert.saddle_spectral_dichotomy_of_gershgorin",
    "SupermarketRefrigCert.eigenvector_off_component_bound",
    "SupermarketRefrigCert.bouligand_ray_exponential_escape",
    "SupermarketRefrigCert.real_gershgorin_upper",
    "SupermarketRefrigCert.gram_rayleigh_le_of_gershgorin",
    "SupermarketRefrigCert.common_lyapunov_switched_contraction",
]
entry_pat = re.compile(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE | re.DOTALL,
)
seen = []
pos = 0
for m in entry_pat.finditer(txt):
    gap = txt[pos:m.start()].strip()
    require(gap == "", f"Unexpected text between axiom reports: {gap!r}")
    pos = m.end()
    name = m.group(1)
    ax_raw = m.group(2)
    require(name not in seen, f"Duplicate axiom report for {name}")
    if ax_raw is not None:
        raw_fields = ax_raw.split(",")
        ax_list = []
        for rf in raw_fields:
            tok = rf.strip()
            require(tok != "", f"Empty axiom field in {name}: [{ax_raw}]")
            require(tok not in ax_list, f"Duplicate axiom {tok!r} in {name}: [{ax_raw}]")
            ax_list.append(tok)
        bad = set(ax_list) - allowed
        require(not bad, f"Forbidden axioms in {name}: {sorted(bad)}")
    seen.append(name)
tail = txt[pos:].strip()
require(tail == "", f"Unexpected trailing text in CheckAxioms output: {tail!r}")
require(seen == expected, f"Theorem list mismatch: seen={seen} expected={expected}")
print(f"AXIOMS_GATE: PASS ({len(seen)}/{len(expected)} theorems, subset (standard axioms only) of {sorted(allowed)}, 0 duplicates)")
PY
echo "GATE_2_AXIOMS_STRICT: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/5] Run 2 — Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v SupermarketRefrigCert) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

TARGETS=(
  SupermarketRefrigCert.matrix_injective_of_weighted_perturbation_lt_one
  SupermarketRefrigCert.left_factor_injective_of_weighted_perturbation_lt_one
  SupermarketRefrigCert.krawczyk_maps_box_of_mean_value
  SupermarketRefrigCert.krawczyk_existence_uniqueness
  SupermarketRefrigCert.complex_matrix_invertible_of_residual_lt_one
  SupermarketRefrigCert.complex_gershgorin
  SupermarketRefrigCert.similarity_eigenvalue
  SupermarketRefrigCert.spectral_stability_of_gershgorin
  SupermarketRefrigCert.saddle_spectral_dichotomy_of_gershgorin
  SupermarketRefrigCert.eigenvector_off_component_bound
  SupermarketRefrigCert.bouligand_ray_exponential_escape
  SupermarketRefrigCert.real_gershgorin_upper
  SupermarketRefrigCert.gram_rayleigh_le_of_gershgorin
  SupermarketRefrigCert.common_lyapunov_switched_contraction
)

echo "=== Exporting declarations via leanexport for independent Rust kernels ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" SupermarketRefrigCert -- "${TARGETS[@]}") > "$TMP_WORK/solution.ndjson"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin) ==="
cat <<'JSON' > "$OUT/nanoda.json"
{
  "export_file_path": "solution.ndjson",
  "use_stdin": false,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSON
cp "$OUT/nanoda.json" "$TMP_WORK/nanoda.json"
(cd "$TMP_WORK" && "$TOOLCHAIN/nanoda_bin" nanoda.json) 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log"
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified) ==="
(cd "$TMP_WORK" && "$TOOLCHAIN/con-ron" --verified --jobs=2 solution.ndjson) 2>&1 | tee "$OUT/con_ron.log"
grep -qE '^con-ron: accepted [0-9]+ declarations \(--verified\)$' "$OUT/con_ron.log"
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

(cd "$SCRIPT_DIR" && find . -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
diff -u "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256"
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ===" | tee -a "$OUT/summary.log"
