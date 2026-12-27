#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# One-command clean-room read-only verification harness:
#   0. Pre-run MANIFEST.sha256 hash + exact duplicate-rejecting inventory check
#   1. Layer 1: Pure Lean 4.36.0 + Mathlib across 3 independent kernels / 4 runs
#   2. Layer 2A: Zero-dependency C++17 fixed-center verifier (-O3 AND ASan+UBSan)
#   3. Layer 2B: Independent Arb + mpmath.iv (7 fixed-center ODEs, 448+256 overlap,
#                dual spectra on BOTH C++ and Arb matrices, 4-cone Lyapunov) + PI+DB comparison
#   4. Layer 3: Immutable-binary adversarial tamper & hygiene suite (python3 -O -B)
#   5. Manuscript PDF: 2/2 bit-exact Tectonic reproducibility (SOURCE_DATE_EPOCH=1798156800 -> 2026-12-25) + 0-warning log gate
#   6. Post-run MANIFEST.sha256 raw-digest equality (against Stage 0 snapshot) + exact inventory check
set -euo pipefail

RAW_SCRIPT="${BASH_SOURCE[0]}"
RAW_ROOT="$(dirname "$RAW_SCRIPT")"
PYTHON_BIN="${PYTHON_BIN:-python3}"
TECTONIC_BIN="${TECTONIC_BIN:-tectonic}"
CXX_BIN="${CXX_BIN:-clang++}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"

# Reject any symlink component along the raw un-normalized path (including sym_dir/../other_dir) BEFORE pwd -P
"$PYTHON_BIN" -O -B - "$RAW_SCRIPT" "$RAW_ROOT" << 'PYEOF'
import os, stat, sys

def _is_allowed_macos_os_symlink(cur, comp, cand, has_next_dotdot):
    if sys.platform != "darwin" or cur != "/" or comp not in ("tmp", "var"):
        return False
    if has_next_dotdot:
        return False
    return os.path.realpath(cand) == f"/private/{comp}"

def _check_realpath_matches_abspath(raw_p, lbl):
    ap = os.path.abspath(raw_p)
    rp = os.path.realpath(raw_p)
    if rp == ap:
        return
    if sys.platform == "darwin":
        for prefix in ("/tmp", "/var"):
            if (ap == prefix and rp == f"/private{prefix}") or (
                ap.startswith(prefix + "/") and rp == "/private" + ap
            ):
                return
    raise SystemExit(
        f"ERROR: Resolved realpath differs from abspath for {lbl}: {raw_p!r} (abspath={ap!r}, realpath={rp!r})"
    )

def _walk_raw_no_symlinks(raw_abs, lbl, orig_raw):
    cur = "/"
    parts = [p for p in raw_abs.split("/") if p != ""]
    for idx, comp in enumerate(parts):
        if comp == ".":
            st_cur = os.lstat(cur)
            if stat.S_ISLNK(st_cur.st_mode):
                raise SystemExit(f"ERROR: Invoked via symlinked {lbl}: {cur} (from {orig_raw})")
            continue
        if comp == "..":
            cur = os.path.dirname(cur)
            continue
        cand = "/" + comp if cur == "/" else cur + "/" + comp
        st = os.lstat(cand)
        if stat.S_ISLNK(st.st_mode):
            has_next_dotdot = (idx + 1 < len(parts) and parts[idx + 1] == "..")
            if _is_allowed_macos_os_symlink(cur, comp, cand, has_next_dotdot):
                cur = f"/private/{comp}"
                continue
            raise SystemExit(f"ERROR: Invoked via symlinked {lbl}: {cand} (from {orig_raw})")
        cur = cand

def _check_not_symlink(lbl, raw_p):
    if os.path.isabs(raw_p):
        _walk_raw_no_symlinks(raw_p, lbl, raw_p)
    else:
        cwd = os.getcwd()
        _walk_raw_no_symlinks(cwd + "/" + raw_p, lbl, raw_p)
        env_pwd = os.environ.get("PWD", "")
        if env_pwd and os.path.isabs(env_pwd):
            try:
                same = os.path.samefile(env_pwd, cwd)
            except OSError:
                same = False
            if same:
                _walk_raw_no_symlinks(env_pwd + "/" + raw_p, lbl, raw_p)
    _check_realpath_matches_abspath(raw_p, lbl)
    if lbl == "script":
        parent_raw = os.path.dirname(raw_p) or "."
        _check_not_symlink("release root", parent_raw)

_check_not_symlink("script", sys.argv[1])
_check_not_symlink("release root", sys.argv[2])
PYEOF

ROOT="$(cd -P "$RAW_ROOT" && pwd -P)"
CERT="$ROOT/receipts/certificates/krawczyk_certificates.json"

TMP_BASE="$(cd -P "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/refrig_verify.XXXXXX")"
TMP_WORK="$(cd -P "$TMP_WORK" && pwd -P)"
case "$TMP_WORK" in
  "$TMP_BASE"/*) ;;
  *) echo "ERROR: Resolved temporary workspace $TMP_WORK escapes $TMP_BASE" >&2; exit 1 ;;
esac
trap 'rm -rf "$TMP_WORK"' EXIT

verify_manifest_inventory() {
  local expected_man_sha="${1:-}"
  local out_man_sha_file="${2:-}"
  "$PYTHON_BIN" -O -B - "$RAW_ROOT" "$expected_man_sha" "$out_man_sha_file" "$ROOT" << 'PYEOF'
import hashlib, os, pathlib, re, stat, subprocess, sys
raw_in = sys.argv[1]
expected_man_sha = sys.argv[2]
out_man_sha_file = sys.argv[3]
expected_phys_root = sys.argv[4]
def _is_allowed_macos_os_symlink(cur, comp, cand, has_next_dotdot):
    if sys.platform != "darwin" or cur != "/" or comp not in ("tmp", "var"):
        return False
    if has_next_dotdot:
        return False
    return os.path.realpath(cand) == f"/private/{comp}"

def _walk_raw_no_symlinks(raw_abs, orig_raw):
    cur = "/"
    parts = [p for p in raw_abs.split("/") if p != ""]
    for idx, comp in enumerate(parts):
        if comp == ".":
            st_cur = os.lstat(cur)
            if stat.S_ISLNK(st_cur.st_mode):
                raise SystemExit(f"Release root path traverses symlink: {cur} (from {orig_raw})")
            continue
        if comp == "..":
            cur = os.path.dirname(cur)
            continue
        cand = "/" + comp if cur == "/" else cur + "/" + comp
        st = os.lstat(cand)
        if stat.S_ISLNK(st.st_mode):
            has_next_dotdot = (idx + 1 < len(parts) and parts[idx + 1] == "..")
            if _is_allowed_macos_os_symlink(cur, comp, cand, has_next_dotdot):
                cur = f"/private/{comp}"
                continue
            raise SystemExit(f"Release root path traverses symlink: {cand} (from {orig_raw})")
        cur = cand

if os.path.isabs(raw_in):
    _walk_raw_no_symlinks(raw_in, raw_in)
else:
    cwd = os.getcwd()
    _walk_raw_no_symlinks(cwd + "/" + raw_in, raw_in)
    env_pwd = os.environ.get("PWD", "")
    if env_pwd and os.path.isabs(env_pwd):
        try:
            same = os.path.samefile(env_pwd, cwd)
        except OSError:
            same = False
        if same:
            _walk_raw_no_symlinks(env_pwd + "/" + raw_in, raw_in)
ap = os.path.abspath(raw_in)
rp = os.path.realpath(raw_in)
if rp != ap and not (
    sys.platform == "darwin"
    and any((ap == pfx and rp == f"/private{pfx}") or (ap.startswith(pfx + "/") and rp == "/private" + ap) for pfx in ("/tmp", "/var"))
):
    raise SystemExit(f"Release root realpath differs from abspath: {raw_in!r} (abspath={ap!r}, realpath={rp!r})")
if rp != expected_phys_root:
    raise SystemExit(f"Release physical root mismatch: resolved={rp!r} vs ROOT={expected_phys_root!r}")
raw_root_str = rp
st_root = os.lstat(raw_root_str)
if stat.S_ISLNK(st_root.st_mode):
    raise SystemExit(f"Release root itself is a symlink: {raw_root_str}")
if not stat.S_ISDIR(st_root.st_mode):
    raise SystemExit(f"Release root is not a directory: {raw_root_str}")
root = pathlib.Path(raw_root_str)
symlinks = []
non_reg = []
actual = []
has_root_manifest = False

def _on_walk_error(exc):
    raise SystemExit(f"Directory traversal error (inaccessible subtree): {exc}")

for dirpath, dirnames, filenames in os.walk(root, followlinks=False, onerror=_on_walk_error):
    dp = pathlib.Path(dirpath)
    for name in list(dirnames):
        fp = dp / name
        rel = fp.relative_to(root).as_posix()
        st = os.lstat(fp)
        if stat.S_ISLNK(st.st_mode):
            symlinks.append(rel)
            dirnames.remove(name)
        elif not stat.S_ISDIR(st.st_mode):
            non_reg.append(rel)
            dirnames.remove(name)
    for name in filenames:
        fp = dp / name
        rel = fp.relative_to(root).as_posix()
        st = os.lstat(fp)
        if stat.S_ISLNK(st.st_mode):
            symlinks.append(rel)
        elif not stat.S_ISREG(st.st_mode):
            non_reg.append(rel)
        elif rel == "MANIFEST.sha256":
            has_root_manifest = True
        else:
            actual.append(rel)
if symlinks:
    raise SystemExit(f"Unexpected symlink(s) in release tree: {sorted(symlinks)}")
if non_reg:
    raise SystemExit(f"Unexpected non-regular file(s) in release tree: {sorted(non_reg)}")
if not has_root_manifest:
    raise SystemExit("Missing regular root MANIFEST.sha256")
actual.sort()
nested_sha = [
    rel for rel in actual
    if rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
]
if nested_sha:
    raise SystemExit(f"Unexpected nested SHA manifest file(s): {nested_sha}")
hex64 = re.compile(r"^[0-9a-f]{64}$")
man_raw = (root / "MANIFEST.sha256").read_bytes()
for bad_b, bad_nm in (
    (b"\r", "CR"),
    (b"\t", "TAB"),
    (b"\x0b", "VT"),
    (b"\x0c", "FF"),
    (b"\xc2\x85", "U+0085"),
    (b"\xe2\x80\xa8", "U+2028"),
    (b"\xe2\x80\xa9", "U+2029"),
):
    if bad_b in man_raw:
        raise SystemExit(f"Forbidden control/line-break sequence {bad_nm} in MANIFEST.sha256")
if not man_raw or not man_raw.endswith(b"\n"):
    raise SystemExit("MANIFEST.sha256 must be non-empty and end with LF (0x0A)")
man_lines = man_raw[:-1].decode("utf-8").split("\n")
if any(ln == "" for ln in man_lines):
    raise SystemExit("Blank line forbidden in MANIFEST.sha256")
listed = []
expected_hashes = {}
for ln in man_lines:
    parts = ln.split("  ", 1)
    if len(parts) != 2 or hex64.match(parts[0]) is None:
        raise SystemExit(f"Malformed MANIFEST.sha256 line (requires 64 lowercase hex chars + two spaces + path): {ln!r}")
    listed.append(parts[1])
    expected_hashes[parts[1]] = parts[0]
if len(listed) != len(set(listed)):
    raise SystemExit("Duplicate file entry in MANIFEST.sha256")
if sorted(listed) != actual:
    extra = sorted(set(actual) - set(listed))
    missing = sorted(set(listed) - set(actual))
    raise SystemExit(f"MANIFEST.sha256 inventory mismatch: unlisted={extra}, missing={missing}")
verified = 0
for rel in actual:
    h = hashlib.sha256()
    with open(root / rel, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    if h.hexdigest() != expected_hashes[rel]:
        raise SystemExit(f"SHA-256 mismatch for {rel}: got {h.hexdigest()}, expected {expected_hashes[rel]}")
    verified += 1
if verified != len(actual):
    raise SystemExit(f"Verified digest count mismatch: {verified} vs {len(actual)}")
sh = subprocess.run(["shasum", "-a", "256", "-c", "MANIFEST.sha256"], cwd=str(root), capture_output=True, text=True, check=False)
ok_lines = [ln for ln in sh.stdout.splitlines() if ln.endswith(": OK")]
if sh.returncode != 0 or sh.stderr.strip() != "" or len(ok_lines) != len(actual):
    raise SystemExit(f"shasum -a 256 -c verification failed: rc={sh.returncode}, ok={len(ok_lines)}/{len(actual)}, stderr={sh.stderr!r}")
man_sha = hashlib.sha256(man_raw).hexdigest()
if expected_man_sha:
    if man_sha != expected_man_sha:
        raise SystemExit(
            f"MANIFEST.sha256 raw digest changed during verification: got {man_sha}, expected {expected_man_sha}"
        )
if out_man_sha_file:
    pathlib.Path(out_man_sha_file).write_text(man_sha + "\n")
print(sh.stdout, end="")
print(f"MANIFEST_EXACT_INVENTORY_OK: {verified}/{len(actual)} files (0 symlinks, 0 unlisted, 0 duplicates, 0 nested manifests, exact hex digests, manifest_sha256={man_sha})")
PYEOF
}

echo "=== [0/6] Pre-run MANIFEST.sha256 hash & exact inventory verification ==="
verify_manifest_inventory "" "$TMP_WORK/init_manifest.sha256"
INIT_MANIFEST_SHA256="$(tr -d '\r\n' < "$TMP_WORK/init_manifest.sha256")"
test "${#INIT_MANIFEST_SHA256}" -eq 64

echo "=== [1/6] Layer 1: Pure Lean 4.36.0 multi-kernel verification (3 kernels / 4 runs) ==="
"$ROOT/lean/verify_lean.sh" "$TMP_WORK/lean_receipts"

echo "=== [2/6] Layer 2A: C++17 fixed-center interval Picard-Taylor verifier (-O3 and ASan+UBSan) ==="
mkdir -p "$TMP_WORK/cpp_o3" "$TMP_WORK/cpp_san"
"$CXX_BIN" -std=c++17 -Wall -Wextra -Werror -O3 -ffp-contract=off \
  "$ROOT/verifiers/verify_refrig_interval.cpp" -o "$TMP_WORK/verify_o3"
"$CXX_BIN" -std=c++17 -Wall -Wextra -Werror -O1 -g -ffp-contract=off \
  -fsanitize=address,undefined -fno-sanitize-recover=all \
  "$ROOT/verifiers/verify_refrig_interval.cpp" -o "$TMP_WORK/verify_san"
"$TMP_WORK/verify_o3" --cert "$CERT" --out-dir "$TMP_WORK/cpp_o3" > "$TMP_WORK/cpp_o3.log"
"$TMP_WORK/verify_san" --cert "$CERT" --out-dir "$TMP_WORK/cpp_san" > "$TMP_WORK/cpp_san.log"
diff -u "$TMP_WORK/cpp_o3.log" "$TMP_WORK/cpp_san.log"
diff -ru "$TMP_WORK/cpp_o3" "$TMP_WORK/cpp_san"
echo "CPP17_O3_AND_ASAN_UBSAN_IDENTICAL: PASS"

echo "=== [3/6] Layer 2B: Independent Arb + mpmath.iv (7 ODEs + 448/256 overlap + dual spectra + 4-cone Lyapunov) + PI+DB ==="
"$PYTHON_BIN" -O -B "$ROOT/verifiers/verify_refrig_arb.py" \
  --cert "$CERT" --cpp-dir "$TMP_WORK/cpp_o3" --out-json "$TMP_WORK/arb_summary.json"
"$PYTHON_BIN" -O -B "$ROOT/verifiers/verify_pi_deadband.py" --out-json "$TMP_WORK/pi_summary.json"

echo "=== [4/6] Layer 3: Immutable-binary adversarial tamper & hygiene suite ==="
"$PYTHON_BIN" -O -B "$ROOT/audit/tamper_suite.py" \
  --bundle-root "$ROOT" --cpp-bin "$TMP_WORK/verify_o3" --cpp-dir "$TMP_WORK/cpp_o3" \
  --arb-json "$TMP_WORK/arb_summary.json" --pi-json "$TMP_WORK/pi_summary.json"

echo "=== [5/6] Manuscript PDF: 2/2 bit-exact Tectonic reproducibility & 0-warning check ==="
mkdir -p "$TMP_WORK/pdf1" "$TMP_WORK/pdf2"
cp "$ROOT/paper/supermarket_refrig_hybrid_cert.tex" "$TMP_WORK/pdf1/"
cp "$ROOT/paper/supermarket_refrig_hybrid_cert.tex" "$TMP_WORK/pdf2/"
(cd "$TMP_WORK/pdf1" && TZ=UTC SOURCE_DATE_EPOCH=1798156800 "$TECTONIC_BIN" -X compile --reruns 2 --keep-logs supermarket_refrig_hybrid_cert.tex)
(cd "$TMP_WORK/pdf2" && TZ=UTC SOURCE_DATE_EPOCH=1798156800 "$TECTONIC_BIN" -X compile --reruns 2 --keep-logs supermarket_refrig_hybrid_cert.tex)
H_PDF="$(shasum -a 256 "$ROOT/paper/supermarket_refrig_hybrid_cert.pdf" | awk '{print $1}')"
H_R1="$(shasum -a 256 "$TMP_WORK/pdf1/supermarket_refrig_hybrid_cert.pdf" | awk '{print $1}')"
H_R2="$(shasum -a 256 "$TMP_WORK/pdf2/supermarket_refrig_hybrid_cert.pdf" | awk '{print $1}')"
test "$H_R1" = "$H_R2"
test "$H_R1" = "$H_PDF"
for lg in "$TMP_WORK/pdf1/supermarket_refrig_hybrid_cert.log" "$TMP_WORK/pdf2/supermarket_refrig_hybrid_cert.log"; do
  if grep -Eq "Warning|Overfull|Underfull" "$lg"; then
    echo "ERROR: TeX warning/overfull/underfull detected in $lg" >&2
    grep -E "Warning|Overfull|Underfull" "$lg" >&2
    exit 1
  fi
done
echo "PDF_2_OF_2_BIT_EXACT_AND_ZERO_WARNINGS: PASS ($H_PDF)"

echo "=== [6/6] Post-run MANIFEST.sha256 raw-digest equality & exact inventory verification ==="
verify_manifest_inventory "$INIT_MANIFEST_SHA256" ""
echo "MANIFEST_RAW_SHA256_UNCHANGED: PASS ($INIT_MANIFEST_SHA256)"
echo "=== ALL CLEAN-ROOM VERIFICATION GATES PASSED 100% ==="
