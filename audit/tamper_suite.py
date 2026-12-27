#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""
Immutable-Binary Adversarial Tamper, Table-Fidelity & Release-Hygiene Suite (python3 -O -B).

Features:
  - Compiles verifiers/verify_refrig_interval.cpp once (or uses --cpp-bin),
    verifies its SHA-256 digest before and after executing all adversarial
    JSON-certificate mutations through that exact unmodified fixed-center binary.
  - Parses literal 10-decimal centers directly from manuscript Table tab:centers
    and verifies they pass fixed-center Krawczyk inclusion in the unmodified binary.
  - Verifies lossless 169-bit arb_to_mp_iv exact-Fraction superset containment on
    edge rationals and all 640 transferred matrix entries, plus native arb.contains()
    Picard inclusion.
  - Exercises live CLI fail-closed rejection (missing summary/Jacobians, NaN and
    reversed intervals, derived period_mult violations, exact-rational threshold
    and capacity violations, singular Lyapunov preconditioners).
  - Binds every displayed numerical enclosure, mode, guard, sampling convention,
    and switching metric across README.md, tab:master, tab:itinerary, and tab:pi
    (with negative table-mutation tests).
  - Verifies duplicate-rejecting exact MANIFEST.sha256 filesystem inventory
    equality (rejecting unlisted files, duplicates, and nested SHA manifests)
    plus live 1-byte shasum tamper detection.
  - Runs a transparent SHA-256 token-hash release-wide hygiene scan (zero
    split-string assembly, zero self-exemption) over all source files, filenames,
    raw PDF bytes, and 100% of decompressed PDF Flate streams.

Zero AST assert statements. Zero broad except Exception clauses.
"""
import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zlib
import numpy as np


class AuditFailure(RuntimeError):
    """Raised whenever a tamper control or hygiene gate fails."""


def require(cond, msg):
    if not cond:
        raise AuditFailure(msg)


EXPECTED_TAMPERS = (
    # 1. Immutable-binary C++17 structural, exact-rational, closure, center, and radius controls (20)
    "cpp_bin_sha256_recorded_before_tampers",
    "cpp_cert_t2_drop_arc2",
    "cpp_cert_t1a_drop_arc8",
    "cpp_cert_t1a_wrong_guard_dir",
    "cpp_cert_t1a_wrong_threshold_169",
    "cpp_cert_t1a_exact_rat_170_plus_1e_16",
    "cpp_cert_t1a_inadmissible_comp_075",
    "cpp_cert_t1a_bad_law_ordering",
    "cpp_cert_t1a_unknown_law_name",
    "cpp_cert_t1a_break_mode_continuity",
    "cpp_cert_t1b_bad_closing_guard",
    "cpp_cert_t2_period_mult_1",
    "cpp_cert_t2_simultaneous_uoff_true",
    "cpp_cert_t3a_drop_uoff_flag",
    "cpp_cert_t3a_wrong_c_init",
    "cpp_cert_t3a_break_symmetry",
    "cpp_cert_t2_zero_radius",
    "cpp_cert_t1a_center_shifted_outside_box",
    "cpp_cert_t1a_bad_law_type",
    "cpp_cert_t2_empty_itinerary",
    # 2. Immutable-binary C++17 physical-parameter mutations (16)
    "cpp_param_M_goods",
    "cpp_param_Cp_goods",
    "cpp_param_UA_ga",
    "cpp_param_M_wall",
    "cpp_param_Cp_wall",
    "cpp_param_UA_aw",
    "cpp_param_M_air",
    "cpp_param_Cp_air",
    "cpp_param_UA_wr_max",
    "cpp_param_tau_fill",
    "cpp_param_V_suc",
    "cpp_param_V_sl",
    "cpp_param_eta_vol",
    "cpp_param_Q_airload",
    "cpp_param_m_ref_const",
    "cpp_param_c_Te0",
    # 3. Literal manuscript center replay (1; final POST SHA-256 check runs at very end after last binary call)
    "paper_tab_centers_literal_fixed_center_pass",
    # 4. Lossless 169-bit arb_to_mp_iv & native arb.contains() Picard controls (3)
    "arb_to_mp_iv_exact_edge_rationals_superset",
    "arb_to_mp_iv_all_640_matrix_entries_superset",
    "arb_picard_subset_rejects_wider_ball",
    # 5. Dual-backend spectral, nonleading contraction, eigenvector, row/col zeroing & full-period T2 negation controls (29)
    "spec_t1a_scale_1_10_fails",
    "spec_t1a_inflate_rad_fails",
    "spec_t1b_scale_1_80_fails",
    "spec_t1b_inflate_rad_fails",
    "spec_t2_scale_0_85_fails",
    "spec_t2_scale_2_50_fails",
    "spec_t2_negate_full_period_fails",
    "spec_t2_inflate_rad_fails",
    "spec_t3a_scale_0_40_fails",
    "spec_t3a_scale_3_00_nonleading_fails",
    "spec_t3a_zero_ta2_row_fails",
    "spec_t3a_zero_ta2_true_col_fails",
    "spec_t3a_negate_eig_fails",
    "spec_t3a_flip_pre_uoff_sign_fails",
    "spec_t3a_inflate_rad_fails",
    "spec_t3b_scale_0_60_fails",
    "spec_t3b_zero_ta2_row_fails",
    "spec_t3b_zero_ta2_true_col_fails",
    "spec_t3b_negate_eig_fails",
    "spec_t3b_flip_pre_uoff_sign_fails",
    "spec_t3b_inflate_rad_fails",
    "spec_t3c1_scale_0_45_fails",
    "spec_t3c1_zero_ta2_row_fails",
    "spec_t3c1_zero_ta2_true_col_fails",
    "spec_t3c1_negate_eig_fails",
    "spec_t3c1_flip_pre_uoff_sign_fails",
    "spec_t3c1_inflate_rad_fails",
    "spec_t3a_missing_pre_uoff_fails",
    "spec_t3a_flipped_pre_uoff_caught_by_mpmath_and_arb",
    # 6. 4-cone Lyapunov, Arb structural/exact-rational, overlap, and live CLI fail-closed controls (22)
    "cones_t3c2_scale_1_15_fails",
    "cones_t3c2_bad_cholesky_L_fails",
    "cones_t3c2_inflate_J_fails",
    "cones_t3c2_wrong_cpp_overlap_fails",
    "cones_t3c2_singular_Q_override_raises_verification_error",
    "cones_t3c2_shifted_cert_center_fails",
    "arb_itinerary_t2_drop_arc2_fails",
    "arb_itinerary_t2_bad_terminal_thr_5000001_fails",
    "arb_exact_rat_t1a_170_plus_1e_16_fails",
    "arb_exact_rat_t2_5_plus_1e_31_fails",
    "arb_exact_rat_t1a_inadmissible_comp_075_fails",
    "arb_exact_rat_t1a_unknown_law_fails",
    "arb_exact_rat_t2_simultaneous_uoff_true_fails",
    "arb_t2_period_mult_1_fails",
    "arb_overlap_missing_t3c2_jpre_fails",
    "arb_overlap_nan_interval_fails",
    "arb_overlap_reversed_interval_fails",
    "arb_cli_missing_cpp_summary_fails",
    "arb_cli_missing_t3c2_jpre_fails",
    "arb_cli_nan_jacobian_entry_fails",
    "arb_ode_t2_bad_center_fails",
    "arb_ode_t3c1_bad_guard_fails",
    # 7. PI+deadband & hysteresis controls (2)
    "pi_positive_control_hyst_t3a_diverges",
    "pi_two_clock_small_offset_syncs",
    # 8. Lean source & 3-kernel / 4-run receipt controls (8)
    "lean_zero_sorry_admit_native_decide_float",
    "lean_axioms_strict_standard_three_only",
    "lean_axioms_duplicate_detector_works",
    "lean_axioms_bad_axiom_detector_works",
    "lean_axioms_missing_theorem_detector_works",
    "lean_kernel_leanchecker_receipt_pass",
    "lean_kernel_nanoda_receipt_pass",
    "lean_kernel_conron_receipt_pass",
    # 9. AST, bundle hygiene, exact manifest inventory, raw-PDF + 100% Flate-stream scan (11)
    "ast_zero_assert_in_all_python_files",
    "ast_zero_broad_except_in_all_python_files",
    "bundle_zero_symlinks",
    "bundle_zero_lake_olean_pycache",
    "bundle_size_under_10mb",
    "bundle_release_wide_hygiene_zero_self_exemption",
    "pdf_creation_date_2026_12_25_and_raw_bytes_clean",
    "pdf_100pct_flate_streams_clean",
    "pdf_flate_scanner_catches_injected_sentinel",
    "manifest_exact_inventory_and_zero_nested_sha",
    "manifest_inventory_catches_unlisted_duplicate_nested_and_1byte_tamper",
    # 10. Complete table-binding fidelity & outward-rounding audit + negative mutation controls (7)
    "table_fidelity_readme_full",
    "table_fidelity_paper_tab_master_full",
    "table_fidelity_paper_tab_itinerary_full",
    "table_fidelity_paper_tab_pi_full",
    "table_audit_catches_mutated_spectrum_095699_to_011000",
    "table_audit_catches_mutated_itinerary_mode",
    "table_audit_catches_mutated_pi_comp_39_6_to_0_0",
    # 11. Permanent AI disclosure, CITATION.cff & receipts (5)
    "disclosure_present_authors_md",
    "disclosure_present_readme_md",
    "disclosure_present_paper_tex",
    "citation_cff_v1_author_orcid_mit",
    "receipts_lean_and_pdf_2of2_present",
    # 12. Extended structural, mass-linearity, proved exp_iv, narrowing, identity, table & hygiene controls (27)
    "cpp_cert_t2_repeated_6arc_fails",
    "arb_itinerary_t2_repeated_6arc_fails",
    "cpp_and_arb_mref_max_2x_mass_linearity",
    "cpp_param_mref_max_zero_fails",
    "arb_param_mref_max_zero_fails",
    "cpp_proved_exp_iv_encloses_arb_across_range",
    "t3c2_dual_backend_4d_krawczyk_deriv_and_inclusion_verified",
    "cpp_cert_t2_period_mult_4294967298_fails",
    "cpp_cert_t2_u0_4294967297_fails",
    "cpp_cert_t2_null_center_fails",
    "cpp_cert_duplicate_json_key_fails",
    "arb_overlap_rejects_cpp_pass_false",
    "arb_overlap_rejects_cpp_meta_all_pass_false",
    "arb_overlap_rejects_cpp_altered_center",
    "arb_overlap_rejects_cpp_zero_rad",
    "arb_overlap_rejects_cpp_krawczyk_norm_7",
    "arb_overlap_rejects_cpp_zero_decay",
    "arb_cli_cones_scoped_banner_not_global",
    "arb_to_mp_iv_live_852_runtime_transfers_verified",
    "manifest_inventory_catches_nested_exact_manifest_basename",
    "hygiene_catches_standalone_exclaimed_review_label",
    "table_audit_catches_readme_t2_nonlead_043720_to_000001",
    "table_audit_catches_readme_t2_taue_131_301_to_200_201",
    "table_audit_catches_readme_t1a_freq_23_8_to_999_9",
    "table_audit_catches_readme_t1a_thr_130_to_530",
    "table_audit_catches_pi_max_312e9_to_990e5",
    "table_audit_catches_pi_max_622628_to_611000",
    # 13. Full certificate-input binding, RFC 8259 Unicode-escape duplicate keys, exact-rational formatting,
    #     complete-cell table mutations, symlink-first manifest, valid JSON on failure & strict --test-exp (21)
    "arb_overlap_rejects_cpp_changed_inactive_threshold_t2_plow_134",
    "arb_overlap_rejects_cpp_cert_sha256_mismatch",
    "arb_overlap_rejects_cpp_extra_theorem_id",
    "cpp_cert_escaped_unicode_duplicate_key_fails",
    "arb_cert_escaped_unicode_duplicate_key_fails",
    "cpp_and_arb_exact_rational_directed_fmt_verified",
    "manifest_inventory_catches_nested_symlink_manifest",
    "cpp_failed_empty_itinerary_writes_valid_json",
    "cpp_test_exp_rejects_malformed_inputs",
    "table_audit_catches_master_rho_sci_suffix_1e_3",
    "table_audit_catches_readme_db_022_to_099",
    "table_audit_catches_readme_8_to_99_switches",
    "table_audit_catches_readme_t2_central_6545_to_9999",
    "table_audit_catches_readme_krawczyk_003102_to_000001",
    "table_audit_catches_readme_extra_conflicting_thresholds",
    "table_audit_catches_master_duplicate_conflicting_row",
    "table_audit_catches_itinerary_duplicate_conflicting_row",
    "table_audit_catches_pi_622628_to_622629",
    "table_audit_catches_pi_312e9_to_314e9",
    "table_audit_catches_itinerary_slope_6864_to_6810",
    # 14. Strict delimited complete-cell/unique-row table mutations, exact rational half-ULP,
    #     symlink-before-read manifest, 0-theorem valid JSON, JSON number/escape symmetry,
    #     duplicate/_meta theorem IDs, subnormal directed f64 & 0-digit sci tightness (20)
    "table_audit_catches_readme_neg_sw_hr",
    "table_audit_catches_readme_db_022e2",
    "table_audit_catches_readme_period_e_3_suffix",
    "table_audit_catches_readme_rho_lt_1e_3",
    "table_audit_catches_readme_stages_0_51_100",
    "table_audit_catches_readme_all_9_cones",
    "table_audit_catches_readme_stable_to_unstable",
    "table_audit_catches_readme_3lvl_to_2lvl",
    "table_audit_catches_readme_dup_unbold_row",
    "table_audit_catches_master_dup_textbf_row",
    "table_audit_catches_pi_dup_nospace_row",
    "table_audit_catches_readme_t2_central_6547",
    "table_audit_catches_itinerary_slope_strict_half_ulp",
    "manifest_inventory_rejects_symlink_before_hashing",
    "cpp_zero_theorems_fresh_and_prepopulated_valid_json",
    "cpp_json_rejects_leading_plus_and_leading_zero",
    "cpp_json_escapes_quote_in_guard_name_valid_output",
    "cpp_and_arb_reject_duplicate_theorem_id_and_meta",
    "arb_and_mp_subnormal_directed_f64_conversion_verified",
    "cpp_and_arb_sci_zero_digits_99_9999_tight",
    # 15. Embedded-NUL ID rejection, RFC 8259 whitespace, subnormal CLI helpers, strict hex manifest
    #     digests, unreadable-dir/symlink-root rejection, complete Markdown/LaTeX tabular/unit/header
    #     binding, displayed inequality chains, grammatical commas, exact offsets & complete axiom stream (16)
    "cpp_rejects_nul_truncated_meta_and_dup_ids",
    "cpp_json_rejects_rfc8259_non_ws_vt_and_ff",
    "cpp_test_helpers_accept_subnormal_5e_324",
    "manifest_inventory_rejects_comment_and_nonhex_digests",
    "manifest_inventory_rejects_unreadable_dir_and_symlink_root",
    "table_audit_catches_readme_8th_pipeless_row",
    "table_audit_catches_master_extra_row_before_midrule",
    "table_audit_catches_master_bar_to_mpa",
    "table_audit_catches_itinerary_8_to_81_switches",
    "table_audit_catches_pi_60s_to_30s_rack_clock",
    "table_audit_catches_readme_t2_displayed_false_subset",
    "table_audit_catches_readme_t3b_displayed_false_gt",
    "table_audit_catches_tex_t3c2_displayed_incl_ge_1",
    "table_audit_catches_pi_malformed_comma_3_9_6",
    "table_audit_catches_pi_inexact_offset_1e_4_plus_9e_13",
    "lean_axioms_rejects_extra_15th_and_no_axiom_dup",
    # 16. Anchored 4-cone/deriv displays, single-line tabular uniqueness & outside-tabular hygiene,
    #     CommonMark heading rule, strict LF-only manifest + standalone shasum, lexical trailing-dot
    #     symlink rejection, strict comma-separated axiom grammar, explicit powers-of-ten math cells,
    #     and direct 4-arc ordinary-closure T2 containment replay (9)
    "table_audit_catches_t3c2_4cone_lt_0",
    "table_audit_catches_t3c2_deriv_extra_10_m2",
    "table_audit_catches_extra_inline_tabular_all_3_tables",
    "table_audit_catches_readme_hash_prefixed_8th_row",
    "manifest_inventory_rejects_tab_only_and_u2028_lines",
    "verify_all_rejects_symlink_root_trailing_dot_alias",
    "lean_axioms_rejects_empty_and_duplicate_axiom_fields",
    "table_audit_catches_pi_programming_sci_3_02e_9",
    "cpp_t2_direct_4arc_ordinary_closure_contained_in_doubled_half",
    # 17. Comment-stripped theorem-scoped TeX checks, exact tabular colspecs, strict GFM/CommonMark
    #     table termination, unique tab:centers rows, raw manifest digest immutability, domain-only
    #     negative-control diagnostics, and lexical normpath symlink dotdot rejection (8)
    "table_audit_catches_commented_4cone_above_false_lt_0",
    "table_audit_catches_commented_deriv_above_extra_10_m2",
    "table_audit_catches_master_colspec_minus_injection",
    "table_audit_catches_readme_nbsp_hash_8th_row",
    "table_audit_catches_centers_duplicate_t2_row",
    "manifest_inventory_rejects_reordered_manifest_digest",
    "expect_fail_rejects_unrelated_runtime_error",
    "verify_all_rejects_symlink_root_dotdot_alias",
    # 18. Raw-path symlink/dotdot traversal rejection, README HTML comment stripping/rejection,
    #     LaTeX macro-redefinition & comment-escape/CR hardening, strict Arb JSON parsing,
    #     and direct T2 + PI excursion README binding (6)
    "verify_all_rejects_symlink_dir_dotdot_other_dir",
    "table_audit_catches_readme_html_comment_hiding",
    "table_audit_catches_tex_macro_redef_let_def",
    "table_audit_catches_tex_comment_escape_join_and_cr",
    "arb_json_rejects_nonfinite_surrogate_and_str_bool_center",
    "table_audit_catches_readme_direct_t2_and_pi_excursion_tamper",
    "cpp_bin_sha256_immutable_after_all_tampers",
)


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def sha256_token(tok):
    return hashlib.sha256(tok.lower().encode("utf-8")).hexdigest()


# Transparent SHA-256 token-hash hygiene specification (zero split-string assembly, zero self-exemption).
_FORBIDDEN_PATH_ROOT_SHA256 = frozenset(['4ea140588150773ce3aace786aeef7f4049ce100fa649c94fbbddb960f1da942', '7dfb4cf67742cb0660305e56ef816c53fcec892cae7f6ee39b75f34e659d672c'])
_FORBIDDEN_ALPHANUM_PREFIX_SHA256 = frozenset(['7581e0d493f6ab3fc525c4dce2a5f835c0399ebb3207d49e609cbccb2d902a42', '867b4bf4357a7c0e415ffd537f61ea8785dd47113104000b534a130c98a42ce8'])
_FORBIDDEN_REVIEW_WORD_SHA256 = frozenset(['428a2dd7e69302a8b85e95530e0d7fc17767d8b87ae5b31f678a93c3fae4646b'])
_FORBIDDEN_EXACT_TOKEN_SHA256 = frozenset(['22261f8500403019224c8b04d3450382a07917fae29268dbfe2cb88e59d9cc80', '493ea37c8d7f9bcb4b5fa4514ef7ceda529204d12164e9183ef3bf495d801f63', '57de4cf40144bdf7d00010f2f5557a7d642c2b9705309bfade167dd313e2ca93', '693b286515bd1dd00865e7b60e4e53556537bbe4b1cc90ab608d94eb7c56fdc6', '9d0c52ae7023170cf8437d8683aeee910389238e7792b12c08f04f15c305ca9a', 'b41561cf03183c9187b6f1351b452fc7cd335f48380664f405e2686cd02d6f3e', 'b4210ac5d2f7533329d7c9cc9de402c5bfe65375384582bc52e9ea0e487fe42c', 'badc194db2c72e19accb589d987a3a2b588fb87a723194ef6b6ec610b1aaafb9', 'c857d09db23e6822e3600bc06ad8d58f92ed62bc8efd81c753f77048662cb97d', 'd2dae6d1b4625413eade8cafcb06d6d000fdb57d963fc3c5c497084d42288319', 'e12ce8285efc67c6d93d3a122e2589ed95089bcbb775ba5634d94e2b8385db07'])

_POSIX_PATH_PAT = re.compile(r"(?:^|[\s(\[\"'=:])/([A-Za-z]+)/[A-Za-z0-9._-]+")
_WIN_PATH_PAT = re.compile(r"[A-Za-z]:\\([A-Za-z]+)\\")
_WORD_PAT = re.compile(r"[A-Za-z0-9]+")
_ALPHANUM_PAT = re.compile(r"^([A-Za-z]+)([0-9]+)$")
_REVIEW_PAIR_PAT = re.compile(r"\b([A-Za-z]+)\s+([BMm][0-9]+)\b")
_REVIEW_PAREN_PAT = re.compile(r"\(([BMm][0-9]+!?)\)")
_REVIEW_BANG_PAT = re.compile(r"\b([BMm][0-9]+!)(?![A-Za-z0-9_])")


def scan_release_hygiene(text, label, extra_token_hashes=None):
    extra = extra_token_hashes or frozenset()
    for m in _POSIX_PATH_PAT.finditer(text):
        if sha256_token(m.group(1)) in _FORBIDDEN_PATH_ROOT_SHA256:
            raise AuditFailure(f"Forbidden host path root matched in {label}")
    for m in _WIN_PATH_PAT.finditer(text):
        if sha256_token(m.group(1)) in _FORBIDDEN_PATH_ROOT_SHA256:
            raise AuditFailure(f"Forbidden Windows host path root matched in {label}")
    for m in _WORD_PAT.finditer(text):
        tok = m.group(0)
        th = sha256_token(tok)
        if th in _FORBIDDEN_EXACT_TOKEN_SHA256 or th in extra:
            raise AuditFailure(f"Forbidden identifier token matched in {label} (hash={th[:12]})")
        am = _ALPHANUM_PAT.match(tok)
        if am is not None and sha256_token(am.group(1)) in _FORBIDDEN_ALPHANUM_PREFIX_SHA256:
            raise AuditFailure(f"Forbidden draft-series identifier matched in {label}")
    for m in _REVIEW_PAIR_PAT.finditer(text):
        if sha256_token(m.group(1)) in _FORBIDDEN_REVIEW_WORD_SHA256:
            raise AuditFailure(f"Forbidden review tracking pair matched in {label}")
    if _REVIEW_PAREN_PAT.search(text) is not None or _REVIEW_BANG_PAT.search(text) is not None:
        raise AuditFailure(f"Forbidden parenthesized/exclaimed review label matched in {label}")


def extract_all_pdf_streams(pdf_bytes):
    streams = []
    pat = re.compile(rb"<<(.*?)>>\s*stream\r?\n", re.DOTALL)
    pos = 0
    while True:
        m = pat.search(pdf_bytes, pos)
        if m is None:
            break
        dict_bytes = m.group(1)
        start = m.end()
        len_m = re.search(rb"/Length\s+(\d+)\b", dict_bytes)
        if len_m is not None:
            slen = int(len_m.group(1))
            raw = pdf_bytes[start : start + slen]
            e_idx = pdf_bytes.find(b"endstream", start + slen)
            require(e_idx >= 0, "Malformed PDF: missing endstream after /Length")
            pos = e_idx + 9
        else:
            e_idx = pdf_bytes.find(b"endstream", start)
            require(e_idx >= 0, "Malformed PDF: missing endstream")
            raw = pdf_bytes[start:e_idx]
            if raw.endswith(b"\r\n"):
                raw = raw[:-2]
            elif raw.endswith((b"\n", b"\r")):
                raw = raw[:-1]
            pos = e_idx + 9
        if b"/FlateDecode" in dict_bytes:
            try:
                streams.append(zlib.decompress(raw))
            except zlib.error as exc:
                raise AuditFailure(f"Failed to decompress PDF FlateDecode stream: {exc}") from exc
        else:
            streams.append(raw)
    return streams


def parse_lean_axioms_strict(text, expected_theorems):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_trailer = (
        f"AXIOMS_GATE: PASS ({len(expected_theorems)}/{len(expected_theorems)} theorems, "
        f"subset (standard axioms only) of {sorted(allowed)}, 0 duplicates)"
    )
    stripped = text.rstrip("\r\n")
    lines = stripped.splitlines()
    require(len(lines) >= 2 and lines[-1] == expected_trailer,
            f"Missing or malformed AXIOMS_GATE trailer in axioms receipt: {lines[-1] if lines else ''!r}")
    body = "\n".join(lines[:-1])
    entry_pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.MULTILINE | re.DOTALL,
    )
    seen = []
    pos = 0
    for m in entry_pat.finditer(body):
        gap = body[pos:m.start()].strip()
        require(gap == "", f"Unexpected text between Lean axiom reports: {gap!r}")
        pos = m.end()
        thm = m.group(1)
        require(thm not in seen, f"Duplicate #print axioms entry for {thm}")
        ax_raw = m.group(2)
        if ax_raw is not None:
            raw_fields = ax_raw.split(",")
            ax_list = []
            for rf in raw_fields:
                tok = rf.strip()
                require(tok != "", f"Empty axiom field in {thm}: [{ax_raw}]")
                require(tok not in ax_list, f"Duplicate axiom {tok!r} in {thm}: [{ax_raw}]")
                require(tok in allowed, f"Disallowed Lean axiom {tok!r} in {thm}")
                ax_list.append(tok)
        seen.append(thm)
    tail = body[pos:].strip()
    require(tail == "", f"Unexpected trailing text in Lean axiom receipt: {tail!r}")
    require(seen == list(expected_theorems), f"Lean axiom theorem list mismatch: seen={seen} != expected={list(expected_theorems)}")
    return seen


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
            require(not stat.S_ISLNK(st_cur.st_mode), f"Release root path traverses symlink: {cur} (from {orig_raw})")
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
            raise AuditFailure(f"Release root path traverses symlink: {cand} (from {orig_raw})")
        cur = cand


def verify_manifest_inventory(root_dir, verify_hashes=True, run_shasum=True, expected_manifest_sha256=None):
    raw_in = str(root_dir)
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
    ok_macos_os = sys.platform == "darwin" and any(
        (ap == pfx and rp == f"/private{pfx}") or (ap.startswith(pfx + "/") and rp == "/private" + ap)
        for pfx in ("/tmp", "/var")
    )
    require(
        rp == ap or ok_macos_os,
        f"Release root realpath differs from abspath: {raw_in!r} (abspath={ap!r}, realpath={rp!r})",
    )
    raw_root_str = rp
    st_root = os.lstat(raw_root_str)
    require(not stat.S_ISLNK(st_root.st_mode), f"Release root itself is a symlink: {raw_root_str}")
    require(stat.S_ISDIR(st_root.st_mode), f"Release root is not a directory: {raw_root_str}")
    root_path = pathlib.Path(raw_root_str)
    symlinks = []
    non_reg = []
    actual = []
    has_root_manifest = False

    def _on_walk_error(exc):
        raise AuditFailure(f"Directory traversal error (inaccessible subtree): {exc}") from exc

    for dirpath, dirnames, filenames in os.walk(root_path, followlinks=False, onerror=_on_walk_error):
        dp = pathlib.Path(dirpath)
        for name in list(dirnames):
            fp = dp / name
            rel = fp.relative_to(root_path).as_posix()
            st = os.lstat(fp)
            if stat.S_ISLNK(st.st_mode):
                symlinks.append(rel)
                dirnames.remove(name)
            elif not stat.S_ISDIR(st.st_mode):
                non_reg.append(rel)
                dirnames.remove(name)
        for name in filenames:
            fp = dp / name
            rel = fp.relative_to(root_path).as_posix()
            st = os.lstat(fp)
            if stat.S_ISLNK(st.st_mode):
                symlinks.append(rel)
            elif not stat.S_ISREG(st.st_mode):
                non_reg.append(rel)
            elif rel == "MANIFEST.sha256":
                has_root_manifest = True
            else:
                actual.append(rel)
    require(len(symlinks) == 0, f"Unexpected symlink(s) in release tree: {sorted(symlinks)}")
    require(len(non_reg) == 0, f"Unexpected non-regular file(s) in release tree: {sorted(non_reg)}")
    require(has_root_manifest, f"Missing regular root MANIFEST.sha256 in {raw_root_str}")
    actual.sort()
    nested = [
        rel for rel in actual
        if rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
    ]
    require(len(nested) == 0, f"Unexpected nested SHA manifest file(s): {nested}")
    hex64 = re.compile(r"^[0-9a-f]{64}$")
    man_raw = (root_path / "MANIFEST.sha256").read_bytes()
    for bad_b, bad_nm in (
        (b"\r", "CR"),
        (b"\t", "TAB"),
        (b"\x0b", "VT"),
        (b"\x0c", "FF"),
        (b"\xc2\x85", "U+0085"),
        (b"\xe2\x80\xa8", "U+2028"),
        (b"\xe2\x80\xa9", "U+2029"),
    ):
        require(bad_b not in man_raw, f"Forbidden control/line-break sequence {bad_nm} in MANIFEST.sha256")
    require(len(man_raw) > 0 and man_raw.endswith(b"\n"), "MANIFEST.sha256 must be non-empty and end with LF (0x0A)")
    try:
        man_text = man_raw[:-1].decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AuditFailure(f"MANIFEST.sha256 is not valid UTF-8: {exc}") from exc
    man_lines = man_text.split("\n")
    require(all(ln != "" for ln in man_lines), "Blank line forbidden in MANIFEST.sha256")
    listed = []
    expected_hashes = {}
    for ln in man_lines:
        parts = ln.split("  ", 1)
        require(
            len(parts) == 2 and hex64.match(parts[0]) is not None,
            f"Malformed MANIFEST.sha256 line (requires 64 lowercase hex digits + two spaces + path): {ln!r}",
        )
        listed.append(parts[1])
        expected_hashes[parts[1]] = parts[0]
    require(len(listed) == len(set(listed)), "Duplicate entry in MANIFEST.sha256")
    require(
        sorted(listed) == actual,
        f"MANIFEST.sha256 inventory mismatch: unlisted={sorted(set(actual)-set(listed))}, missing={sorted(set(listed)-set(actual))}",
    )
    man_sha = hashlib.sha256(man_raw).hexdigest()
    if expected_manifest_sha256 is not None:
        require(
            man_sha == expected_manifest_sha256,
            f"MANIFEST.sha256 raw digest changed: got {man_sha}, expected {expected_manifest_sha256}",
        )
    if verify_hashes:
        verified = 0
        for rel in actual:
            got = sha256_file(root_path / rel)
            require(got == expected_hashes[rel], f"MANIFEST.sha256 digest mismatch for {rel}: got {got}, expected {expected_hashes[rel]}")
            verified += 1
        require(verified == len(actual), f"Verified digest count mismatch: {verified} vs {len(actual)}")
        if run_shasum:
            sh = subprocess.run(["shasum", "-a", "256", "-c", "MANIFEST.sha256"], cwd=str(root_path), capture_output=True, text=True, check=False)
            ok_lines = [ln for ln in sh.stdout.splitlines() if ln.endswith(": OK")]
            require(
                sh.returncode == 0 and sh.stderr.strip() == "" and len(ok_lines) == len(actual),
                f"shasum -a 256 -c failed on {raw_root_str}: rc={sh.returncode}, ok={len(ok_lines)}/{len(actual)}, stderr={sh.stderr!r}",
            )
    return len(actual)


def mpi_raw_to_fraction(raw):
    sign, man, exp, _bc = raw
    if man == 0:
        return Fraction(0)
    val = Fraction(man) * (Fraction(2) ** exp if exp >= 0 else Fraction(1, 2 ** (-exp)))
    return -val if sign else val


def arb_end_to_fraction(end_val):
    if end_val.is_zero():
        return Fraction(0)
    m, e = end_val.man_exp()
    mi, ei = int(m), int(e)
    return Fraction(mi) * (Fraction(2) ** ei if ei >= 0 else Fraction(1, 2 ** (-ei)))


def write_mutated_J(src_path, dst_path, mode):
    arr = np.loadtxt(src_path)
    out = arr.copy()
    if mode == "scale_1_10":
        out = arr * 1.10
    elif mode == "scale_1_80":
        out = arr * 1.80
    elif mode == "scale_0_85":
        out = arr * 0.85
    elif mode == "scale_2_50":
        out = arr * 2.50
    elif mode == "scale_0_40":
        out = arr * 0.40
    elif mode == "scale_3_00":
        out = arr * 3.00
    elif mode == "scale_0_60":
        out = arr * 0.60
    elif mode == "scale_0_45":
        out = arr * 0.45
    elif mode == "negate":
        out = np.column_stack([-arr[:, 1], -arr[:, 0]])
    elif mode == "inflate":
        mid = 0.5 * (arr[:, 0] + arr[:, 1])
        out = np.column_stack([mid - 0.8, mid + 0.8])
    elif mode == "zero_ta2_row":
        out[6 * 8 : 7 * 8, :] = 0.0
    elif mode == "zero_ta2_col":
        for row_i in range(8):
            out[row_i * 8 + 6, :] = 0.0
    else:
        raise AuditFailure(f"Unknown J mutation mode: {mode}")
    lo = np.minimum(out[:, 0], out[:, 1])
    hi = np.maximum(out[:, 0], out[:, 1])
    with open(dst_path, "w") as f:
        for k in range(64):
            f.write(f"{lo[k]:.17e} {hi[k]:.17e}\n")


def parse_sci_frac(s):
    m = re.match(r"^\s*([+-]?[0-9]+\.[0-9]+)\\times\s*10\^\{([+-]?\d+)\}\s*$", s)
    require(m is not None, f"Could not parse LaTeX scientific value: {s!r}")
    e10 = int(m.group(2))
    return Fraction(m.group(1)) * (Fraction(10) ** e10 if e10 >= 0 else Fraction(1, 10 ** (-e10)))


def _require_single_match(pat, txt, ctx):
    ms = list(re.finditer(pat, txt))
    require(len(ms) == 1, f"{ctx}: expected exactly 1 match for {pat!r}, got {len(ms)} in {txt!r}")
    return ms[0]


def _frac_f(x):
    return Fraction.from_float(float(x))


def _check_outward_iv_frac(lo_s, hi_s, exact_lo, exact_hi, ctx):
    require(
        Fraction(lo_s) <= _frac_f(exact_lo) and Fraction(hi_s) >= _frac_f(exact_hi),
        f"{ctx}: [{lo_s}, {hi_s}] inward vs [{exact_lo:.17g}, {exact_hi:.17g}]",
    )


def _pow10_frac(e10):
    return Fraction(10) ** e10 if e10 >= 0 else Fraction(1, 10 ** (-e10))


def _strip_latex_num_markup(cell):
    s = cell.strip()
    if s.startswith("$") and s.endswith("$"):
        s = s[1:-1].strip()
    if s.startswith(r"\mathbf{") and s.endswith("}"):
        s = s[8:-1].strip()
    return s


def _parse_grouped_decimal_str(s):
    """Parse plain or grammatically valid thousands-grouped decimal (rejects malformed commas like 3,9.6)."""
    if "," in s or "{,}" in s:
        m = re.match(r"^([+-]?\d{1,3}(?:(?:,|\{,\})\d{3})+)(?:\.(\d+))?$", s)
        require(m is not None, f"Malformed thousands-grouped number: {s!r}")
        int_clean = m.group(1).replace("{,}", "").replace(",", "")
        frac_part = m.group(2)
        clean = f"{int_clean}.{frac_part}" if frac_part is not None else int_clean
        return Fraction(clean), len(frac_part or "")
    m_fix = re.match(r"^([+-]?\d+)(?:\.(\d+))?$", s)
    require(m_fix is not None, f"Cannot parse plain decimal value: {s!r}")
    return Fraction(s), len(m_fix.group(2) or "")


def _parse_displayed_exact_frac_and_half_ulp(cell):
    """Return exact (Fraction(displayed_value), Fraction(exact_half_ulp_of_last_place))."""
    s = _strip_latex_num_markup(cell)
    m_pow = re.match(r"^10\^\{([+-]?\d+)\}$", s)
    if m_pow is not None:
        return _pow10_frac(int(m_pow.group(1))), Fraction(0)
    m_lsci = re.match(r"^([+-]?\d+(?:\.(\d+))?)\s*\\times\s*10\^\{([+-]?\d+)\}$", s)
    if m_lsci is not None:
        frac_d = len(m_lsci.group(2) or "")
        e10 = int(m_lsci.group(3))
        val = Fraction(m_lsci.group(1)) * _pow10_frac(e10)
        return val, Fraction(1, 2) * _pow10_frac(e10 - frac_d)
    # Programming-language exponent syntax (e.g. 3.02e-9) is forbidden in manuscript math cells;
    # explicit powers of ten (\times 10^{...}) are required.
    require(
        re.match(r"^[+-]?\d+(?:\.\d+)?[eE][+-]?\d+$", s) is None,
        f"Programming scientific notation forbidden in manuscript math cell (use \\times 10^{{...}}): {cell!r}",
    )
    val_q, frac_d = _parse_grouped_decimal_str(s)
    return val_q, Fraction(1, 2) * _pow10_frac(-frac_d)


def _check_exact_half_ulp(cell, exact_val_frac, ctx):
    disp_q, half_ulp_q = _parse_displayed_exact_frac_and_half_ulp(cell)
    require(
        abs(disp_q - exact_val_frac) <= half_ulp_q,
        f"{ctx}: displayed {cell!r} ({float(disp_q):.12g}) exceeds exact half-ULP ({float(half_ulp_q):.3e}) vs {float(exact_val_frac):.12g}",
    )


def _t2_efolding_bounds_arb(cpp_t2, ex_lam_lo, ex_lam_hi):
    """Directed 160-bit Arb logarithmic enclosures for T2 e-folding interval (hours) & exact central estimate (seconds)."""
    from flint import arb as _arb, ctx as _fctx
    old_prec = _fctx.prec
    _fctx.prec = 160
    try:
        t_lo_a = _arb(cpp_t2["T_lo"])
        t_hi_a = _arb(cpp_t2["T_hi"])
        l_lo_a = _arb(ex_lam_lo)
        l_hi_a = _arb(ex_lam_hi)
        tau_lo_iv = t_lo_a / (_arb(3600) * l_hi_a.log())
        tau_hi_iv = t_hi_a / (_arb(3600) * l_lo_a.log())
        t_mid_a = (t_lo_a + t_hi_a) / _arb(2)
        l_mid_a = (l_lo_a + l_hi_a) / _arb(2)
        ctr_iv = t_mid_a / l_mid_a.log()
        return (
            arb_end_to_fraction(tau_lo_iv.lower()),
            arb_end_to_fraction(tau_hi_iv.upper()),
            arb_end_to_fraction(ctr_iv.lower()),
            arb_end_to_fraction(ctr_iv.upper()),
        )
    finally:
        _fctx.prec = old_prec


def check_spectrum_cell_outward(tid, cell_txt, arb_sum, cpp_sum=None, is_master_cell=False, th_cert=None):
    sp = arb_sum["spectrum_dual"]
    c_strip = cell_txt.replace("\\\\", "").strip()
    if is_master_cell:
        if tid in ("T1A", "T1B"):
            m = re.match(r"^\$\\rho\s*\\le\s*([0-9]+\.[0-9]+)\s*<\s*1\$$", c_strip)
            require(m is not None, f"tab:master {tid}: malformed complete spectrum cell {c_strip!r}")
            val = Fraction(m.group(1))
            exact_hi = max(sp[tid]["rho_mp"], sp[tid]["rho_arb"])
            require(val >= _frac_f(exact_hi) and val < 1, f"tab:master {tid}: rho bound {val} fails outward check vs {exact_hi}")
        elif tid == "T2":
            m = re.match(r"^\$\\lambda_1\s*\\in\s*\[([0-9]+\.[0-9]+),\s*([0-9]+\.[0-9]+)\]\$$", c_strip)
            require(m is not None, f"tab:master T2: malformed complete spectrum cell {c_strip!r}")
            ex_lo = min(sp["T2"]["lam1_lo_mp"], sp["T2"]["lam1_lo_arb"])
            ex_hi = max(sp["T2"]["lam1_hi_mp"], sp["T2"]["lam1_hi_arb"])
            _check_outward_iv_frac(m.group(1), m.group(2), ex_lo, ex_hi, "tab:master T2 lam1")
            require(Fraction(m.group(1)) > 1, "tab:master T2 lam1_lo <= 1")
        elif tid in ("T3A", "T3B", "T3C-1"):
            m = re.match(r"^\$\\lambda_\\perp\s*\\in\s*\[([0-9]+\.[0-9]+),\s*([0-9]+\.[0-9]+)\]\$$", c_strip)
            require(m is not None, f"tab:master {tid}: malformed complete spectrum cell {c_strip!r}")
            ex_lo = min(sp[tid]["lam_lo_mp"], sp[tid]["lam_lo_arb"])
            ex_hi = max(sp[tid]["lam_hi_mp"], sp[tid]["lam_hi_arb"])
            _check_outward_iv_frac(m.group(1), m.group(2), ex_lo, ex_hi, f"tab:master {tid} lam_perp")
            require(Fraction(m.group(1)) > 1, f"tab:master {tid} lam_perp_lo <= 1")
        elif tid == "T3C-2":
            m = re.match(r"^\$\\max_4\s*\\\|J_k\\\|_P\s*\\le\s*([0-9]+\.[0-9]+)\$$", c_strip)
            require(m is not None, f"tab:master T3C-2: malformed complete spectrum cell {c_strip!r}")
            val = Fraction(m.group(1))
            ex_hi = arb_sum["t3c2_all4_cones"]["max_norm"]
            require(val >= _frac_f(ex_hi) and val < 1, f"tab:master T3C-2: max_norm {val} inward vs {ex_hi}")
        return

    # Complete-cell anchored README Certified Dynamical Verdict grammar (consumes entire cell ^...$)
    if tid in ("T1A", "T1B"):
        m = re.match(
            r"^\*\*Exponentially stable asymmetric attractor\*\* \(\$\\rho \\le ([0-9]+\.[0-9]+) < 1\$, (\d+) transverse switches\)$",
            c_strip,
        )
        require(m is not None, f"README {tid}: malformed complete verdict cell {c_strip!r}")
        val = Fraction(m.group(1))
        exact_hi = max(sp[tid]["rho_mp"], sp[tid]["rho_arb"])
        require(val >= _frac_f(exact_hi) and val < 1, f"README {tid}: rho bound {val} fails outward check vs {exact_hi}")
        if th_cert is not None:
            require(int(m.group(2)) == len(th_cert["arcs"]),
                    f"README {tid}: switch count {m.group(2)} != {len(th_cert['arcs'])}")
    elif tid == "T2":
        m = re.match(
            r"^\*\*Codimension-1 anti-phase saddle\*\* "
            r"\(\$\\lambda_1 \\in \[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\] > 1\$, "
            r"\$\\lvert\\lambda_\{2\.\.8\}\\rvert \\le ([0-9]+\.[0-9]+) < 1\$, "
            r"\$\\tau_e \\in \[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]\\,\\mathrm\{h\}\$, "
            r"central \$\\approx (\d+)\\,\\mathrm\{s\}\$\)$",
            c_strip,
        )
        require(m is not None, f"README T2: malformed complete verdict cell {c_strip!r}")
        ex_lo = min(sp["T2"]["lam1_lo_mp"], sp["T2"]["lam1_lo_arb"])
        ex_hi = max(sp["T2"]["lam1_hi_mp"], sp["T2"]["lam1_hi_arb"])
        _check_outward_iv_frac(m.group(1), m.group(2), ex_lo, ex_hi, "README T2 lam1")
        require(Fraction(m.group(1)) > 1, "README T2 lam1_lo <= 1")
        r_hi = Fraction(m.group(3))
        ex_r = max(sp["T2"]["rest_ub_mp"], sp["T2"]["rest_ub_arb"])
        require(r_hi >= _frac_f(ex_r) and r_hi < 1, f"README T2: rest_ub {r_hi} inward vs {ex_r}")
        require(cpp_sum is not None, "T2.tau_e requires cpp_sum")
        tau_lo_q, tau_hi_q, ctr_lo_q, ctr_hi_q = _t2_efolding_bounds_arb(cpp_sum["T2"], ex_lo, ex_hi)
        require(
            Fraction(m.group(4)) <= tau_lo_q and Fraction(m.group(5)) >= tau_hi_q,
            f"README T2 tau_e [{m.group(4)}, {m.group(5)}] inward vs Arb [{float(tau_lo_q):.6f}, {float(tau_hi_q):.6f}]",
        )
        # Strict containment of entire Arb enclosure inside [d - 1/2, d + 1/2]
        ctr_disp = Fraction(int(m.group(6)))
        require(
            ctr_hi_q - Fraction(1, 2) <= ctr_disp <= ctr_lo_q + Fraction(1, 2),
            f"README T2 central e-folding {m.group(6)} fails strict containment half-ULP vs Arb [{float(ctr_lo_q):.6f}, {float(ctr_hi_q):.6f}] s",
        )
    elif tid in ("T3A", "T3B", "T3C-1"):
        m = re.match(
            r"^\*\*Exponentially unstable synchronization\*\* "
            r"\(\$\\lambda_\\perp \\in \[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\] > 1\$, "
            r"nonlinear invariant cone on \$\\\{1\\prec 2\\\}\$ & \$\\\{2\\prec 1\\\}\$\)$",
            c_strip,
        )
        require(m is not None, f"README {tid}: malformed complete verdict cell {c_strip!r}")
        ex_lo = min(sp[tid]["lam_lo_mp"], sp[tid]["lam_lo_arb"])
        ex_hi = max(sp[tid]["lam_hi_mp"], sp[tid]["lam_hi_arb"])
        _check_outward_iv_frac(m.group(1), m.group(2), ex_lo, ex_hi, f"README {tid} lam_perp")
        require(Fraction(m.group(1)) > 1, f"README {tid} lam_perp_lo <= 1")
    elif tid == "T3C-2":
        m = re.match(
            r"^\*\*Section-initialized exponentially stable synchronization\*\* across "
            r"\*\*all (\d+) Bouligand cones\*\* "
            r"\(dual-backend \$\\max_k \\lVert J_k \\rVert_P \\le ([0-9]+\.[0-9]+) < 1\$\)$",
            c_strip,
        )
        require(m is not None, f"README T3C-2: malformed complete verdict cell {c_strip!r}")
        c4 = arb_sum["t3c2_all4_cones"]
        require(int(m.group(1)) == len(c4["norms_arb"]) == 4, f"README T3C-2: cone count {m.group(1)} != 4")
        val = Fraction(m.group(2))
        ex_hi = c4["max_norm"]
        require(val >= _frac_f(ex_hi) and val < 1, f"README T3C-2: max_norm {val} inward vs {ex_hi}")


def _strip_readme_html_comments(readme_txt):
    """Strip well-formed HTML comments <!-- ... --> while rejecting malformed/unbalanced comment markers."""
    out = []
    pos = 0
    n = len(readme_txt)
    while pos < n:
        start = readme_txt.find("<!--", pos)
        if start == -1:
            tail = readme_txt[pos:]
            require("-->" not in tail, "Unexpected closing HTML comment marker '-->' in README.md")
            out.append(tail)
            break
        prefix = readme_txt[pos:start]
        require("-->" not in prefix, "Unexpected closing HTML comment marker '-->' before '<!--' in README.md")
        out.append(prefix)
        end = readme_txt.find("-->", start + 4)
        require(end != -1, "Unclosed HTML comment '<!--' in README.md")
        pos = end + 3
    stripped = "".join(out)
    require("<!--" not in stripped and "-->" not in stripped, "Nested or malformed HTML comment remains in README.md")
    return stripped


def _extract_readme_main_table_rows(readme_txt):
    expected_header = (
        "| Theorem | Rack Controller Law | Whole-Box Period $T^*$ [s] | "
        "Rigorous Global $P(t)$ [bar] | Rigorous Avg. Power $\\bar{W}$ [W] | Certified Dynamical Verdict |"
    )
    # Line framing for this repository's README.md: split strictly on ASCII LF (stripping at most one trailing CR)
    lines = [ln[:-1] if ln.endswith("\r") else ln for ln in readme_txt.split("\n")]
    fence_open_pat = re.compile(r"^ {0,3}(`{3,}|~{3,})")
    gfm_sep_pat = re.compile(r"^ {0,3}(?:\|[ \t]*)?:?-{1,}:?(?:[ \t]*\|[ \t]*:?-{1,}:?)+[ \t]*(?:\|[ \t]*)?$")
    in_fence_char = None
    in_fence_len = 0
    non_fenced_indices = set()
    sep_indices = []
    hdr_idx = None
    for idx, ln in enumerate(lines):
        if in_fence_char is not None:
            m_close = re.match(r"^ {0,3}(" + re.escape(in_fence_char) + r"{3,})[ \t]*$", ln)
            if m_close is not None and len(m_close.group(1)) >= in_fence_len:
                in_fence_char = None
                in_fence_len = 0
            continue
        m_open = fence_open_pat.match(ln)
        if m_open is not None:
            tok = m_open.group(1)
            if tok[0] != "`" or "`" not in ln[m_open.end():]:
                in_fence_char = tok[0]
                in_fence_len = len(tok)
                continue
        non_fenced_indices.add(idx)
        # Reject indented code blocks (4+ spaces or leading tab): only 0-3 ASCII spaces permitted before pipe!
        if re.match(r"^ {0,3}\|", ln) is not None and ln.lstrip(" ").rstrip(" \t") == expected_header:
            require(hdr_idx is None, "Duplicate README main theorem table header")
            hdr_idx = idx
        if gfm_sep_pat.match(ln) is not None:
            sep_indices.append(idx)
    require(hdr_idx is not None, "Could not locate exact non-indented non-fenced README main theorem table header")
    require(
        len(sep_indices) == 1 and sep_indices[0] == hdr_idx + 1,
        f"Expected exactly 1 GFM table separator in README.md at line {hdr_idx + 2}, found lines {[i + 1 for i in sep_indices]}",
    )
    require(
        hdr_idx + 1 < len(lines) and re.match(r"^ {0,3}\|(?:[ \t]*-+[ \t]*\|){6}[ \t]*$", lines[hdr_idx + 1]),
        "Malformed README main theorem table separator",
    )
    # Terminate ONLY on blank line (ASCII space/tab), ATX heading (0-3 ASCII spaces + 1-6 '#' + space/tab/EOL),
    # thematic break, or fenced code block opening.
    data_lines = []
    pos = hdr_idx + 2
    blank_pat = re.compile(r"^[ \t]*$")
    atx_hdr_pat = re.compile(r"^ {0,3}#{1,6}(?:[ \t]+|$)")
    thematic_pat = re.compile(r"^ {0,3}(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$")
    while pos < len(lines):
        raw_ln = lines[pos]
        if (
            pos not in non_fenced_indices
            or blank_pat.match(raw_ln) is not None
            or atx_hdr_pat.match(raw_ln) is not None
            or thematic_pat.match(raw_ln) is not None
        ):
            break
        require(re.match(r"^(?: {4,}|\t)", raw_ln) is None, f"README table row has indented code-block whitespace: {raw_ln!r}")
        data_lines.append(raw_ln.strip(" \t"))
        pos += 1
    return data_lines


def check_table_fidelity_readme(readme_txt, cpp_sum, arb_sum, base_cert, pi_sum=None, t2_direct_4arc=None):
    # Strip HTML comments BEFORE extracting visible GFM table and audited values so hidden real content cannot mask fake visible content.
    visible_txt = _strip_readme_html_comments(readme_txt)
    th_map = {th["id"]: th for th in base_cert["theorems"]}
    expected_tids = ("T1A", "T1B", "T2", "T3A", "T3B", "T3C-1", "T3C-2")
    data_lines = _extract_readme_main_table_rows(visible_txt)
    require(len(data_lines) == 7, f"README main table expected exactly 7 data rows, got {len(data_lines)}")
    seen_tids = set()
    for ln in data_lines:
        require(ln.startswith("|") and ln.endswith("|"), f"README table line missing leading/trailing pipe: {ln!r}")
        parts = [col.strip() for col in ln.split("|")]
        require(len(parts) == 8 and parts[0] == "" and parts[7] == "",
                f"README row malformed pipe structure (expected 6 cells): {ln!r}")
        c0, c1, c2, c3, c4_cell, c5 = parts[1:7]
        m_tid = re.match(r"^(?:\*\*)?(T[0-9A-Za-z-]+)(?:\*\*)?$", c0)
        require(m_tid is not None, f"README unrecognized theorem cell: {c0!r}")
        tid = m_tid.group(1)
        require(tid in th_map and tid not in seen_tids, f"README unexpected or duplicate theorem row: {tid!r}")
        seen_tids.add(tid)

        th = th_map[tid]
        lv = th["law"]
        p_lo_q = Fraction(lv["P_low"][0], lv["P_low"][1])
        p_mid_q = Fraction(lv["P_mid"][0], lv["P_mid"][1])
        p_hi_q = Fraction(lv["P_high"][0], lv["P_high"][1])

        if tid == "T2":
            mc = re.match(r"^3-level & 2-level `\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]`$", c1)
            require(mc is not None, f"README T2: malformed complete controller cell {c1!r}")
            require(Fraction(mc.group(1)) == p_lo_q and Fraction(mc.group(2)) == p_hi_q,
                    f"README T2: thresholds [{mc.group(1)}, {mc.group(2)}] != [{p_lo_q}, {p_hi_q}]")
        elif lv["type"] == "3lvl_mid":
            mc = re.match(r"^3-level midpoint-reset `\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]`$", c1)
            require(mc is not None, f"README {tid}: malformed complete 3-level controller cell {c1!r}")
            require(
                Fraction(mc.group(1)) == p_lo_q and Fraction(mc.group(2)) == p_mid_q and Fraction(mc.group(3)) == p_hi_q,
                f"README {tid}: 3-level thresholds mismatch in {c1!r}",
            )
        else:
            if tid in ("T3C-1", "T3C-2"):
                mc = re.match(r"^2-level deadband `DB=([0-9]+\.[0-9]+)` `\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]`$", c1)
                require(mc is not None, f"README {tid}: malformed complete 2-level DB controller cell {c1!r}")
                exp_db_q = (p_hi_q - p_lo_q) / 2
                require(Fraction(mc.group(1)) == exp_db_q, f"README {tid}: DB={mc.group(1)} != {exp_db_q}")
                require(Fraction(mc.group(2)) == p_lo_q and Fraction(mc.group(3)) == p_hi_q,
                        f"README {tid}: 2-level thresholds mismatch in {c1!r}")
            else:
                mc = re.match(r"^2-level deadband `\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]`$", c1)
                require(mc is not None, f"README {tid}: malformed complete 2-level controller cell {c1!r}")
                require(Fraction(mc.group(1)) == p_lo_q and Fraction(mc.group(2)) == p_hi_q,
                        f"README {tid}: 2-level thresholds mismatch in {c1!r}")

        mt = re.match(r"^`\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]`$", c2)
        require(mt is not None, f"README {tid}: malformed complete T* cell {c2!r}")
        c = cpp_sum[tid]
        _check_outward_iv_frac(mt.group(1), mt.group(2), c["T_lo"], c["T_hi"], f"README {tid} T*")

        if tid == "T1A":
            mp_m = re.match(r"^`\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]` \(`\{(\d+),(\d+),(\d+)\}%`\)$", c3)
            require(mp_m is not None, f"README T1A: malformed complete P(t) cell {c3!r}")
            exp_stages = sorted({int(round(100 * a["c"][0] / a["c"][1])) for a in th["arcs"]})
            disp_stages = [int(mp_m.group(3)), int(mp_m.group(4)), int(mp_m.group(5))]
            require(disp_stages == exp_stages, f"README T1A: stage set {disp_stages} != {exp_stages}")
        elif tid == "T2":
            mp_m = re.match(r"^`\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]` \$\\subset \(([0-9]+\.[0-9]+),([0-9]+\.[0-9]+)\)\$$", c3)
            require(mp_m is not None, f"README T2: malformed complete P(t) cell {c3!r}")
            disp_lo_q, disp_hi_q = Fraction(mp_m.group(1)), Fraction(mp_m.group(2))
            band_lo_q, band_hi_q = Fraction(mp_m.group(3)), Fraction(mp_m.group(4))
            require(band_lo_q == p_lo_q and band_hi_q == p_hi_q,
                    f"README T2: pressure containment band mismatch in {c3!r}")
            require(band_lo_q < disp_lo_q <= disp_hi_q < band_hi_q,
                    f"README T2: displayed interval [{disp_lo_q}, {disp_hi_q}] does not strictly lie inside ({band_lo_q}, {band_hi_q})")
            require(_frac_f(c["P_min"]) > p_lo_q and _frac_f(c["P_max"]) < p_hi_q, "README T2: P(t) not strictly interior")
        elif tid == "T3B":
            mp_m = re.match(r"^`\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]` \(\$>([0-9]+\.[0-9]+)\$\)$", c3)
            require(mp_m is not None, f"README T3B: malformed complete P(t) cell {c3!r}")
            disp_lo_q, disp_hi_q, thr_q = Fraction(mp_m.group(1)), Fraction(mp_m.group(2)), Fraction(mp_m.group(3))
            require(thr_q == p_lo_q and disp_lo_q > thr_q and disp_lo_q <= disp_hi_q and _frac_f(c["P_min"]) > p_lo_q,
                    f"README T3B: displayed P(t) [{disp_lo_q}, {disp_hi_q}] fails > {thr_q} chain")
        else:
            mp_m = re.match(r"^`\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]`$", c3)
            require(mp_m is not None, f"README {tid}: malformed complete P(t) cell {c3!r}")
        _check_outward_iv_frac(mp_m.group(1), mp_m.group(2), c["P_min"], c["P_max"], f"README {tid} P(t)")

        mw = re.match(r"^`\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]` \(`([0-9]+\.[0-9]+) sw/hr`\)$", c4_cell)
        require(mw is not None, f"README {tid}: malformed complete W_bar cell {c4_cell!r}")
        _check_outward_iv_frac(mw.group(1), mw.group(2), c["W_lo"], c["W_hi"], f"README {tid} W_bar")
        n_comp_sw = sum(1 for a in th["arcs"] if a["guard_idx"] == 0) * (2 if th.get("swap_at_end") else 1)
        t_mid_q = (_frac_f(c["T_lo"]) + _frac_f(c["T_hi"])) / 2
        exp_sw_q = Fraction(3600 * n_comp_sw) / t_mid_q
        _check_exact_half_ulp(mw.group(3), exp_sw_q, f"README {tid} sw/hr")

        check_spectrum_cell_outward(tid, c5, arb_sum, cpp_sum=cpp_sum, is_master_cell=False, th_cert=th)

    require(seen_tids == set(expected_tids), f"README missing theorem rows: {set(expected_tids) - seen_tids}")
    c4 = arb_sum["t3c2_all4_cones"]
    m_kd = _require_single_match(r"4D Krawczyk derivative contraction \(`<= ([0-9]+\.[0-9]+)`\)", visible_txt, "README.t3c2_deriv")
    m_ki = _require_single_match(r"full normalized 4D box inclusion \(`<= ([0-9]+\.[0-9]+) < 1`\)", visible_txt, "README.t3c2_incl")
    kd_ex = max(c4["krawczyk_norm_arb"], c4["krawczyk_norm_mp"])
    ki_ex = max(c4["krawczyk_inclusion_arb"], c4["krawczyk_inclusion_mp"])
    require(Fraction(m_kd.group(1)) >= _frac_f(kd_ex) and Fraction(m_kd.group(1)) < 1,
            f"README T3C-2 deriv ceiling {m_kd.group(1)} inward or >= 1 vs {kd_ex}")
    require(Fraction(m_ki.group(1)) >= _frac_f(ki_ex) and Fraction(m_ki.group(1)) < 1,
            f"README T3C-2 incl ceiling {m_ki.group(1)} inward or >= 1 vs {ki_ex}")

    # Bind direct four-arc T2 full-period enclosure in README.md prose
    m_t2_dir = _require_single_match(
        r"direct four-arc full-period enclosure \$\[([0-9]+\.[0-9]+), ([0-9]+\.[0-9]+)\]\\,\\mathrm\{s\}\$",
        visible_txt, "README.t2_direct_4arc",
    )
    t2_dir_lo_q, t2_dir_hi_q = Fraction(m_t2_dir.group(1)), Fraction(m_t2_dir.group(2))
    require(t2_dir_lo_q <= t2_dir_hi_q, f"README direct 4-arc T2 interval reversed: {m_t2_dir.group(0)}")
    if t2_direct_4arc is not None:
        _check_outward_iv_frac(m_t2_dir.group(1), m_t2_dir.group(2), t2_direct_4arc["T_lo"], t2_direct_4arc["T_hi"], "README direct 4-arc T2 period")
        require(
            _frac_f(cpp_sum["T2"]["T_lo"]) <= _frac_f(t2_direct_4arc["T_lo"]) <= _frac_f(t2_direct_4arc["T_hi"]) <= _frac_f(cpp_sum["T2"]["T_hi"]),
            "Direct 4-arc T2 period not contained inside doubled half-return T2 period",
        )

    # Bind PI+deadband excursion summary ranges in README.md prose
    if pi_sum is not None:
        m_pi_cont = _require_single_match(
            r"diverges into large asymmetric excursions \(\$([0-9]+\.[0-9]+)\$--\$([0-9]+\.[0-9]+)\\,\^\\circ\\mathrm\{C\}\$\)",
            visible_txt, "README.pi_cont_60s_excursion",
        )
        cont60_vals = [r["max_dTa"] for r in pi_sum["pi_continuous_valve"] if int(round(r["Ts"])) == 60]
        require(len(cont60_vals) == 4, f"Expected 4 continuous-valve Ts=60s PI rows, got {len(cont60_vals)}")
        _check_exact_half_ulp(m_pi_cont.group(1), _frac_f(min(cont60_vals)), "README PI cont 60s min excursion")
        _check_exact_half_ulp(m_pi_cont.group(2), _frac_f(max(cont60_vals)), "README PI cont 60s max excursion")

        m_pi_2c_sync = _require_single_match(
            r"back to synchronization \(\$\\max\|T_\{a,1\}-T_\{a,2\}\| \\approx ([0-9]+(?:\.[0-9]+)?\\times 10\^\{[+-]?\d+\})\\,\^\\circ\\mathrm\{C\}\$\)",
            visible_txt, "README.pi_2clk_sync",
        )
        sync2c_vals = [r["max_dTa"] for r in pi_sum["pi_two_clock_ecc2007"] if r["sh"] < 0.01]
        require(len(sync2c_vals) == 2, f"Expected 2 small-offset two-clock PI rows, got {len(sync2c_vals)}")
        for sv in sync2c_vals:
            _check_exact_half_ulp(m_pi_2c_sync.group(1), _frac_f(sv), "README PI two-clock small-offset sync")

        m_pi_2c_div = _require_single_match(
            r"still diverge \(\$\\approx ([0-9]+\.[0-9]+)\$--\$([0-9]+\.[0-9]+)\\,\^\\circ\\mathrm\{C\}\$\)",
            visible_txt, "README.pi_2clk_div",
        )
        div2c_vals = [r["max_dTa"] for r in pi_sum["pi_two_clock_ecc2007"] if r["sh"] >= 0.1]
        require(len(div2c_vals) == 2, f"Expected 2 large-offset two-clock PI rows, got {len(div2c_vals)}")
        _check_exact_half_ulp(m_pi_2c_div.group(1), _frac_f(min(div2c_vals)), "README PI two-clock large-offset min")
        _check_exact_half_ulp(m_pi_2c_div.group(2), _frac_f(max(div2c_vals)), "README PI two-clock large-offset max")

    # Reject raw HTML block/table tags in visible README and any HTML comments anywhere in README.md
    require(
        re.search(r"<\s*(?:table|tbody|thead|tr|td|th|div|details|style|script)\b", visible_txt, re.IGNORECASE) is None,
        "Unexpected raw HTML block/table tag in README.md",
    )
    require(
        "<!--" not in readme_txt and "-->" not in readme_txt,
        "Unexpected HTML comment in README.md",
    )


_FORBIDDEN_TEX_MACRO_PAT = re.compile(
    r"\\(?:let|def|gdef|edef|xdef|futurelet|renewcommand|DeclareRobustCommand|"
    r"RenewDocumentCommand|ProvideDocumentCommand|NewDocumentCommand|NewCommandCopy|"
    r"DeclareMathOperator|DeclareMathSymbol|catcode|mathcode|chardef|mathchardef|"
    r"csname|endcsname|scantokens|input|include|AtBeginDocument|AddToHook|ExplSyntaxOn|"
    r"iffalse|iftrue|ifnum|ifdim|ifx|directlua|phantom|hphantom|vphantom|rlap|llap)\b\*?"
)
_APPROVED_TEX_NEWCOMMANDS = frozenset({
    r"\newcommand{\R}{\mathbb{R}}",
    r"\newcommand{\C}{\mathbb{C}}",
    r"\newcommand{\Ztwo}{\mathbb{Z}_2}",
    r"\newcommand{\Wbar}{\bar{W}}",
    r"\newcommand{\code}[1]{{\small\nolinkurl{#1}}}",
})
_APPROVED_TEX_URL_BREAK_LINE = r"\makeatletter\g@addto@macro\UrlBreaks{\do\_\do\-\do\=\do\,}\makeatother"
_PREAMBLE_ONLY_TEX_COMMANDS = frozenset({
    r"\documentclass", r"\usepackage", r"\hypersetup", r"\newtheorem",
    r"\newcommand", r"\urlstyle", r"\makeatletter", r"\makeatother",
    r"\g@addto@macro", r"\UrlBreaks", r"\do",
})
_APPROVED_TEX_COMMANDS = frozenset({
    r"\Bigl", r"\Bigr", r"\C", r"\Delta", r"\Gamma", r"\Longrightarrow", r"\Phi", r"\Pi",
    r"\R", r"\S", r"\Sigma", r"\UrlBreaks", r"\Wbar", r"\Ztwo", r"\allowbreak", r"\alpha",
    r"\approx", r"\author", r"\bar", r"\begin", r"\beta", r"\bibitem", r"\bigl", r"\bigr",
    r"\bottomrule", r"\bullet", r"\cap", r"\caption", r"\cdot", r"\centering", r"\circ",
    r"\cite", r"\code", r"\cup", r"\date", r"\delta", r"\do", r"\documentclass", r"\dot",
    r"\dots", r"\downarrow", r"\ell", r"\emph", r"\end", r"\eqref", r"\eta", r"\footnotesize",
    r"\forall", r"\frac", r"\g@addto@macro", r"\gamma", r"\ge", r"\href", r"\hypersetup",
    r"\in", r"\infty", r"\int", r"\iota", r"\item", r"\itemsep", r"\label", r"\lambda",
    r"\le", r"\leftrightarrow", r"\ln", r"\makeatletter", r"\makeatother", r"\maketitle",
    r"\mathbb", r"\mathbf", r"\mathcal", r"\mathrm", r"\max", r"\midrule", r"\min", r"\mu",
    r"\multicolumn", r"\ne", r"\newcommand", r"\newtheorem", r"\nolinkurl", r"\operatorname",
    r"\oplus", r"\paragraph", r"\perp", r"\phi", r"\pi", r"\prec", r"\prod", r"\psi",
    r"\qquad", r"\quad", r"\ref", r"\rho", r"\scriptsize", r"\section", r"\setlength",
    r"\sigma", r"\small", r"\subsection", r"\subset", r"\succ", r"\tabcolsep", r"\tau",
    r"\texorpdfstring", r"\text", r"\textbf", r"\texttt", r"\theta", r"\tilde", r"\times",
    r"\title", r"\to", r"\top", r"\toprule", r"\uparrow", r"\url", r"\urlstyle",
    r"\usepackage", r"\varepsilon",
})
_APPROVED_TEX_NONLETTER_ESCAPES = frozenset({
    "\\ ", '\\"', "\\%", "\\'", "\\,", "\\-", "\\;", "\\=",
    "\\[", "\\\\", "\\]", "\\_", "\\{", "\\|", "\\}",
})


def strip_latex_comments(tex_txt):
    r"""Strip unescaped LaTeX % comments using TeX line-ending (CR/LF/CRLF) and % line-joining semantics."""
    # TeX normalizes CRLF and bare CR to end-of-line before comment scanning; bare CR terminates a % comment!
    norm = tex_txt.replace("\r\n", "\n").replace("\r", "\n")
    raw_lines = norm.split("\n")
    out_chunks = []
    eat_leading_ws = False
    n_lines = len(raw_lines)
    for idx, ln in enumerate(raw_lines):
        if eat_leading_ws:
            ln = ln.lstrip(" \t")
            eat_leading_ws = False
        cut = None
        i = 0
        while i < len(ln):
            if ln[i] == "%":
                bs = 0
                j = i - 1
                while j >= 0 and ln[j] == "\\":
                    bs += 1
                    j -= 1
                if bs % 2 == 0:
                    cut = i
                    break
            i += 1
        if cut is not None:
            # Unescaped % eats the comment, the newline, and leading spaces/tabs on the next line.
            out_chunks.append(ln[:cut])
            eat_leading_ws = True
        else:
            out_chunks.append(ln)
            if idx + 1 < n_lines:
                out_chunks.append("\n")
    return "".join(out_chunks)


def _audit_latex_no_macro_redefinitions(active_tex, ctx="tex"):
    r"""Enforce strict LaTeX command/escape allowlist, preamble-only macro rules, and reject caret escapes & control chars."""
    m_forb = _FORBIDDEN_TEX_MACRO_PAT.search(active_tex)
    if m_forb is not None:
        raise AuditFailure(f"{ctx}: forbidden LaTeX macro/redefinition directive {m_forb.group(0)!r}")
    require("^^" not in active_tex, f"{ctx}: forbidden TeX caret-escape sequence '^^'")
    for ch in active_tex:
        oc = ord(ch)
        require((oc >= 32 and oc != 127) or ch in ("\n", "\r", "\t"), f"{ctx}: forbidden raw control byte 0x{oc:02x} in TeX source")
    doc_idx = active_tex.find(r"\begin{document}")
    require(doc_idx != -1, f"{ctx}: missing \begin{{document}}")
    for m_cmd in re.finditer(r"\\[A-Za-z@]+", active_tex):
        cmd = m_cmd.group(0)
        require(cmd in _APPROVED_TEX_COMMANDS, f"{ctx}: unauthorized LaTeX command {cmd!r}")
        if cmd in _PREAMBLE_ONLY_TEX_COMMANDS:
            require(m_cmd.start() < doc_idx, f"{ctx}: preamble-only LaTeX command {cmd!r} found inside document body")
    # Walk backslashes to verify every non-letter escape (e.g. rejects \! negative thin space hiding tricks)
    i = 0
    n_tex = len(active_tex)
    while i < n_tex:
        if active_tex[i] == "\\":
            require(i + 1 < n_tex, f"{ctx}: dangling trailing backslash")
            nxt = active_tex[i + 1]
            if nxt.isalpha() or nxt == "@":
                i += 2
                while i < n_tex and (active_tex[i].isalpha() or active_tex[i] == "@"):
                    i += 1
                continue
            esc = active_tex[i : i + 2]
            require(esc in _APPROVED_TEX_NONLETTER_ESCAPES, f"{ctx}: unauthorized non-letter TeX escape {esc!r}")
            i += 2
        else:
            i += 1
    for m_nc in re.finditer(r"\\(?:newcommand|providecommand)\b", active_tex):
        require(m_nc.start() < doc_idx, rf"{ctx}: unauthorized \newcommand/\providecommand inside document body")
        ln_start = active_tex.rfind("\n", 0, m_nc.start()) + 1
        ln_end = active_tex.find("\n", m_nc.start())
        ln = active_tex[ln_start : (len(active_tex) if ln_end == -1 else ln_end)].strip()
        require(ln in _APPROVED_TEX_NEWCOMMANDS, f"{ctx}: unauthorized macro definition {ln!r}")
    url_brk_lines = []
    for m_mk in re.finditer(r"\\(?:makeatletter|makeatother|g@addto@macro)\b", active_tex):
        ln_start = active_tex.rfind("\n", 0, m_mk.start()) + 1
        ln_end = active_tex.find("\n", m_mk.start())
        ln = active_tex[ln_start : (len(active_tex) if ln_end == -1 else ln_end)].strip()
        require(ln == _APPROVED_TEX_URL_BREAK_LINE, f"{ctx}: unauthorized preamble hook line {ln!r}")
        if ln_start not in url_brk_lines:
            url_brk_lines.append(ln_start)
    require(len(url_brk_lines) <= 1, f"{ctx}: duplicate URL-break preamble hook lines")


def _extract_unique_latex_tabular_lines(tex_txt, label, expected_header, expected_colspec):
    r"""Extract COMPLETE unique LaTeX tabular content from comment-stripped TeX, checking exact colspec & header."""
    active_tex = strip_latex_comments(tex_txt)
    lbl_matches = list(re.finditer(r"\\label\{" + re.escape(label) + r"\}", active_tex))
    require(len(lbl_matches) == 1, f"Expected exactly 1 \\label{{{label}}}, found {len(lbl_matches)}")
    env_matches = [
        m for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", active_tex, re.DOTALL)
        if f"\\label{{{label}}}" in m.group(0)
    ]
    require(len(env_matches) == 1, f"Expected exactly 1 table environment for {label}, found {len(env_matches)}")
    tbl_env = env_matches[0].group(0)
    n_beg = len(re.findall(r"\\begin\{tabular\}", tbl_env))
    n_end = len(re.findall(r"\\end\{tabular\}", tbl_env))
    require(n_beg == 1 and n_end == 1, f"Expected exactly 1 \\begin{{tabular}}/\\end{{tabular}} pair inside {label}, got {n_beg}/{n_end}")
    m_beg = re.search(r"\\begin\{tabular\}\s*\{", tbl_env)
    m_end = re.search(r"\\end\{tabular\}", tbl_env)
    require(m_beg is not None and m_end is not None and m_beg.end() <= m_end.start(),
            f"Could not locate matched tabular span inside {label}")
    # Parse balanced column-specifier braces after \begin{tabular}{ and enforce exact approved colspec!
    c_depth, c_pos = 1, m_beg.end()
    while c_pos < m_end.start() and c_depth > 0:
        if tbl_env[c_pos] == "{" and (c_pos == 0 or tbl_env[c_pos - 1] != "\\"):
            c_depth += 1
        elif tbl_env[c_pos] == "}" and (c_pos == 0 or tbl_env[c_pos - 1] != "\\"):
            c_depth -= 1
        c_pos += 1
    require(c_depth == 0, f"Unbalanced column-specifier braces in {label}")
    colspec = tbl_env[m_beg.end() : c_pos - 1]
    require(colspec == expected_colspec, f"{label}: unauthorized tabular column spec {colspec!r} != {expected_colspec!r}")
    _audit_latex_no_macro_redefinitions(active_tex, f"tex.{label}")
    tab_inner = tbl_env[c_pos : m_end.start()]
    # Validate that NO unexpected rendered content exists outside \begin{tabular}...\end{tabular} inside \begin{table}...\end{table}
    outside = tbl_env[: m_beg.start()] + "\n" + tbl_env[m_end.end() :]
    cap_m = re.search(r"\\caption\{", outside)
    require(cap_m is not None, f"Missing \\caption in {label}")
    depth, idx_c = 1, cap_m.end()
    while idx_c < len(outside) and depth > 0:
        if outside[idx_c] == "{" and (idx_c == 0 or outside[idx_c - 1] != "\\"):
            depth += 1
        elif outside[idx_c] == "}" and (idx_c == 0 or outside[idx_c - 1] != "\\"):
            depth -= 1
        idx_c += 1
    require(depth == 0, f"Unbalanced \\caption braces in {label}")
    outside = outside[: cap_m.start()] + outside[idx_c:]
    for permitted_pat in (
        r"\\begin\{table\}(?:\[[htbpH!]+\])?",
        r"\\end\{table\}",
        r"\\centering\b",
        r"\\label\{" + re.escape(label) + r"\}",
        r"\\(?:scriptsize|footnotesize|small|normalsize)\b",
        r"\\setlength\{\\tabcolsep\}\{[0-9]+(?:\.[0-9]+)?(?:pt|em|ex|mm|cm)\}",
    ):
        outside = re.sub(permitted_pat, "", outside)
    require(outside.strip() == "", f"Unexpected content outside tabular in {label}: {outside.strip()!r}")
    raw_lines = [ln.strip() for ln in tab_inner.split("\n") if ln.strip()]
    exp_hdrs = (expected_header,) if isinstance(expected_header, str) else tuple(expected_header)
    n_hdr = len(exp_hdrs)
    require(len(raw_lines) >= n_hdr + 3, f"{label} tabular unexpectedly short")
    require(raw_lines[0] == r"\toprule", f"{label}: expected \\toprule first, got {raw_lines[0]!r}")
    for h_i, exp_h in enumerate(exp_hdrs):
        require(raw_lines[1 + h_i] == exp_h, f"{label}: header/units mismatch at line {h_i}:\n  got: {raw_lines[1 + h_i]!r}\n  exp: {exp_h!r}")
    require(raw_lines[1 + n_hdr] == r"\midrule", f"{label}: expected \\midrule immediately after header, got {raw_lines[1 + n_hdr]!r}")
    require(raw_lines[-1] == r"\bottomrule", f"{label}: expected \\bottomrule last, got {raw_lines[-1]!r}")
    return raw_lines[2 + n_hdr : -1]


def check_table_fidelity_tab_master(tex_txt, cpp_sum, arb_sum):
    exp_hdr = r"Thm & Whole-Box $T^*$ [s] & Global $P(t)$ [bar] & Min Guard & $\Wbar$ [W] & Krawczyk & Certified Spectrum \\"
    raw_lines = _extract_unique_latex_tabular_lines(tex_txt, "tab:master", exp_hdr, r"@{}lllllll@{}")
    expected_tids = ("T1A", "T1B", "T2", "T3A", "T3B", "T3C-1", "T3C-2")
    require(len(raw_lines) == 7, f"tab:master expected exactly 7 body lines, got {len(raw_lines)}")
    iv_full = re.compile(r"^\$\[([0-9]+\.[0-9]+),\s*([0-9]+\.[0-9]+)\]\$$")
    seen_tids = set()
    for ln in raw_lines:
        require(ln.endswith(r"\\"), f"tab:master line missing row terminator: {ln!r}")
        cells = [cell.strip() for cell in ln[:-2].split("&")]
        require(len(cells) == 7, f"tab:master expected 7 columns, got {len(cells)} in {ln!r}")
        m_tid = re.match(r"^(?:\\textbf\{)?(T[0-9A-Za-z-]+)(?:\})?$", cells[0])
        require(m_tid is not None, f"tab:master unrecognized theorem cell: {cells[0]!r}")
        tid = m_tid.group(1)
        require(tid in expected_tids and tid not in seen_tids, f"tab:master unexpected or duplicate theorem row: {tid!r}")
        seen_tids.add(tid)
        t_iv = iv_full.match(cells[1])
        p_iv = iv_full.match(cells[2])
        w_iv = iv_full.match(cells[4])
        require(t_iv and p_iv and w_iv, f"Could not parse complete T/P/W cells in tab:master row {tid}")
        mg_val = parse_sci_frac(cells[3].strip("$ "))
        kr_val = parse_sci_frac(cells[5].strip("$ "))
        c = cpp_sum[tid]
        _check_outward_iv_frac(t_iv.group(1), t_iv.group(2), c["T_lo"], c["T_hi"], f"tab:master {tid} T*")
        _check_outward_iv_frac(p_iv.group(1), p_iv.group(2), c["P_min"], c["P_max"], f"tab:master {tid} P(t)")
        require(mg_val <= _frac_f(c["min_other_margin"]), f"tab:master {tid} Min Guard overstated: {mg_val} > {c['min_other_margin']}")
        _check_outward_iv_frac(w_iv.group(1), w_iv.group(2), c["W_lo"], c["W_hi"], f"tab:master {tid} W_bar")
        require(kr_val >= _frac_f(c["krawczyk_norm"]) and kr_val < 1, f"tab:master {tid} Krawczyk norm invalid: {kr_val} vs {c['krawczyk_norm']}")
        check_spectrum_cell_outward(tid, cells[6], arb_sum, cpp_sum=cpp_sum, is_master_cell=True)
    require(seen_tids == set(expected_tids), f"tab:master missing rows: {set(expected_tids) - seen_tids}")
    # Strip LaTeX comments and scope T3C-2 derivative/inclusion/4-cone displays strictly to the unique T3C-2 theorem environment!
    active_tex = strip_latex_comments(tex_txt)
    _audit_latex_no_macro_redefinitions(active_tex, "tex.t3c2_theorem")
    t3c2_envs = list(re.finditer(r"\\begin\{theorem\}\[T3C-2:[^\]]*\].*?\\end\{theorem\}", active_tex, re.DOTALL))
    require(len(t3c2_envs) == 1, f"Expected exactly 1 active T3C-2 theorem environment, found {len(t3c2_envs)}")
    t3c2_thm = t3c2_envs[0].group(0)
    c4 = arb_sum["t3c2_all4_cones"]
    m_kd_tex = _require_single_match(
        r"4D Krawczyk derivative contraction \(\$\\\|I - A\(I-J_4\)\\\|_w\s*\\le\s*([0-9]+\.[0-9]+\\times\s*10\^\{[+-]?\d+\})\$\)",
        t3c2_thm, "tex.t3c2_deriv",
    )
    m_ki_tex = _require_single_match(
        r"including the residual \(\$\\le\s*([0-9]+\.[0-9]+\\times\s*10\^\{[+-]?\d+\})\s*<\s*1\$\)",
        t3c2_thm, "tex.t3c2_incl",
    )
    kd_disp = parse_sci_frac(m_kd_tex.group(1))
    ki_disp = parse_sci_frac(m_ki_tex.group(1))
    require(kd_disp >= _frac_f(max(c4["krawczyk_norm_arb"], c4["krawczyk_norm_mp"])) and kd_disp < 1,
            f"tex T3C-2 deriv ceiling {kd_disp} inward or >= 1")
    require(ki_disp >= _frac_f(max(c4["krawczyk_inclusion_arb"], c4["krawczyk_inclusion_mp"])) and ki_disp < 1,
            f"tex T3C-2 incl ceiling {ki_disp} inward or >= 1")
    m_4c = _require_single_match(
        r"\\\[\s*"
        r"\\\|J_\{\\mathrm\{same,stay\}\}\\\|_P\s*\\le\s*([0-9]+\.[0-9]+),\s*\\quad\s*"
        r"\\\|J_\{\\mathrm\{same,flip\}\}\\\|_P\s*\\le\s*([0-9]+\.[0-9]+),\s*\\quad\s*"
        r"\\\|J_\{\\mathrm\{swap,stay\}\}\\\|_P\s*\\le\s*([0-9]+\.[0-9]+),\s*\\quad\s*"
        r"\\\|J_\{\\mathrm\{swap,flip\}\}\\\|_P\s*\\le\s*([0-9]+\.[0-9]+)\s*<\s*1\.\s*"
        r"\\\]",
        t3c2_thm, "tex.t3c2_4cone_display",
    )
    for g_idx, cone_key in enumerate(("J_same_stay", "J_same_flip", "J_swap_stay", "J_swap_flip"), start=1):
        ex_c = max(c4["norms_arb"][cone_key], c4["norms_mp"][cone_key])
        disp_c = Fraction(m_4c.group(g_idx))
        require(disp_c >= _frac_f(ex_c) and disp_c < 1, f"tex T3C-2 {cone_key} norm {disp_c} inward or >= 1 vs {ex_c}")


def _format_expected_guard_latex(arc_cert):
    gidx = arc_cert["guard_idx"]
    gdir = arc_cert["guard_dir"]
    gval = arc_cert["guard_val"][0] / arc_cert["guard_val"][1]
    arrow = r"\uparrow" if gdir > 0 else r"\downarrow"
    if gidx == 3:
        return f"$T_{{a,1}}={gval:.1f}{arrow}$"
    if gidx == 7:
        return f"$T_{{a,2}}={gval:.1f}{arrow}$"
    return f"$P={gval:.2f}{arrow}$"


def check_table_fidelity_tab_itinerary(tex_txt, cpp_sum, base_cert):
    exp_hdr = r"Arc & Mode $(u_1,u_2,c)$ & Target Guard & Whole-Box $\tau$ [s] & Approx.\ Slope & Min Other Guard \\"
    body_lines = _extract_unique_latex_tabular_lines(tex_txt, "tab:itinerary", exp_hdr, r"@{}llllll@{}")
    th_map = {th["id"]: th for th in base_cert["theorems"]}
    n_t1a_sw = len(th_map["T1A"]["arcs"])
    n_t2_sw = len(th_map["T2"]["arcs"])
    n_t2_comp = sum(1 for a in th_map["T2"]["arcs"] if a["guard_idx"] == 0)
    exp_sub_t1a = rf"\multicolumn{{6}}{{@{{}}l}}{{\emph{{Theorem T1A (3-Level Midpoint-Reset Asymmetric Attractor, {n_t1a_sw} switches/cycle)}}}} \\"
    require(n_t2_comp == 0, f"Expected 0 compressor switches on T2, got {n_t2_comp}")
    exp_sub_t2 = r"\multicolumn{6}{@{}l}{\emph{Theorem T2 (Anti-Phase Half-Period Map $H$, zero compressor switches)}} \\"

    iv_full = re.compile(r"^\$\[([0-9]+\.[0-9]+),\s*(?:\\,)?([0-9]+\.[0-9]+)\]\$$")
    mode_pat = re.compile(r"^\$\(\s*([01])\s*,\s*([01])\s*,\s*([0-9]+\.[0-9]+)\s*\)\$$")
    require(len(body_lines) == 1 + n_t1a_sw + 1 + 1 + n_t2_sw,
            f"tab:itinerary unexpected body line count: {len(body_lines)}")
    require(body_lines[0] == exp_sub_t1a, f"tab:itinerary T1A subheader mismatch:\n  got: {body_lines[0]!r}\n  exp: {exp_sub_t1a!r}")
    t1a_rows = body_lines[1 : 1 + n_t1a_sw]
    require(body_lines[1 + n_t1a_sw] == r"\midrule", f"tab:itinerary expected \\midrule before T2, got {body_lines[1 + n_t1a_sw]!r}")
    require(body_lines[2 + n_t1a_sw] == exp_sub_t2, f"tab:itinerary T2 subheader mismatch:\n  got: {body_lines[2 + n_t1a_sw]!r}\n  exp: {exp_sub_t2!r}")
    t2_rows = body_lines[3 + n_t1a_sw :]

    for tid, rows in (("T1A", t1a_rows), ("T2", t2_rows)):
        arcs_cpp = cpp_sum[tid]["arcs"]
        arcs_cert = th_map[tid]["arcs"]
        require(len(rows) == len(arcs_cpp) == len(arcs_cert),
                f"tab:itinerary {tid}: row count mismatch ({len(rows)} vs {len(arcs_cpp)} vs {len(arcs_cert)})")
        for k, (ln, arc_c, arc_j) in enumerate(zip(rows, arcs_cpp, arcs_cert), start=1):
            require(ln.endswith(r"\\"), f"tab:itinerary {tid} arc {k}: missing row terminator {ln!r}")
            cells = [cell.strip() for cell in ln[:-2].split("&")]
            require(len(cells) == 6, f"tab:itinerary {tid} arc {k}: expected 6 columns, got {len(cells)} in {ln!r}")
            require(cells[0] == str(k), f"tab:itinerary {tid}: expected arc index {k}, got {cells[0]!r}")
            mm = mode_pat.match(cells[1])
            require(mm is not None, f"tab:itinerary {tid} arc {k}: bad mode cell {cells[1]!r}")
            exp_c_q = Fraction(arc_j["c"][0], arc_j["c"][1])
            require(
                int(mm.group(1)) == arc_j["u0"] and int(mm.group(2)) == arc_j["u1"] and Fraction(mm.group(3)) == exp_c_q,
                f"tab:itinerary {tid} arc {k}: mode mismatch {cells[1]} vs ({arc_j['u0']},{arc_j['u1']},{exp_c_q})",
            )
            exp_guard = _format_expected_guard_latex(arc_j)
            require(cells[2] == exp_guard, f"tab:itinerary {tid} arc {k}: guard mismatch {cells[2]!r} != {exp_guard!r}")
            tm = iv_full.match(cells[3])
            require(tm is not None, f"Malformed complete tau cell for {tid} arc {k}: {cells[3]!r}")
            _check_outward_iv_frac(tm.group(1), tm.group(2), arc_c["tau_lo"], arc_c["tau_hi"], f"tab:itinerary {tid} arc {k} tau")
            sm = re.match(r"^\$([+-][0-9]+\.([0-9]+))\\times\s*10\^\{([+-]?\d+)\}\$$", cells[4])
            require(sm is not None, f"tab:itinerary {tid} arc {k}: bad slope format {cells[4]!r}")
            e10 = int(sm.group(3))
            frac_d = len(sm.group(2))
            slope_disp_q = Fraction(sm.group(1)) * _pow10_frac(e10)
            slope_mid_q = (_frac_f(arc_c["slope_lo"]) + _frac_f(arc_c["slope_hi"])) / 2
            half_ulp_q = Fraction(1, 2) * _pow10_frac(e10 - frac_d)
            require(
                slope_disp_q * slope_mid_q > 0 and abs(slope_disp_q - slope_mid_q) <= half_ulp_q,
                f"tab:itinerary {tid} arc {k}: slope {float(slope_disp_q):.6e} exceeds exact half-ULP ({float(half_ulp_q):.3e}) vs midpoint {float(slope_mid_q):.6e}",
            )
            mg_val = parse_sci_frac(cells[5].strip("$ "))
            require(
                mg_val <= _frac_f(arc_c["min_other_margin"]),
                f"tab:itinerary {tid} arc {k} min_other overstated: {mg_val} > {arc_c['min_other_margin']}",
            )


def check_table_fidelity_tab_pi(tex_txt, pi_sum):
    exp_hdr = r"DB & Clock & $\Delta T_a(0)$ & $\max|\Delta T_a|$ & $\mathrm{mean}|\Delta T_a|$ & $P(t)$ [bar] & Rack/h & Comp/h & Avg.\ $W$ [W] & 10h Regime \\"
    body_lines = _extract_unique_latex_tabular_lines(tex_txt, "tab:pi", exp_hdr, r"@{}llllllllll@{}")
    exp_sub_cont = r"\multicolumn{10}{@{}l}{\emph{Modified Continuous-Valve, Sampled-Rack Timing}} \\"
    exp_sub_2clk = r"\multicolumn{10}{@{}l}{\emph{Two-Clock ECC~2007 Benchmark Timing ($1\,\mathrm{s}$ Valve Clock + $60\,\mathrm{s}$ Rack Clock)}} \\"
    # Exact ordered section layout: sub_cont, 6 small-offset rows, \midrule, 4 large-offset rows, \midrule, sub_2clk, 4 two-clock rows
    require(len(body_lines) == 18, f"tab:pi unexpected total body line count: {len(body_lines)} (expected 18)")
    require(body_lines[0] == exp_sub_cont, f"tab:pi continuous subheader mismatch: {body_lines[0]!r}")
    require(body_lines[7] == r"\midrule", f"tab:pi expected \\midrule at line 7, got {body_lines[7]!r}")
    require(body_lines[12] == r"\midrule", f"tab:pi expected \\midrule at line 12, got {body_lines[12]!r}")
    require(body_lines[13] == exp_sub_2clk, f"tab:pi two-clock subheader mismatch: {body_lines[13]!r}")
    data_lines = body_lines[1:7] + body_lines[8:12] + body_lines[14:18]

    iv_full = re.compile(r"^\$\[([0-9]+\.[0-9]+),\s*(?:\\,)?([0-9]+\.[0-9]+)\]\$$")
    all_rows = [(False, r) for r in pi_sum["pi_continuous_valve"]] + [(True, r) for r in pi_sum["pi_two_clock_ecc2007"]]
    require(len(data_lines) == len(all_rows) == 14, f"tab:pi row count mismatch: {len(data_lines)} vs {len(all_rows)}")
    for ln, (is_two_clock, r) in zip(data_lines, all_rows):
        require(ln.endswith(r"\\"), f"tab:pi line missing row terminator: {ln!r}")
        cells = [c.strip() for c in ln[:-2].split("&")]
        require(len(cells) == 10, f"tab:pi expected 10 columns, got {len(cells)} in {ln!r}")
        exp_db = r["db_mode"]
        require(cells[0] == exp_db, f"tab:pi DB mismatch: {cells[0]!r} != {exp_db!r}")
        exp_clk = "1s/60s" if is_two_clock else f"{int(round(r['Ts']))}s"
        require(cells[1] == exp_clk, f"tab:pi clock mismatch: {cells[1]!r} != {exp_clk!r}")
        # Exact rational comparison for prescribed initial offset (zero 1e-12 binary64 slack!)
        sh_q, _ = _parse_displayed_exact_frac_and_half_ulp(cells[2])
        exp_sh_q = Fraction(str(r["sh"]))
        require(sh_q == exp_sh_q, f"tab:pi prescribed offset mismatch: {cells[2]!r} ({sh_q}) != {exp_sh_q}")
        _check_exact_half_ulp(cells[3], _frac_f(r["max_dTa"]), "tab:pi max_dTa")
        _check_exact_half_ulp(cells[4], _frac_f(r["mean_dTa"]), "tab:pi mean_dTa")
        pm = iv_full.match(cells[5])
        require(pm is not None, f"tab:pi malformed complete P(t) cell: {cells[5]!r}")
        _check_outward_iv_frac(pm.group(1), pm.group(2), r["P_min"], r["P_max"], "tab:pi P(t)")
        _check_exact_half_ulp(cells[6], _frac_f(r["rack_sw_hr"]), "tab:pi Rack/h")
        _check_exact_half_ulp(cells[7], _frac_f(r["comp_tr_hr"]), "tab:pi Comp/h")
        _check_exact_half_ulp(cells[8], _frac_f(r["avg_W"]), "tab:pi Avg W")
        exp_reg = "Sync" if r["max_dTa"] < 1e-3 else "Diverge"
        require(cells[9] == exp_reg, f"tab:pi Regime mismatch: {cells[9]!r} != {exp_reg!r}")


def parse_literal_centers_from_tex(tex_txt):
    part_a_banner = r"\multicolumn{5}{@{}l}{\emph{Part A: Pressure and Case~1 Coordinates (all 7 theorems; for T3A--T3C-2, Case~2 equals Case~1 with $T_{a,2}=5$)}} \\"
    part_a_hdr = r"Thm & $P_0$ [bar] & $T_{g,1,0}$ [$^\circ\mathrm{C}$] & $T_{w,1,0}$ [$^\circ\mathrm{C}$] & $m_{r,1,0}$ [kg] \\"
    part_b_banner = r"\multicolumn{5}{@{}l}{\emph{Part B: Case~2 Coordinates (asymmetric and anti-phase theorems T1A, T1B, T2)}} \\"
    part_b_hdr = r"Thm & $T_{g,2,0}$ [$^\circ\mathrm{C}$] & $T_{w,2,0}$ [$^\circ\mathrm{C}$] & $T_{a,2,0}$ [$^\circ\mathrm{C}$] & $m_{r,2,0}$ [kg] \\"
    body = _extract_unique_latex_tabular_lines(
        tex_txt, "tab:centers", (part_a_banner, part_a_hdr), r"@{}lllll@{}"
    )
    # Exact layout: 7 unique Part A rows, \midrule, Part B banner, Part B hdr, \midrule, 3 unique Part B rows => 14 lines total
    require(len(body) == 14, f"tab:centers expected exactly 14 body lines (7 Part A + 4 framing + 3 Part B), got {len(body)}")
    require(body[7] == r"\midrule", f"tab:centers expected \\midrule after Part A, got {body[7]!r}")
    require(body[8] == part_b_banner, f"tab:centers Part B banner mismatch: {body[8]!r}")
    require(body[9] == part_b_hdr, f"tab:centers Part B header mismatch: {body[9]!r}")
    require(body[10] == r"\midrule", f"tab:centers expected \\midrule after Part B header, got {body[10]!r}")

    def parse_unique_block(rows, expected_tids, block_name):
        parsed = {}
        for ln in rows:
            require(ln.endswith(r"\\"), f"tab:centers {block_name} row missing terminator: {ln!r}")
            cells = [c.strip() for c in ln[:-2].split("&")]
            require(len(cells) == 5, f"tab:centers {block_name} expected 5 columns, got {len(cells)} in {ln!r}")
            tid = cells[0]
            require(tid in expected_tids, f"tab:centers {block_name} unexpected theorem id {tid!r}")
            require(tid not in parsed, f"tab:centers {block_name} duplicate theorem row {tid!r}")
            parsed[tid] = [float(_parse_displayed_exact_frac_and_half_ulp(x)[0]) for x in cells[1:]]
        require(set(parsed.keys()) == set(expected_tids), f"tab:centers {block_name} missing rows: {set(expected_tids) - set(parsed.keys())}")
        return parsed

    part_a_map = parse_unique_block(body[0:7], ("T1A", "T1B", "T2", "T3A", "T3B", "T3C-1", "T3C-2"), "Part A")
    part_b_map = parse_unique_block(body[11:14], ("T1A", "T1B", "T2"), "Part B")
    centers = {}
    for tid in ("T1A", "T1B", "T2"):
        centers[tid] = part_a_map[tid] + part_b_map[tid]
        require(len(centers[tid]) == 8, f"Expected 8 coords for {tid}")
    for tid in ("T3A", "T3B", "T3C-1", "T3C-2"):
        centers[tid] = part_a_map[tid]
        require(len(centers[tid]) == 4, f"Expected 4 coords for {tid}")
    return centers


def parse_literal_centers_from_paper(root):
    tex = (root / "paper" / "supermarket_refrig_hybrid_cert.tex").read_text()
    return parse_literal_centers_from_tex(tex)

def main():
    ap = argparse.ArgumentParser(description="Immutable-binary adversarial tamper, table-fidelity & hygiene suite.")
    ap.add_argument("--bundle-root", required=True, help="Path to frozen release root")
    ap.add_argument("--cpp-bin", default=None, help="Optional precompiled unmodified C++17 binary")
    ap.add_argument("--cpp-dir", required=True, help="Directory with clean C++17 outputs and cpp_summary.json")
    ap.add_argument("--arb-json", required=True, help="Path to Arb verification summary JSON")
    ap.add_argument("--pi-json", required=True, help="Path to PI+deadband summary JSON")
    args = ap.parse_args()

    raw_bundle_root = pathlib.Path(args.bundle_root)
    verify_manifest_inventory(raw_bundle_root, verify_hashes=True)
    root = raw_bundle_root.resolve()
    cpp_dir = pathlib.Path(args.cpp_dir).resolve()
    cert_path = root / "receipts" / "certificates" / "krawczyk_certificates.json"
    base_cert = json.loads(cert_path.read_text())
    arb_sum = json.loads(pathlib.Path(args.arb_json).read_text())
    cpp_sum = json.loads((cpp_dir / "cpp_summary.json").read_text())
    pi_sum = json.loads(pathlib.Path(args.pi_json).read_text())

    verifiers_dir = root / "verifiers"
    sys.path.insert(0, str(verifiers_dir))
    import verify_pi_deadband as pi_mod
    import verify_refrig_arb as arb_mod

    passed = []

    def record(tid):
        require(tid in EXPECTED_TAMPERS, f"Unregistered tamper id: {tid}")
        require(tid not in passed, f"Duplicate tamper id executed: {tid}")
        passed.append(tid)
        print(f"  [{len(passed):03d}/{len(EXPECTED_TAMPERS):03d}] PASS  {tid}")

    allowed_domain_excs = (arb_mod.VerificationError, pi_mod.SimulationError, AuditFailure)

    def expect_fail(fn, tid, exc_types=(arb_mod.VerificationError,), expected_diag=None):
        require(
            len(exc_types) >= 1 and all(isinstance(et, type) and issubclass(et, allowed_domain_excs) for et in exc_types),
            f"expect_fail({tid}) must use only domain verification exceptions, got {exc_types!r}",
        )
        caught_msg = None
        try:
            fn()
        except exc_types as exc:
            caught_msg = str(exc).strip()
        require(caught_msg is not None and len(caught_msg) > 0, f"TAMPER CONTROL FAILED TO REJECT WITH DOMAIN DIAGNOSTIC: {tid}")
        if expected_diag is not None:
            needles = (expected_diag,) if isinstance(expected_diag, str) else tuple(expected_diag)
            require(
                any(nd in caught_msg for nd in needles),
                f"TAMPER CONTROL {tid} raised unexpected diagnostic {caught_msg!r} (expected one of {needles!r})",
            )
        record(tid)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path = pathlib.Path(tmpdir).resolve()
        if args.cpp_bin is not None:
            cpp_bin = pathlib.Path(args.cpp_bin).resolve()
        else:
            cpp_bin = tmp_path / "verify_refrig_bin"
            c_res = subprocess.run(
                [
                    "clang++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3", "-ffp-contract=off",
                    str(root / "verifiers" / "verify_refrig_interval.cpp"), "-o", str(cpp_bin),
                ],
                capture_output=True, text=True, check=False,
            )
            require(c_res.returncode == 0, f"Failed to compile unmodified C++17 binary: {c_res.stderr}")

        bin_sha_before = sha256_file(cpp_bin)
        print(f"Unmodified C++17 binary SHA-256 (PRE):  {bin_sha_before}")
        record("cpp_bin_sha256_recorded_before_tampers")

        def run_cert_expect_fail(tid_name, mut_cert, only_id, expected_diag=("ERROR:", "FAIL", "Krawczyk", "guard", "arc", "invalid", "mismatch")):
            cfile = tmp_path / f"cert_{tid_name}.json"
            odir = tmp_path / f"out_{tid_name}"
            odir.mkdir(parents=True, exist_ok=True)
            cfile.write_text(json.dumps(mut_cert))
            res = subprocess.run(
                [str(cpp_bin), "--cert", str(cfile), "--out-dir", str(odir), "--only", only_id],
                capture_output=True, text=True, check=False,
            )
            combined = (res.stdout + "\n" + res.stderr).strip()
            require(
                res.returncode in (1, 2),
                f"Unmodified binary exited with undocumented status {res.returncode} on {tid_name} (expected 1 or 2; output={combined!r})",
            )
            needles = (expected_diag,) if isinstance(expected_diag, str) else tuple(expected_diag)
            require(
                any(nd in combined for nd in needles),
                f"Unmodified binary missing expected diagnostic {needles!r} on {tid_name}: {combined!r}",
            )
            record(tid_name)

        def get_th(cert_obj, th_id):
            for th in cert_obj["theorems"]:
                if th["id"] == th_id:
                    return th
            raise AuditFailure(f"Missing theorem {th_id}")

        # 1. Structural, exact-rational, closure, center, and radius mutations on UNMODIFIED binary (19)
        c = copy.deepcopy(base_cert); get_th(c, "T2")["arcs"].pop(); run_cert_expect_fail("cpp_cert_t2_drop_arc2", c, "T2")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["arcs"].pop(); run_cert_expect_fail("cpp_cert_t1a_drop_arc8", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["arcs"][0]["guard_dir"] = 1; run_cert_expect_fail("cpp_cert_t1a_wrong_guard_dir", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["arcs"][2]["guard_val"] = [169, 100]; run_cert_expect_fail("cpp_cert_t1a_wrong_threshold_169", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["arcs"][2]["guard_val"] = [17000000000000001, 10000000000000000]; run_cert_expect_fail("cpp_cert_t1a_exact_rat_170_plus_1e_16", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["arcs"][0]["c"] = [3, 4]; run_cert_expect_fail("cpp_cert_t1a_inadmissible_comp_075", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["law"]["P_low"] = [150, 100]; run_cert_expect_fail("cpp_cert_t1a_bad_law_ordering", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["law"]["type"] = "4lvl"; run_cert_expect_fail("cpp_cert_t1a_unknown_law_name", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["arcs"][1]["u0"] = 1; run_cert_expect_fail("cpp_cert_t1a_break_mode_continuity", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1B")["arcs"][-1]["guard_idx"] = 7; run_cert_expect_fail("cpp_cert_t1b_bad_closing_guard", c, "T1B")
        c = copy.deepcopy(base_cert); get_th(c, "T2")["period_mult"] = 1; run_cert_expect_fail("cpp_cert_t2_period_mult_1", c, "T2")
        c = copy.deepcopy(base_cert); get_th(c, "T2")["arcs"][0]["simultaneous_u_off"] = True; run_cert_expect_fail("cpp_cert_t2_simultaneous_uoff_true", c, "T2")
        c = copy.deepcopy(base_cert); get_th(c, "T3A")["arcs"][1]["simultaneous_u_off"] = False; run_cert_expect_fail("cpp_cert_t3a_drop_uoff_flag", c, "T3A")
        c = copy.deepcopy(base_cert); get_th(c, "T3A")["c_init"] = [1, 1]; run_cert_expect_fail("cpp_cert_t3a_wrong_c_init", c, "T3A")
        c = copy.deepcopy(base_cert); get_th(c, "T3A")["arcs"][0]["u1"] = 0; run_cert_expect_fail("cpp_cert_t3a_break_symmetry", c, "T3A")
        c = copy.deepcopy(base_cert); get_th(c, "T2")["rad"][0] = 0.0; run_cert_expect_fail("cpp_cert_t2_zero_radius", c, "T2")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["center"][1] += 1.0e-6; run_cert_expect_fail("cpp_cert_t1a_center_shifted_outside_box", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T1A")["law"]["type"] = "2lvl"; run_cert_expect_fail("cpp_cert_t1a_bad_law_type", c, "T1A")
        c = copy.deepcopy(base_cert); get_th(c, "T2")["arcs"] = []; run_cert_expect_fail("cpp_cert_t2_empty_itinerary", c, "T2")

        # 2. Physical-parameter mutations on UNMODIFIED fixed-center binary (16)
        param_muts = [
            ("cpp_param_M_goods", "M_goods", [205, 1]),
            ("cpp_param_Cp_goods", "Cp_goods", [1020, 1]),
            ("cpp_param_UA_ga", "UA_ga", [305, 1]),
            ("cpp_param_M_wall", "M_wall", [265, 1]),
            ("cpp_param_Cp_wall", "Cp_wall", [395, 1]),
            ("cpp_param_UA_aw", "UA_aw", [510, 1]),
            ("cpp_param_M_air", "M_air", [52, 1]),
            ("cpp_param_Cp_air", "Cp_air", [1020, 1]),
            ("cpp_param_UA_wr_max", "UA_wr_max", [4080, 1]),
            ("cpp_param_tau_fill", "tau_fill", [41, 1]),
            ("cpp_param_V_suc", "V_suc", [51, 10]),
            ("cpp_param_V_sl", "V_sl", [82, 1000]),
            ("cpp_param_eta_vol", "eta_vol", [82, 100]),
            ("cpp_param_Q_airload", "Q_airload", [3060, 1]),
            ("cpp_param_m_ref_const", "m_ref_const", [205, 1000]),
            ("cpp_param_c_Te0", "c_Te0", [-515005, 10000]),
        ]
        for tid_name, pkey, new_rat in param_muts:
            c = copy.deepcopy(base_cert)
            c["parameters"][pkey] = new_rat
            run_cert_expect_fail(tid_name, c, "T2")

        # 3. Literal manuscript center replay (final POST SHA-256 check runs after very last binary call)
        lit_centers = parse_literal_centers_from_paper(root)
        lit_cert = copy.deepcopy(base_cert)
        for th in lit_cert["theorems"]:
            th["center"] = lit_centers[th["id"]]
        lit_file = tmp_path / "cert_literal_paper_centers.json"
        lit_out = tmp_path / "out_literal_paper_centers"
        lit_out.mkdir(parents=True, exist_ok=True)
        lit_file.write_text(json.dumps(lit_cert))
        lit_res = subprocess.run(
            [str(cpp_bin), "--cert", str(lit_file), "--out-dir", str(lit_out)],
            capture_output=True, text=True, check=False,
        )
        require(lit_res.returncode == 0, f"Literal manuscript Table 3 centers failed fixed-center Krawczyk: {lit_res.stderr}")
        record("paper_tab_centers_literal_fixed_center_pass")

        # 4. Lossless 169-bit arb_to_mp_iv & native arb.contains() Picard controls (3)
        arb_mod._sync_mp_prec()
        arb_mod.flint_ctx.prec = 160
        edge_arbs = [
            arb_mod.arb(1) + arb_mod.arb(1) / arb_mod.arb(2**100),
            arb_mod.arb(1) / arb_mod.arb(3),
            -arb_mod.arb(1) / arb_mod.arb(7),
            arb_mod.arb(0),
            arb_mod.arb(1) / arb_mod.arb(2**120),
        ]
        for a_val in edge_arbs:
            iv = arb_mod.arb_to_mp_iv(a_val)
            require(
                mpi_raw_to_fraction(iv._mpi_[0]) <= arb_end_to_fraction(a_val.lower())
                and mpi_raw_to_fraction(iv._mpi_[1]) >= arb_end_to_fraction(a_val.upper()),
                f"arb_to_mp_iv lost outward enclosure on {a_val}",
            )
        record("arb_to_mp_iv_exact_edge_rationals_superset")

        n_checked_640 = 0
        for tid in ("T1A", "T1B", "T2", "T3A", "T3B", "T3C-1"):
            for lo_f, hi_f in arb_sum["ode_arb"][tid]["J_box"]:
                a_val = arb_mod.arb(lo_f).union(arb_mod.arb(hi_f))
                iv = arb_mod.arb_to_mp_iv(a_val)
                require(
                    mpi_raw_to_fraction(iv._mpi_[0]) <= arb_end_to_fraction(a_val.lower())
                    and mpi_raw_to_fraction(iv._mpi_[1]) >= arb_end_to_fraction(a_val.upper()),
                    f"arb_to_mp_iv superset failed on {tid} J_box",
                )
                n_checked_640 += 1
        for tid in ("T3A", "T3B", "T3C-1", "T3C-2"):
            for lo_f, hi_f in arb_sum["ode_arb"][tid]["J_pre_uoff"]:
                a_val = arb_mod.arb(lo_f).union(arb_mod.arb(hi_f))
                iv = arb_mod.arb_to_mp_iv(a_val)
                require(
                    mpi_raw_to_fraction(iv._mpi_[0]) <= arb_end_to_fraction(a_val.lower())
                    and mpi_raw_to_fraction(iv._mpi_[1]) >= arb_end_to_fraction(a_val.upper()),
                    f"arb_to_mp_iv superset failed on {tid} J_pre_uoff",
                )
                n_checked_640 += 1
        require(n_checked_640 == 640, f"Expected 640 checked entries, got {n_checked_640}")
        record("arb_to_mp_iv_all_640_matrix_entries_superset")

        wider = arb_mod.arb(1, 2**-134)
        narrower = arb_mod.arb(1, 2**-135)
        require(arb_mod.arb_subset(wider, narrower) is False, "arb_subset falsely accepted wider ball inside narrower ball")
        require(arb_mod.arb_subset(narrower, wider) is True, "arb_subset falsely rejected narrower ball inside wider ball")
        record("arb_picard_subset_rejects_wider_ball")

        # 5. Dual-backend spectral, nonleading contraction, eigenvector, row/col zeroing & full-period T2 negation controls (29)
        def mut_j(src_name, tag, mode):
            dst = tmp_path / f"{tag}_{src_name}"
            write_mutated_J(cpp_dir / src_name, dst, mode)
            return dst

        expect_fail(lambda: arb_mod.certify_spectrum_dual("T1A", "mut", mut_j("J_t1a_3lvl.txt", "s110", "scale_1_10"), False, "pf"), "spec_t1a_scale_1_10_fails")
        expect_fail(lambda: arb_mod.certify_spectrum_dual("T1A", "mut", mut_j("J_t1a_3lvl.txt", "inf", "inflate"), False, "pf"), "spec_t1a_inflate_rad_fails")
        expect_fail(lambda: arb_mod.certify_spectrum_dual("T1B", "mut", mut_j("J_t1b_2lvl.txt", "s180", "scale_1_80"), False, "pf"), "spec_t1b_scale_1_80_fails")
        expect_fail(lambda: arb_mod.certify_spectrum_dual("T1B", "mut", mut_j("J_t1b_2lvl.txt", "inf", "inflate"), False, "pf"), "spec_t1b_inflate_rad_fails")
        expect_fail(lambda: arb_mod.certify_spectrum_dual("T2", "mut", mut_j("J_t2_anti.txt", "s085", "scale_0_85"), True, "saddle"), "spec_t2_scale_0_85_fails")
        expect_fail(lambda: arb_mod.certify_spectrum_dual("T2", "mut", mut_j("J_t2_anti.txt", "s250", "scale_2_50"), True, "saddle"), "spec_t2_scale_2_50_fails")
        _, _, j_t2_arb = arb_mod.load_J_both(cpp_dir / "J_t2_anti.txt")
        j_t2_full_neg = -(j_t2_arb * j_t2_arb)
        expect_fail(
            lambda: arb_mod.certify_spectrum_dual("T2", "full_neg", square=False, mode="saddle", j_arb_override=j_t2_full_neg),
            "spec_t2_negate_full_period_fails",
        )
        expect_fail(lambda: arb_mod.certify_spectrum_dual("T2", "mut", mut_j("J_t2_anti.txt", "inf", "inflate"), True, "saddle"), "spec_t2_inflate_rad_fails")

        expect_fail(
            lambda: arb_mod.certify_spectrum_dual("T3A", "s300", mut_j("J_t3a_sync_3lvl.txt", "s300", "scale_3_00"), False, "bouligand_unstable", pre_uoff_path=cpp_dir / "J_pre_uoff_t3a.txt"),
            "spec_t3a_scale_3_00_nonleading_fails",
        )
        for tid, jf, jpf, sc_mode, sc_tag in (
            ("T3A", "J_t3a_sync_3lvl.txt", "J_pre_uoff_t3a.txt", "scale_0_40", "spec_t3a_scale_0_40_fails"),
            ("T3B", "J_t3b_sync_danfoss.txt", "J_pre_uoff_t3b.txt", "scale_0_60", "spec_t3b_scale_0_60_fails"),
            ("T3C-1", "J_t3c_sync_db20.txt", "J_pre_uoff_t3c1.txt", "scale_0_45", "spec_t3c1_scale_0_45_fails"),
        ):
            pfx = tid.lower().replace("-", "")
            expect_fail(lambda jf=jf, jpf=jpf, sc_mode=sc_mode, tid=tid: arb_mod.certify_spectrum_dual(tid, "mut", mut_j(jf, sc_mode, sc_mode), False, "bouligand_unstable", pre_uoff_path=cpp_dir / jpf), sc_tag)
            expect_fail(lambda jf=jf, jpf=jpf, tid=tid: arb_mod.certify_spectrum_dual(tid, "mut", mut_j(jf, "zrow", "zero_ta2_row"), False, "bouligand_unstable", pre_uoff_path=cpp_dir / jpf), f"spec_{pfx}_zero_ta2_row_fails")
            expect_fail(lambda jf=jf, jpf=jpf, tid=tid: arb_mod.certify_spectrum_dual(tid, "mut", mut_j(jf, "zcol", "zero_ta2_col"), False, "bouligand_unstable", pre_uoff_path=cpp_dir / jpf), f"spec_{pfx}_zero_ta2_true_col_fails")
            expect_fail(lambda jf=jf, jpf=jpf, tid=tid: arb_mod.certify_spectrum_dual(tid, "mut", mut_j(jf, "neg", "negate"), False, "bouligand_unstable", pre_uoff_path=cpp_dir / jpf), f"spec_{pfx}_negate_eig_fails")
            expect_fail(lambda jf=jf, jpf=jpf, tid=tid: arb_mod.certify_spectrum_dual(tid, "mut", cpp_dir / jf, False, "bouligand_unstable", pre_uoff_path=mut_j(jpf, "flip_pre", "negate")), f"spec_{pfx}_flip_pre_uoff_sign_fails")
            expect_fail(lambda jf=jf, jpf=jpf, tid=tid: arb_mod.certify_spectrum_dual(tid, "mut", mut_j(jf, "inf", "inflate"), False, "bouligand_unstable", pre_uoff_path=cpp_dir / jpf), f"spec_{pfx}_inflate_rad_fails")

        expect_fail(lambda: arb_mod.certify_spectrum_dual("T3A", "nopre", cpp_dir / "J_t3a_sync_3lvl.txt", False, "bouligand_unstable", pre_uoff_path=None), "spec_t3a_missing_pre_uoff_fails")
        t3a_j_arb = arb_mod.arb_mat(8, 8)
        t3a_jp_neg = arb_mod.arb_mat(8, 8)
        for idx_k in range(64):
            r_i, c_j = divmod(idx_k, 8)
            lo_j, hi_j = arb_sum["ode_arb"]["T3A"]["J_box"][idx_k]
            t3a_j_arb[r_i, c_j] = arb_mod.arb(lo_j).union(arb_mod.arb(hi_j))
            lo_p, hi_p = arb_sum["ode_arb"]["T3A"]["J_pre_uoff"][idx_k]
            t3a_jp_neg[r_i, c_j] = -arb_mod.arb(lo_p).union(arb_mod.arb(hi_p))
        expect_fail(
            lambda: arb_mod.certify_spectrum_dual("T3A", "arb_flip_pre", square=False, mode="bouligand_unstable", j_arb_override=t3a_j_arb, pre_uoff_arb_override=t3a_jp_neg),
            "spec_t3a_flipped_pre_uoff_caught_by_mpmath_and_arb",
        )

        # 6. 4-cone Lyapunov, Arb structural/exact-rational, overlap, and live CLI fail-closed controls (22)
        expect_fail(lambda: arb_mod.certify_t3c2_all4_cones(cert_path=cert_path, scale_override=1.15), "cones_t3c2_scale_1_15_fails")
        expect_fail(lambda: arb_mod.certify_t3c2_all4_cones(cert_path=cert_path, L_override=np.eye(8).tolist()), "cones_t3c2_bad_cholesky_L_fails")
        expect_fail(lambda: arb_mod.certify_t3c2_all4_cones(cert_path=cert_path, inflate_override=0.35), "cones_t3c2_inflate_J_fails")
        expect_fail(lambda: arb_mod.certify_t3c2_all4_cones(cert_path=cert_path, cpp_j_path=cpp_dir / "J_t1a_3lvl.txt"), "cones_t3c2_wrong_cpp_overlap_fails")
        expect_fail(
            lambda: arb_mod.certify_t3c2_all4_cones(cert_path=cert_path, Q_override=np.zeros((8, 8))),
            "cones_t3c2_singular_Q_override_raises_verification_error",
            exc_types=(arb_mod.VerificationError,),
        )
        c_shift = copy.deepcopy(base_cert)
        get_th(c_shift, "T3C-2")["center"][0] += 1.0e-5
        c_shift_p = tmp_path / "cert_t3c2_shift.json"
        c_shift_p.write_text(json.dumps(c_shift))
        expect_fail(lambda: arb_mod.certify_t3c2_all4_cones(cert_path=c_shift_p), "cones_t3c2_shifted_cert_center_fails")

        law3_q = ("3lvl_mid", Fraction(130, 100), Fraction(150, 100), Fraction(170, 100))
        t2_th = get_th(base_cert, "T2")
        t1a_th = get_th(base_cert, "T1A")
        t3c1_th = get_th(base_cert, "T3C-1")

        t2_arcs_drop = [(1, 0, Fraction(1, 2), 0, 0, Fraction(1, 2), ("u0_off", 3, Fraction(2, 1), -1), False)]
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(t2_arcs_drop, law3_q, True), "arb_itinerary_t2_drop_arc2_fails")
        t2_arcs_5000001 = [
            (1, 0, Fraction(1, 2), 0, 0, Fraction(1, 2), ("u0_off", 3, Fraction(2, 1), -1), False),
            (0, 0, Fraction(1, 2), 0, 1, Fraction(1, 2), ("u1_on", 7, Fraction(5000001, 1000000), +1), False),
        ]
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(t2_arcs_5000001, law3_q, True), "arb_itinerary_t2_bad_terminal_thr_5000001_fails")

        t1a_arcs_exact = arb_mod.parse_theorem_arcs_exact(t1a_th)
        bad_rat_arcs = list(t1a_arcs_exact)
        a2 = bad_rat_arcs[2]
        bad_rat_arcs[2] = (a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], (a2[6][0], a2[6][1], Fraction(17000000000000001, 10000000000000000), a2[6][3]), a2[7])
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(bad_rat_arcs, law3_q, False), "arb_exact_rat_t1a_170_plus_1e_16_fails")

        t2_arcs_5e31 = [
            (1, 0, Fraction(1, 2), 0, 0, Fraction(1, 2), ("u0_off", 3, Fraction(2, 1), -1), False),
            (0, 0, Fraction(1, 2), 0, 1, Fraction(1, 2), ("u1_on", 7, Fraction(5 * 10**31 + 1, 10**31), +1), False),
        ]
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(t2_arcs_5e31, law3_q, True), "arb_exact_rat_t2_5_plus_1e_31_fails")

        bad_comp_arcs = list(t1a_arcs_exact)
        a0 = bad_comp_arcs[0]
        bad_comp_arcs[0] = (a0[0], a0[1], Fraction(3, 4), a0[3], a0[4], a0[5], a0[6], a0[7])
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(bad_comp_arcs, law3_q, False), "arb_exact_rat_t1a_inadmissible_comp_075_fails")

        expect_fail(
            lambda: arb_mod.validate_law_cfg_exact({"type": "4lvl", "P_low": [130, 100], "P_mid": [150, 100], "P_high": [170, 100]}),
            "arb_exact_rat_t1a_unknown_law_fails",
        )
        t2_arcs_uoff = [
            (1, 0, Fraction(1, 2), 0, 0, Fraction(1, 2), ("u0_off", 3, Fraction(2, 1), -1), True),
            (0, 0, Fraction(1, 2), 0, 1, Fraction(1, 2), ("u1_on", 7, Fraction(5, 1), +1), False),
        ]
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(t2_arcs_uoff, law3_q, True), "arb_exact_rat_t2_simultaneous_uoff_true_fails")

        good_t2_arcs = arb_mod.parse_theorem_arcs_exact(t2_th)
        expect_fail(
            lambda: arb_mod.verify_orbit_arb("T2", "bad_pm", t2_th["center"], t2_th["rad"], good_t2_arcs, law3_q, 0.25, True, 1, "saddle", polish_iters=0),
            "arb_t2_period_mult_1_fails",
        )

        bad_arb_ode = copy.deepcopy(arb_sum["ode_arb"])
        del bad_arb_ode["T3C-2"]["J_pre_uoff"]
        expect_fail(lambda: arb_mod.cross_check_cpp_vs_arb(cpp_dir, bad_arb_ode, cert_obj=base_cert), "arb_overlap_missing_t3c2_jpre_fails")
        expect_fail(lambda: arb_mod.intervals_overlap(float("nan"), float("nan"), 1.0, 2.0, "nan_test"), "arb_overlap_nan_interval_fails")
        expect_fail(lambda: arb_mod.intervals_overlap(2.0, 1.0, 1.0, 2.0, "rev_test"), "arb_overlap_reversed_interval_fails")

        # Live CLI fail-closed tests on verify_refrig_arb.py
        arb_script = str(verifiers_dir / "verify_refrig_arb.py")
        cli_no_sum = tmp_path / "cli_no_sum"
        shutil.copytree(cpp_dir, cli_no_sum)
        (cli_no_sum / "cpp_summary.json").unlink()
        r_ns = subprocess.run([sys.executable, "-O", "-B", arb_script, "--cert", str(cert_path), "--cpp-dir", str(cli_no_sum), "--mode", "ode"], capture_output=True, text=True, check=False)
        require(r_ns.returncode in (1, 2) and "cpp_summary.json" in (r_ns.stdout + r_ns.stderr), f"verify_refrig_arb.py missing cpp_summary.json check failed: rc={r_ns.returncode}, err={r_ns.stderr!r}")
        record("arb_cli_missing_cpp_summary_fails")

        cli_no_jp = tmp_path / "cli_no_jp"
        shutil.copytree(cpp_dir, cli_no_jp)
        (cli_no_jp / "J_pre_uoff_t3c2.txt").unlink()
        r_nj = subprocess.run([sys.executable, "-O", "-B", arb_script, "--cert", str(cert_path), "--cpp-dir", str(cli_no_jp), "--mode", "ode"], capture_output=True, text=True, check=False)
        require(r_nj.returncode in (1, 2) and "J_pre_uoff_t3c2.txt" in (r_nj.stdout + r_nj.stderr), f"verify_refrig_arb.py missing J_pre_uoff_t3c2.txt check failed: rc={r_nj.returncode}, err={r_nj.stderr!r}")
        record("arb_cli_missing_t3c2_jpre_fails")

        cli_nan = tmp_path / "cli_nan"
        shutil.copytree(cpp_dir, cli_nan)
        jlines = (cli_nan / "J_t1a_3lvl.txt").read_text().splitlines()
        jlines[0] = "nan nan"
        (cli_nan / "J_t1a_3lvl.txt").write_text("\n".join(jlines) + "\n")
        r_nn = subprocess.run([sys.executable, "-O", "-B", arb_script, "--cert", str(cert_path), "--cpp-dir", str(cli_nan), "--mode", "spectrum"], capture_output=True, text=True, check=False)
        require(r_nn.returncode in (1, 2) and ("nan" in (r_nn.stdout + r_nn.stderr).lower() or "finite" in (r_nn.stdout + r_nn.stderr).lower()), f"verify_refrig_arb.py NaN Jacobian check failed: rc={r_nn.returncode}, err={r_nn.stderr!r}")
        record("arb_cli_nan_jacobian_entry_fails")

        bad_c_t2 = list(t2_th["center"])
        bad_c_t2[0] += 0.05
        expect_fail(
            lambda: arb_mod.verify_orbit_arb("T2", "bad_ctr", bad_c_t2, t2_th["rad"], good_t2_arcs, law3_q, 0.25, True, 2, "saddle", polish_iters=0),
            "arb_ode_t2_bad_center_fails",
        )
        bad_t3c1_arcs = [
            (1, 1, Fraction(1, 2), 1, 1, Fraction(1, 1), ("c_100", 0, Fraction(160, 100), +1), False),
            (1, 1, Fraction(1, 1), 0, 0, Fraction(1, 1), ("u0_off", 3, Fraction(2, 1), -1), True),
            (0, 0, Fraction(1, 1), 0, 0, Fraction(1, 2), ("c_50", 0, Fraction(130, 100), -1), False),
            (0, 0, Fraction(1, 2), 1, 1, Fraction(1, 2), ("u0_on", 3, Fraction(5, 1), +1), False),
        ]
        expect_fail(
            lambda: arb_mod.verify_sync_bouligand_arb("T3C-1", "bad_guard", t3c1_th["center"], t3c1_th["rad"], bad_t3c1_arcs, ("2lvl", Fraction(130, 100), Fraction(150, 100), Fraction(170, 100)), Fraction(1, 2), 0.25, polish_iters=0),
            "arb_ode_t3c1_bad_guard_fails",
        )

        # 7. PI+deadband & hysteresis controls (2)
        require(pi_sum["hysteresis_controls"]["T3A_3lvl_130_150_170"]["max_dTa"] > 1.0, "T3A hysteresis control failed")
        record("pi_positive_control_hyst_t3a_diverges")
        tc_small = [r for r in pi_sum["pi_two_clock_ecc2007"] if r["sh"] < 1e-2]
        require(len(tc_small) == 2 and all(r["max_dTa"] < 1e-6 for r in tc_small), "Two-clock 1s-valve small-offset sync failed")
        record("pi_two_clock_small_offset_syncs")

        # 8. Lean source & 3-kernel / 4-run receipt controls (8)
        lean_dir = root / "lean"
        lean_files = sorted(lean_dir.rglob("*.lean"))
        require(len(lean_files) >= 4, "Missing Lean source files")
        forbidden_lean = re.compile(r"\b(sorry|admit|native_decide|Float|unsafe|extern)\b")
        for lf in lean_files:
            txt = lf.read_text()
            require(forbidden_lean.search(txt) is None, f"Forbidden Lean token in {lf.name}")
            if lf.name != "CheckAxioms.lean":
                require(re.search(r"^\s*axiom\b", txt, re.MULTILINE) is None, f"Custom axiom in {lf.name}")
        record("lean_zero_sorry_admit_native_decide_float")

        expected_thms = [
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
        ax_log = (root / "receipts" / "lean" / "axioms.log").read_text()
        parse_lean_axioms_strict(ax_log, expected_thms)
        record("lean_axioms_strict_standard_three_only")

        ax_lines = ax_log.rstrip("\r\n").splitlines()
        dup_log = "\n".join(ax_lines[:-1] + ["'SupermarketRefrigCert.krawczyk_existence_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]", ax_lines[-1]]) + "\n"
        expect_fail(lambda: parse_lean_axioms_strict(dup_log, expected_thms), "lean_axioms_duplicate_detector_works", (AuditFailure,))
        bad_ax_log = ax_log.replace("Quot.sound", "Lean.ofReduceBool", 1)
        expect_fail(lambda: parse_lean_axioms_strict(bad_ax_log, expected_thms), "lean_axioms_bad_axiom_detector_works", (AuditFailure,))
        miss_ax_log = "\n".join(ln for ln in ax_log.splitlines() if "common_lyapunov_switched_contraction" not in ln)
        expect_fail(lambda: parse_lean_axioms_strict(miss_ax_log, expected_thms), "lean_axioms_missing_theorem_detector_works", (AuditFailure,))

        require("replaying SupermarketRefrigCert with --fresh" in (root / "receipts" / "lean" / "leanchecker_fresh.log").read_text(), "leanchecker receipt invalid")
        record("lean_kernel_leanchecker_receipt_pass")
        nan_txt = (root / "receipts" / "lean" / "nanoda.log").read_text()
        require("Checked " in nan_txt and "with no errors" in nan_txt, "nanoda receipt invalid")
        record("lean_kernel_nanoda_receipt_pass")
        con_txt = (root / "receipts" / "lean" / "con_ron.log").read_text()
        require("accepted " in con_txt and "(--verified)" in con_txt, "con-ron receipt invalid")
        record("lean_kernel_conron_receipt_pass")

        # 9. AST, bundle hygiene, raw-PDF + 100% Flate-stream scan, and exact manifest inventory (11)
        py_files = sorted(root.rglob("*.py"))
        require(len(py_files) >= 3, "Expected >= 3 Python files in release")
        for pf in py_files:
            tree = ast.parse(pf.read_text(), filename=str(pf))
            for node in ast.walk(tree):
                require(not isinstance(node, ast.Assert), f"Forbidden AST assert in {pf.relative_to(root)}:{getattr(node, 'lineno', '?')}")
        record("ast_zero_assert_in_all_python_files")

        for pf in py_files:
            tree = ast.parse(pf.read_text(), filename=str(pf))
            for node in ast.walk(tree):
                if isinstance(node, ast.ExceptHandler):
                    require(node.type is not None, f"Bare except in {pf.relative_to(root)}:{node.lineno}")
                    if isinstance(node.type, ast.Name):
                        require(node.type.id not in ("Exception", "BaseException"), f"Broad except {node.type.id} in {pf.relative_to(root)}:{node.lineno}")
        record("ast_zero_broad_except_in_all_python_files")

        all_paths = list(root.rglob("*"))
        require(all(not p.is_symlink() for p in all_paths), "Symlink detected in release bundle")
        record("bundle_zero_symlinks")

        bad_artifacts = [p for p in all_paths if p.name in (".lake", "__pycache__", ".DS_Store") or p.suffix in (".olean", ".pyc", ".ilean")]
        require(len(bad_artifacts) == 0, f"Forbidden build/cache artifacts in bundle: {bad_artifacts}")
        record("bundle_zero_lake_olean_pycache")

        total_bytes = sum(p.stat().st_size for p in all_paths if p.is_file())
        require(total_bytes < 10 * 1024 * 1024, f"Bundle exceeds 10 MB: {total_bytes} bytes")
        record("bundle_size_under_10mb")

        text_exts = {".py", ".cpp", ".h", ".lean", ".tex", ".md", ".cff", ".toml", ".json", ".sh", ".log", ".sha256", ".txt", ""}
        for p in sorted(all_paths):
            if not p.is_file():
                continue
            rel = str(p.relative_to(root))
            scan_release_hygiene(rel, f"filename:{rel}")
            if p.suffix.lower() in text_exts and p.name != "supermarket_refrig_hybrid_cert.pdf":
                scan_release_hygiene(p.read_text(errors="replace"), f"file:{rel}")
        record("bundle_release_wide_hygiene_zero_self_exemption")

        pdf_path = root / "paper" / "supermarket_refrig_hybrid_cert.pdf"
        require(pdf_path.exists(), "Manuscript PDF missing")
        pdf_bytes = pdf_path.read_bytes()
        pdf_latin = pdf_bytes.decode("latin-1", errors="replace")
        streams = extract_all_pdf_streams(pdf_bytes)
        require(len(streams) > 0, "No PDF streams extracted")
        has_date = ("D:20261225" in pdf_latin) or any(b"D:20261225" in sb for sb in streams)
        require(has_date, "PDF CreationDate does not match 2026-12-25")
        scan_release_hygiene(pdf_latin, "pdf_raw_bytes")
        record("pdf_creation_date_2026_12_25_and_raw_bytes_clean")

        for idx_s, s_bytes in enumerate(streams):
            scan_release_hygiene(s_bytes.decode("latin-1", errors="replace"), f"pdf_stream_{idx_s}")
        record("pdf_100pct_flate_streams_clean")

        sentinel_tok = "flatehygienesentinel9917"
        fake_pdf = b"%PDF-1.5\n1 0 obj\n<< /Filter /FlateDecode >>\nstream\n" + zlib.compress(b"BT (" + sentinel_tok.encode() + b") Tj ET") + b"\nendstream\nendobj\n"
        def scan_fake_pdf():
            for st in extract_all_pdf_streams(fake_pdf):
                scan_release_hygiene(st.decode("latin-1", errors="replace"), "synthetic_flate", extra_token_hashes=frozenset({sha256_token(sentinel_tok)}))
        expect_fail(scan_fake_pdf, "pdf_flate_scanner_catches_injected_sentinel", (AuditFailure,))

        verify_manifest_inventory(root)
        record("manifest_exact_inventory_and_zero_nested_sha")

        man_tmp = tmp_path / "man_neg"
        man_tmp.mkdir()
        (man_tmp / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
        lic_h = sha256_file(man_tmp / "LICENSE")
        (man_tmp / "MANIFEST.sha256").write_text(f"{lic_h}  LICENSE\n")
        verify_manifest_inventory(man_tmp)
        (man_tmp / "extra.txt").write_text("unlisted")
        caught_u = False
        try:
            verify_manifest_inventory(man_tmp)
        except AuditFailure:
            caught_u = True
        require(caught_u, "Manifest inventory check failed to reject unlisted file")
        (man_tmp / "extra.txt").unlink()
        (man_tmp / "MANIFEST.sha256").write_text(f"{lic_h}  LICENSE\n{lic_h}  LICENSE\n")
        caught_d = False
        try:
            verify_manifest_inventory(man_tmp)
        except AuditFailure:
            caught_d = True
        require(caught_d, "Manifest inventory check failed to reject duplicate entry")
        (man_tmp / "sub.sha256").write_text("dummy")
        sub_h = sha256_file(man_tmp / "sub.sha256")
        (man_tmp / "MANIFEST.sha256").write_text(f"{lic_h}  LICENSE\n{sub_h}  sub.sha256\n")
        caught_n = False
        try:
            verify_manifest_inventory(man_tmp)
        except AuditFailure:
            caught_n = True
        require(caught_n, "Manifest inventory check failed to reject nested .sha256 file")
        (man_tmp / "sub.sha256").unlink()
        (man_tmp / "MANIFEST.sha256").write_text(f"{lic_h}  LICENSE\n")
        lic_bytes = bytearray((man_tmp / "LICENSE").read_bytes())
        lic_bytes[0] ^= 0x01
        (man_tmp / "LICENSE").write_bytes(bytes(lic_bytes))
        sh_res = subprocess.run(["shasum", "-a", "256", "-c", "MANIFEST.sha256"], cwd=str(man_tmp), capture_output=True, text=True, check=False)
        require(sh_res.returncode in (1, 2) and "FAILED" in (sh_res.stdout + sh_res.stderr), f"shasum -a 256 -c failed to detect 1-byte LICENSE mutation: rc={sh_res.returncode}")
        record("manifest_inventory_catches_unlisted_duplicate_nested_and_1byte_tamper")

        # 10. Complete table-binding fidelity & outward-rounding audit + negative mutation controls (7)
        readme_txt = (root / "README.md").read_text()
        tex_txt = (root / "paper" / "supermarket_refrig_hybrid_cert.tex").read_text()
        check_table_fidelity_readme(readme_txt, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum)
        record("table_fidelity_readme_full")
        check_table_fidelity_tab_master(tex_txt, cpp_sum, arb_sum)
        record("table_fidelity_paper_tab_master_full")
        check_table_fidelity_tab_itinerary(tex_txt, cpp_sum, base_cert)
        record("table_fidelity_paper_tab_itinerary_full")
        check_table_fidelity_tab_pi(tex_txt, pi_sum)
        record("table_fidelity_paper_tab_pi_full")

        expect_fail(
            lambda: check_table_fidelity_tab_master(tex_txt.replace("0.95699", "0.11000"), cpp_sum, arb_sum),
            "table_audit_catches_mutated_spectrum_095699_to_011000",
            (AuditFailure,),
        )
        expect_fail(
            lambda: check_table_fidelity_tab_itinerary(tex_txt.replace("(1,0,0.5)", "(1,1,0.5)", 1), cpp_sum, base_cert),
            "table_audit_catches_mutated_itinerary_mode",
            (AuditFailure,),
        )
        expect_fail(
            lambda: check_table_fidelity_tab_pi(tex_txt.replace("$39.6$", "$0.0$", 1), pi_sum),
            "table_audit_catches_mutated_pi_comp_39_6_to_0_0",
            (AuditFailure,),
        )

        # 11. Permanent AI disclosure, CITATION.cff & receipts (5)
        for rel_f, tid_name in (
            ("AUTHORS.md", "disclosure_present_authors_md"),
            ("README.md", "disclosure_present_readme_md"),
            ("paper/supermarket_refrig_hybrid_cert.tex", "disclosure_present_paper_tex"),
        ):
            txt = (root / rel_f).read_text()
            require("Anders Houlberg" in txt and "0009-0001-5943-3957" in txt, f"Missing author/ORCID in {rel_f}")
            require("AI-Assisted Research" in txt, f"Missing AI disclosure heading in {rel_f}")
            for vendor in ("Google", "OpenAI", "Anthropic"):
                require(vendor in txt, f"Missing public vendor family {vendor} in {rel_f}")
            record(tid_name)

        cit = (root / "CITATION.cff").read_text()
        require("Houlberg" in cit and "Anders" in cit and "0009-0001-5943-3957" in cit and "MIT" in cit and 'version: "1.0.0"' in cit, "CITATION.cff metadata invalid")
        record("citation_cff_v1_author_orcid_mit")

        r1 = (root / "receipts" / "pdf" / "build_run1.txt").read_text().strip()
        r2 = (root / "receipts" / "pdf" / "build_run2.txt").read_text().strip()
        pdf_sha = sha256_file(pdf_path)
        require(r1 == r2 and r1.startswith(pdf_sha), "PDF 2/2 bit-exact receipt mismatch")
        record("receipts_lean_and_pdf_2of2_present")

        # 12. Extended structural, mass-linearity, proved exp_iv, narrowing, identity, table & hygiene controls
        # Repeated 6-arc T2 itinerary (3 half-periods) rejected by BOTH C++17 and Arb
        t2_a = copy.deepcopy(get_th(base_cert, "T2")["arcs"])
        def swap_arc_dict(a):
            b = copy.deepcopy(a)
            b["u0"], b["u1"] = a["u1"], a["u0"]
            b["u0_next"], b["u1_next"] = a["u1_next"], a["u0_next"]
            if a["guard_idx"] == 3:
                b["guard_idx"] = 7
                b["guard_name"] = "u1_off" if a["guard_dir"] < 0 else "u1_on"
            elif a["guard_idx"] == 7:
                b["guard_idx"] = 3
                b["guard_name"] = "u0_off" if a["guard_dir"] < 0 else "u0_on"
            return b
        t2_6arcs = copy.deepcopy(t2_a) + [swap_arc_dict(x) for x in t2_a] + copy.deepcopy(t2_a)
        c_6arc = copy.deepcopy(base_cert)
        get_th(c_6arc, "T2")["arcs"] = t2_6arcs
        run_cert_expect_fail("cpp_cert_t2_repeated_6arc_fails", c_6arc, "T2")
        t2_6arcs_exact = arb_mod.parse_theorem_arcs_exact(get_th(c_6arc, "T2"))
        expect_fail(lambda: arb_mod.validate_itinerary_8d_arb(t2_6arcs_exact, law3_q, True), "arb_itinerary_t2_repeated_6arc_fails")

        # Scaled M_ref_max = 2x mass-linearity consistency in BOTH C++17 & Arb + zero M_ref_max rejection
        c_2x = copy.deepcopy(base_cert)
        c_2x["parameters"]["M_ref_max"] = [2, 1]
        for k_dbl in ("m_ref_const", "V_suc", "V_sl"):
            num, den = c_2x["parameters"][k_dbl]
            c_2x["parameters"][k_dbl] = [2 * num, den]
        for k_hlf in ("c_dh0", "c_dh1", "c_dh2"):
            num, den = c_2x["parameters"][k_hlf]
            c_2x["parameters"][k_hlf] = [num, 2 * den]
        t2_2x = get_th(c_2x, "T2")
        t2_2x["center"][3] *= 2.0
        t2_2x["center"][7] *= 2.0
        t2_2x["rad"][3] *= 2.0
        t2_2x["rad"][7] *= 2.0
        c2x_file = tmp_path / "cert_mref_2x.json"
        c2x_out = tmp_path / "out_mref_2x"
        c2x_out.mkdir(parents=True, exist_ok=True)
        c2x_file.write_text(json.dumps(c_2x))
        r2x = subprocess.run([str(cpp_bin), "--cert", str(c2x_file), "--out-dir", str(c2x_out), "--only", "T2"], capture_output=True, text=True, check=False)
        require(r2x.returncode == 0, f"Scaled 2x M_ref_max T2 C++17 check failed: {r2x.stderr}")
        sum_2x = json.loads((c2x_out / "cpp_summary.json").read_text())["T2"]
        mr_orig_lo, mr_orig_hi = cpp_sum["T2"]["mr_star"][0]
        mr_2x_lo, mr_2x_hi = sum_2x["mr_star"][0]
        require(
            arb_mod.intervals_overlap(2.0 * mr_orig_lo, 2.0 * mr_orig_hi, mr_2x_lo, mr_2x_hi, "mref_2x_cpp"),
            f"C++17 2x M_ref_max mass did not double: orig=[{mr_orig_lo},{mr_orig_hi}] vs 2x=[{mr_2x_lo},{mr_2x_hi}]",
        )
        par_2x = arb_mod.make_params_from_cert(c_2x["parameters"])
        arb_2x = arb_mod.verify_orbit_arb("T2", "2x_mref", t2_2x["center"], t2_2x["rad"], good_t2_arcs, law3_q, 0.25, True, 2, "saddle", polish_iters=0, par=par_2x)
        require(
            arb_mod.intervals_overlap(2.0 * mr_orig_lo, 2.0 * mr_orig_hi, arb_2x["mr_star"][0][0], arb_2x["mr_star"][0][1], "mref_2x_arb"),
            "Arb 2x M_ref_max mass did not double",
        )
        record("cpp_and_arb_mref_max_2x_mass_linearity")

        c_m0 = copy.deepcopy(base_cert); c_m0["parameters"]["M_ref_max"] = [0, 1]
        run_cert_expect_fail("cpp_param_mref_max_zero_fails", c_m0, "T2")
        expect_fail(lambda: arb_mod.make_params_from_cert(c_m0["parameters"]), "arb_param_mref_max_zero_fails")

        # Proved C++17 Iv::exp_iv cross-check against 160-bit Arb across full operating range
        arb_mod.flint_ctx.prec = 160
        for x_test in (-180.0, -40.0, -10.5, -1.0, -0.35, 0.0, 0.35, 1.0, 10.5, 145.0, 165.0, 177.0):
            ex_res = subprocess.run([str(cpp_bin), "--test-exp", repr(x_test)], capture_output=True, text=True, check=False)
            require(ex_res.returncode == 0, f"C++ --test-exp failed at {x_test}")
            elo_s, ehi_s = ex_res.stdout.strip().split()
            elo_f, ehi_f = float(elo_s), float(ehi_s)
            e_arb = arb_mod.arb(x_test).exp()
            require(
                arb_mod.arb(elo_f) <= e_arb.lower() and arb_mod.arb(ehi_f) >= e_arb.upper(),
                f"Iv::exp_iv({x_test})=[{elo_f},{ehi_f}] failed to enclose Arb {e_arb}",
            )
        record("cpp_proved_exp_iv_encloses_arb_across_range")

        # Verify dual-backend T3C-2 4D Krawczyk derivative norm AND normalized inclusion bound tightly against advertised ceilings
        c4 = arb_sum["t3c2_all4_cones"]
        require(
            0.0 < c4["krawczyk_norm_arb"] <= 0.003102 and 0.0 < c4["krawczyk_norm_mp"] <= 0.003102
            and 0.0 < c4["krawczyk_inclusion_arb"] <= 0.005744 and 0.0 < c4["krawczyk_inclusion_mp"] <= 0.005744
            and c4["krawczyk_inclusion_mp"] >= c4["krawczyk_norm_mp"]
            and c4["max_norm"] <= 0.91289,
            f"Missing or out-of-bound dual-backend T3C-2 4D Krawczyk fields: {c4}",
        )
        record("t3c2_dual_backend_4d_krawczyk_deriv_and_inclusion_verified")

        # Integer narrowing, null center, and non-vacuous literal + Unicode-escaped duplicate JSON key attacks
        c_pm = copy.deepcopy(base_cert); get_th(c_pm, "T2")["period_mult"] = 4294967298
        run_cert_expect_fail("cpp_cert_t2_period_mult_4294967298_fails", c_pm, "T2")
        c_u0 = copy.deepcopy(base_cert); get_th(c_u0, "T2")["arcs"][0]["u0"] = 4294967297
        run_cert_expect_fail("cpp_cert_t2_u0_4294967297_fails", c_u0, "T2")
        c_null = copy.deepcopy(base_cert); get_th(c_null, "T2")["center"][3] = None
        run_cert_expect_fail("cpp_cert_t2_null_center_fails", c_null, "T2")

        out_dup = tmp_path / "out_dup"
        out_dup.mkdir(parents=True, exist_ok=True)
        # Positive baseline on out_dup proving the directory itself succeeds on valid input
        r_dup_base = subprocess.run([str(cpp_bin), "--cert", str(cert_path), "--out-dir", str(out_dup), "--only", "T2"], capture_output=True, text=True, check=False)
        require(r_dup_base.returncode == 0, f"Positive baseline on out_dup failed unexpectedly: {r_dup_base.stderr}")

        dup_json_txt = cert_path.read_text().replace('"id": "T2",', '"id": "T2", "id": "T2",', 1)
        dup_f = tmp_path / "cert_dup_key.json"
        dup_f.write_text(dup_json_txt)
        r_dup = subprocess.run([str(cpp_bin), "--cert", str(dup_f), "--out-dir", str(out_dup), "--only", "T2"], capture_output=True, text=True, check=False)
        require(r_dup.returncode in (1, 2) and "duplicate JSON object key 'id'" in r_dup.stderr,
                f"C++17 parser failed duplicate-key diagnostic check: rc={r_dup.returncode}, stderr={r_dup.stderr!r}")
        record("cpp_cert_duplicate_json_key_fails")

        esc_dup_txt = cert_path.read_text().replace('"P_low": [130, 100],', '"P_low": [130, 100], "\\u0050_low": [134, 100],', 1)
        esc_dup_f = tmp_path / "cert_esc_dup_key.json"
        esc_dup_f.write_text(esc_dup_txt)
        r_edup = subprocess.run([str(cpp_bin), "--cert", str(esc_dup_f), "--out-dir", str(out_dup), "--only", "T2"], capture_output=True, text=True, check=False)
        require(r_edup.returncode in (1, 2) and "duplicate JSON object key 'P_low'" in r_edup.stderr,
                f"C++17 parser failed Unicode-escaped duplicate-key diagnostic: rc={r_edup.returncode}, stderr={r_edup.stderr!r}")
        record("cpp_cert_escaped_unicode_duplicate_key_fails")

        expect_fail(lambda: arb_mod.load_cert_theorems_arb(esc_dup_f), "arb_cert_escaped_unicode_duplicate_key_fails")

        # C++/Arb complete certificate-input identity tamper controls + scoped partial CLI banner
        def run_cc_with_mut_cpp(mut_fn, ctrl_id, alt_cert=None, alt_cert_path=None):
            d_mut = tmp_path / f"cc_{ctrl_id}"
            shutil.copytree(cpp_dir, d_mut)
            cs = json.loads((d_mut / "cpp_summary.json").read_text())
            mut_fn(cs)
            (d_mut / "cpp_summary.json").write_text(json.dumps(cs))
            expect_fail(
                lambda: arb_mod.cross_check_cpp_vs_arb(
                    d_mut, arb_sum["ode_arb"], cert_obj=(alt_cert or base_cert), cert_path=(alt_cert_path or cert_path)
                ),
                ctrl_id,
            )

        run_cc_with_mut_cpp(lambda cs: cs["T1A"].__setitem__("pass", False), "arb_overlap_rejects_cpp_pass_false")
        run_cc_with_mut_cpp(lambda cs: cs["_meta"].__setitem__("all_pass", False), "arb_overlap_rejects_cpp_meta_all_pass_false")
        run_cc_with_mut_cpp(lambda cs: cs["T2"]["center"].__setitem__(0, cs["T2"]["center"][0] + 0.1), "arb_overlap_rejects_cpp_altered_center")
        run_cc_with_mut_cpp(lambda cs: cs["T2"]["rad"].__setitem__(0, 0.0), "arb_overlap_rejects_cpp_zero_rad")
        run_cc_with_mut_cpp(lambda cs: cs["T1A"].__setitem__("krawczyk_norm", 7.0), "arb_overlap_rejects_cpp_krawczyk_norm_7")
        run_cc_with_mut_cpp(lambda cs: cs["T1A"].__setitem__("D_closed", [[0.0, 0.0], [0.0, 0.0]]), "arb_overlap_rejects_cpp_zero_decay")

        # Inactive threshold mutation (T2 P_low: 1.30 -> 1.34) rejected BOTH via cert_sha256 AND via normalized law binding
        c_t2_134 = copy.deepcopy(base_cert)
        get_th(c_t2_134, "T2")["law"]["P_low"] = [134, 100]
        f_t2_134 = tmp_path / "cert_t2_plow_134.json"
        f_t2_134.write_text(json.dumps(c_t2_134))
        sha_134 = sha256_file(f_t2_134)
        run_cc_with_mut_cpp(
            lambda cs: cs["_meta"].__setitem__("cert_sha256", sha_134),
            "arb_overlap_rejects_cpp_changed_inactive_threshold_t2_plow_134",
            alt_cert=c_t2_134,
            alt_cert_path=f_t2_134,
        )
        run_cc_with_mut_cpp(
            lambda cs: cs["_meta"].__setitem__("cert_sha256", "0" * 64),
            "arb_overlap_rejects_cpp_cert_sha256_mismatch",
        )
        run_cc_with_mut_cpp(
            lambda cs: cs.__setitem__("T99", copy.deepcopy(cs["T2"])),
            "arb_overlap_rejects_cpp_extra_theorem_id",
        )

        # Exact binary-rational directed decimal formatting verification across C++17 & Arb (including 0.1 boundary!)
        r_fmt01 = subprocess.run([str(cpp_bin), "--test-fmt", "0.1", "6"], capture_output=True, text=True, check=False)
        require(r_fmt01.returncode == 0 and r_fmt01.stdout.strip() == "0.100000 0.100001",
                f"C++17 --test-fmt 0.1 6 failed: {r_fmt01.stdout!r}")
        require(arb_mod.fmt_floor(0.1, 6) == "0.100000" and arb_mod.fmt_ceil(0.1, 6) == "0.100001",
                f"Arb fmt_ceil(0.1, 6) failed: {arb_mod.fmt_ceil(0.1, 6)!r}")
        for x_val, digs in (
            (0.1, 6),
            (12930.82998321468, 4),
            (1.7000000239611206, 8),
            (0.9569800232253531, 7),
            (-0.5929556108838686, 6),
        ):
            r_fx = subprocess.run([str(cpp_bin), "--test-fmt", f"{x_val:.17g}", str(digs)], capture_output=True, text=True, check=False)
            require(r_fx.returncode == 0, f"C++17 --test-fmt failed at {x_val}")
            c_lo_s, c_hi_s = r_fx.stdout.strip().split()
            a_lo_s, a_hi_s = arb_mod.fmt_floor(x_val, digs), arb_mod.fmt_ceil(x_val, digs)
            qx = Fraction.from_float(x_val)
            require(c_lo_s == a_lo_s and c_hi_s == a_hi_s, f"C++ vs Arb directed fmt mismatch at {x_val}: ({c_lo_s},{c_hi_s}) vs ({a_lo_s},{a_hi_s})")
            require(Fraction(c_lo_s) <= qx <= Fraction(c_hi_s), f"Directed fmt inward at {x_val}: [{c_lo_s},{c_hi_s}]")
        # Also verify live C++17 and Arb log receipt lines satisfy exact-Fraction outward enclosure
        cpp_log_txt = (root / "receipts" / "verifiers" / "cpp_o3.log").read_text()
        m_c_p = re.search(r"THEOREM T1A:.*?Global Rigorous P\(t\) in \[([0-9.]+), ([0-9.]+)\] bar", cpp_log_txt, re.DOTALL)
        m_c_w = re.search(r"THEOREM T1A:.*?Rigorous Time-Averaged Compressor Power W_bar in \[([0-9.]+), ([0-9.]+)\] W", cpp_log_txt, re.DOTALL)
        require(m_c_p is not None and m_c_w is not None, "Could not parse T1A P/W lines in cpp_o3.log")
        _check_outward_iv_frac(m_c_p.group(1), m_c_p.group(2), cpp_sum["T1A"]["P_min"], cpp_sum["T1A"]["P_max"], "cpp_o3.log T1A P")
        _check_outward_iv_frac(m_c_w.group(1), m_c_w.group(2), cpp_sum["T1A"]["W_lo"], cpp_sum["T1A"]["W_hi"], "cpp_o3.log T1A W")
        arb_log_txt = (root / "receipts" / "verifiers" / "arb_and_spectrum.log").read_text()
        m_a_rho = re.search(r"THEOREM T1A -- 3-LEVEL.*?EXPONENTIAL STABILITY CHECK: rho_mp <= ([0-9.]+)", arb_log_txt, re.DOTALL)
        m_a_ray = re.search(r"THEOREM T3A -- 3-LEVEL.*?Opening-time ray v1_cone\[Ta2\] in Arb:\[([+-][0-9.]+), ([+-][0-9.]+)\]", arb_log_txt, re.DOTALL)
        require(m_a_rho is not None and m_a_ray is not None, "Could not parse T1A rho / T3A ray lines in arb_and_spectrum.log")
        require(Fraction(m_a_rho.group(1)) >= _frac_f(arb_sum["spectrum_dual"]["T1A"]["rho_mp"]), "arb log T1A rho_mp inward")
        _check_outward_iv_frac(
            m_a_ray.group(1), m_a_ray.group(2),
            arb_sum["spectrum_dual"]["T3A"]["v1_cone_Ta2_lo"], arb_sum["spectrum_dual"]["T3A"]["v1_cone_Ta2_hi"],
            "arb log T3A opening ray",
        )
        record("cpp_and_arb_exact_rational_directed_fmt_verified")

        r_cones = subprocess.run(
            [sys.executable, "-O", "-B", arb_script, "--cert", str(cert_path), "--cpp-dir", str(tmp_path / "empty_dir"), "--mode", "cones"],
            capture_output=True, text=True, check=False,
        )
        require(
            r_cones.returncode == 0
            and "SCOPED RUN (--mode cones)" in r_cones.stdout
            and "ALL INDEPENDENT ARB" not in r_cones.stdout,
            f"Scoped --mode cones banner invalid: rc={r_cones.returncode}",
        )
        record("arb_cli_cones_scoped_banner_not_global")

        # Live runtime exact-Fraction arb_to_mp_iv transfer count (852 = 832 spectral/cone + 20 4D Krawczyk)
        require(arb_sum.get("native_arb_to_mp_iv_transfers") == 852, f"Expected 852 live native arb_to_mp_iv transfers, got {arb_sum.get('native_arb_to_mp_iv_transfers')}")
        record("arb_to_mp_iv_live_852_runtime_transfers_verified")

        # Nested regular extra/MANIFEST.sha256 AND nested symlink extra/MANIFEST.sha256 -> ../MANIFEST.sha256 rejected
        man_nest = tmp_path / "man_nest"
        man_nest.mkdir()
        (man_nest / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
        (man_nest / "MANIFEST.sha256").write_text(f"{sha256_file(man_nest / 'LICENSE')}  LICENSE\n")
        (man_nest / "extra").mkdir()
        (man_nest / "extra" / "MANIFEST.sha256").write_text("nested manifest\n")
        expect_fail(lambda: verify_manifest_inventory(man_nest), "manifest_inventory_catches_nested_exact_manifest_basename", (AuditFailure,))

        man_sym = tmp_path / "man_sym"
        man_sym.mkdir()
        (man_sym / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
        (man_sym / "MANIFEST.sha256").write_text(f"{sha256_file(man_sym / 'LICENSE')}  LICENSE\n")
        (man_sym / "extra").mkdir()
        (man_sym / "extra" / "MANIFEST.sha256").symlink_to("../MANIFEST.sha256")
        expect_fail(lambda: verify_manifest_inventory(man_sym), "manifest_inventory_catches_nested_symlink_manifest", (AuditFailure,))

        # Failed C++17 verification (empty itinerary) must still write syntactically valid JSON with _meta.all_pass == False
        c_empty_v = copy.deepcopy(base_cert); get_th(c_empty_v, "T2")["arcs"] = []
        f_empty_v = tmp_path / "cert_empty_valid_json.json"
        d_empty_v = tmp_path / "out_empty_valid_json"
        d_empty_v.mkdir(parents=True, exist_ok=True)
        f_empty_v.write_text(json.dumps(c_empty_v))
        r_ev = subprocess.run([str(cpp_bin), "--cert", str(f_empty_v), "--out-dir", str(d_empty_v), "--only", "T2"], capture_output=True, text=True, check=False)
        require(r_ev.returncode in (1, 2) and ("ERROR:" in r_ev.stderr or "FAIL" in r_ev.stdout), f"Empty T2 itinerary failed with unexpected status/diag: rc={r_ev.returncode}, err={r_ev.stderr!r}")
        fail_sum = json.loads((d_empty_v / "cpp_summary.json").read_text())
        require(fail_sum.get("_meta", {}).get("all_pass") is False, f"Failed C++ summary _meta.all_pass not False: {fail_sum}")
        record("cpp_failed_empty_itinerary_writes_valid_json")

        # Strict --test-exp CLI rejects malformed / non-finite strings
        for bad_arg in ("nonsense", "1X", "nan", "inf"):
            r_bad_exp = subprocess.run([str(cpp_bin), "--test-exp", bad_arg], capture_output=True, text=True, check=False)
            require(r_bad_exp.returncode in (1, 2) and "ERROR:" in r_bad_exp.stderr, f"--test-exp failed diagnostic check on {bad_arg!r}: rc={r_bad_exp.returncode}, err={r_bad_exp.stderr!r}")
        record("cpp_test_exp_rejects_malformed_inputs")

        # Standalone exclaimed review labels followed by newline/EOF rejected
        for cat_lbl, idx_lbl in (("M", 1), ("B", 77), ("m", 13)):
            sample_ex = f"note {cat_lbl}{idx_lbl}!\n"
            caught_ex = False
            try:
                scan_release_hygiene(sample_ex, "standalone_exclaimed_test")
            except AuditFailure:
                caught_ex = True
            require(caught_ex, f"Hygiene scanner missed standalone exclaimed label {cat_lbl}{idx_lbl}!")
        record("hygiene_catches_standalone_exclaimed_review_label")

        # Complete-cell, unique-row & half-ULP displayed-precision table-mutation negative controls (17 total)
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("0.43720", "0.00001", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t2_nonlead_043720_to_000001", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("[1.31, 3.01]", "[2.00, 2.01]", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t2_taue_131_301_to_200_201", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("23.8 sw/hr", "999.9 sw/hr", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t1a_freq_23_8_to_999_9", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("[1.30, 1.50, 1.70]", "[5.30, 5.50, 5.70]", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t1a_thr_130_to_530", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace(r"3.12\times 10^{-9}", r"9.90\times 10^{-5}", 1), pi_sum), "table_audit_catches_pi_max_312e9_to_990e5", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace("6.22628", "6.11000", 1), pi_sum), "table_audit_catches_pi_max_622628_to_611000", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_master(tex_txt.replace(r"& $\rho \le 0.95699 < 1$", r"& $\rho \le 0.95699 \times 10^{-3} < 1$", 1), cpp_sum, arb_sum), "table_audit_catches_master_rho_sci_suffix_1e_3", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("DB=0.22", "DB=0.99", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_db_022_to_099", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("8 transverse switches", "99 transverse switches", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_8_to_99_switches", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("6545", "9999", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t2_central_6545_to_9999", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("0.003102", "0.000001", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_krawczyk_003102_to_000001", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("`[1.30, 1.50, 1.70]`", "`[1.30, 1.50, 1.70]` `[1.99, 2.99]`", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_extra_conflicting_thresholds", (AuditFailure,))
        m_t1a_m = re.search(r"^(T1A\s*&.*?\\\\)$", tex_txt, re.MULTILINE)
        require(m_t1a_m is not None, "Could not find T1A row for duplicate master test")
        dup_master = tex_txt.replace(
            m_t1a_m.group(1),
            m_t1a_m.group(1) + "\n" + r"T1A & $[1.00000,1.00001]$ & $[1.00000,1.00001]$ & $1.00\times 10^{-1}$ & $[1.0,2.0]$ & $1.00\times 10^{-3}$ & $\rho \le 0.10000$ \\",
            1,
        )
        expect_fail(lambda: check_table_fidelity_tab_master(dup_master, cpp_sum, arb_sum), "table_audit_catches_master_duplicate_conflicting_row", (AuditFailure,))
        m_arc1 = re.search(r"^(1\s*&\s*\$\(1,0,0\.5\)\$.*?\\\\)$", tex_txt, re.MULTILINE)
        require(m_arc1 is not None, "Could not find Arc 1 row for duplicate itinerary test")
        dup_itin = tex_txt.replace(
            m_arc1.group(1),
            m_arc1.group(1) + "\n" + r"1 & $(1,0,0.5)$ & $T_{a,1}=2.0\downarrow$ & $[1.00000,1.00001]$ & $-1.000\times 10^{-2}$ & $1.000\times 10^{-1}$ \\",
            1,
        )
        expect_fail(lambda: check_table_fidelity_tab_itinerary(dup_itin, cpp_sum, base_cert), "table_audit_catches_itinerary_duplicate_conflicting_row", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace("6.22628", "6.22629", 1), pi_sum), "table_audit_catches_pi_622628_to_622629", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace(r"3.12\times 10^{-9}", r"3.14\times 10^{-9}", 1), pi_sum), "table_audit_catches_pi_312e9_to_314e9", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_itinerary(tex_txt.replace("-6.864", "-6.810", 1), cpp_sum, base_cert), "table_audit_catches_itinerary_slope_6864_to_6810", (AuditFailure,))

        # 14. Strict delimited complete-cell and unique-row table mutation controls (11)
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("23.8 sw/hr", "-23.8 sw/hr", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_neg_sw_hr", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("DB=0.22", "DB=0.22e2", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_db_022e2", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("`[604.34255, 604.34280]`", "`[604.34255, 604.34280]`e-3", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_period_e_3_suffix", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("0.95699 < 1", "0.95699 < 1e-3", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_rho_lt_1e_3", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("{0,50,100}", "{0,51,100}", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_stages_0_51_100", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("all 4 Bouligand cones", "all 9 Bouligand cones", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_all_9_cones", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("Exponentially stable asymmetric attractor", "Exponentially unstable asymmetric attractor", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_stable_to_unstable", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("3-level midpoint-reset", "2-level midpoint-reset", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_3lvl_to_2lvl", (AuditFailure,))
        m_r_t1a = re.search(r"^(\|\s*\*\*T1A\*\*.*)$", readme_txt, re.MULTILINE)
        require(m_r_t1a is not None, "Could not find README T1A row")
        dup_unbold_rd = readme_txt.replace(m_r_t1a.group(1), m_r_t1a.group(1) + "\n" + m_r_t1a.group(1).replace("**T1A**", "T1A", 1), 1)
        expect_fail(lambda: check_table_fidelity_readme(dup_unbold_rd, cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_dup_unbold_row", (AuditFailure,))
        dup_textbf_m = tex_txt.replace(m_t1a_m.group(1), m_t1a_m.group(1) + "\n" + m_t1a_m.group(1).replace("T1A", r"\textbf{T1A}", 1), 1)
        expect_fail(lambda: check_table_fidelity_tab_master(dup_textbf_m, cpp_sum, arb_sum), "table_audit_catches_master_dup_textbf_row", (AuditFailure,))
        m_pi_r1 = re.search(r"^(I-only\s*&.*?\\\\)$", tex_txt, re.MULTILINE)
        require(m_pi_r1 is not None, "Could not find tab:pi first row")
        dup_nospace_pi = tex_txt.replace(m_pi_r1.group(1), m_pi_r1.group(1) + "\n" + m_pi_r1.group(1).replace("I-only &", "I-only&", 1), 1)
        expect_fail(lambda: check_table_fidelity_tab_pi(dup_nospace_pi, pi_sum), "table_audit_catches_pi_dup_nospace_row", (AuditFailure,))

        # Exact rational half-ULP regression controls
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("6545", "6547", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t2_central_6547", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_itinerary(tex_txt.replace("-6.864", "-6.865", 1), cpp_sum, base_cert), "table_audit_catches_itinerary_slope_strict_half_ulp", (AuditFailure,))

        # Symlink-first manifest check rejects symlinked listed LICENSE BEFORE reading/hashing
        man_sym_lic = tmp_path / "man_sym_lic"
        man_sym_lic.mkdir()
        (man_sym_lic / "target.txt").write_text("dummy\n")
        (man_sym_lic / "LICENSE").symlink_to("target.txt")
        (man_sym_lic / "MANIFEST.sha256").write_text("malformed_unreadable_if_symlink_first\n")
        caught_sym_first = False
        try:
            verify_manifest_inventory(man_sym_lic)
        except AuditFailure as exc:
            caught_sym_first = ("Unexpected symlink" in str(exc))
        require(caught_sym_first, "verify_manifest_inventory did not reject symlink before reading manifest")
        record("manifest_inventory_rejects_symlink_before_hashing")

        # Genuine 0-theorem runs ("theorems":[] and unmatched --only) write valid JSON with ran=0, all_pass=false
        # in BOTH fresh and pre-populated directories while exiting nonzero
        c_zero = copy.deepcopy(base_cert); c_zero["theorems"] = []
        f_zero = tmp_path / "cert_zero_theorems.json"
        f_zero.write_text(json.dumps(c_zero))
        for tag, prepop, args_extra in (
            ("fresh_empty", False, ["--cert", str(f_zero)]),
            ("prepop_empty", True, ["--cert", str(f_zero)]),
            ("fresh_unmatched", False, ["--cert", str(cert_path), "--only", "NO_SUCH_ID"]),
            ("prepop_unmatched", True, ["--cert", str(cert_path), "--only", "NO_SUCH_ID"]),
        ):
            d_z = tmp_path / f"out_z_{tag}"
            d_z.mkdir(parents=True, exist_ok=True)
            if prepop:
                (d_z / "cpp_summary.json").write_text('{"_meta": {"all_pass": true, "ran": 99}}\n')
            r_z = subprocess.run([str(cpp_bin), *args_extra, "--out-dir", str(d_z)], capture_output=True, text=True, check=False)
            require(r_z.returncode in (1, 2), f"0-theorem case {tag} exited with unexpected status {r_z.returncode}")
            z_sum = json.loads((d_z / "cpp_summary.json").read_text())
            require(z_sum.get("_meta", {}).get("all_pass") is False and z_sum.get("_meta", {}).get("ran") == 0,
                    f"0-theorem case {tag} invalid summary JSON: {z_sum}")
        record("cpp_zero_theorems_fresh_and_prepopulated_valid_json")

        # Strict RFC 8259 JSON number grammar rejects leading '+' and leading zero
        for bad_tag, repl in (("plus", "[+130, 100]"), ("leadzero", "[0130, 100]")):
            bad_num_txt = cert_path.read_text().replace("[130, 100]", repl, 1)
            f_bn = tmp_path / f"cert_bad_num_{bad_tag}.json"
            f_bn.write_text(bad_num_txt)
            r_bn = subprocess.run([str(cpp_bin), "--cert", str(f_bn), "--out-dir", str(out_dup), "--only", "T2"], capture_output=True, text=True, check=False)
            require(r_bn.returncode in (1, 2) and "ERROR:" in r_bn.stderr, f"C++17 parser invalid JSON number check failed on {repl}: rc={r_bn.returncode}, err={r_bn.stderr!r}")
        record("cpp_json_rejects_leading_plus_and_leading_zero")

        # JSON output string escaping handles embedded double-quote (\u0022) cleanly without producing invalid JSON
        q_txt = cert_path.read_text().replace('"guard_name": "u0_off"', '"guard_name": "u0_\\u0022_off"', 1)
        f_q = tmp_path / "cert_quote_guard.json"
        d_q = tmp_path / "out_quote_guard"
        d_q.mkdir(parents=True, exist_ok=True)
        f_q.write_text(q_txt)
        r_q = subprocess.run([str(cpp_bin), "--cert", str(f_q), "--out-dir", str(d_q), "--only", "T1A"], capture_output=True, text=True, check=False)
        require(r_q.returncode == 0, f"Quoted guard_name run failed unexpectedly: {r_q.stderr}")
        q_sum = json.loads((d_q / "cpp_summary.json").read_text())
        require(q_sum["T1A"]["arcs"][0]["name"] == 'u0_"_off', f"Escaped guard_name mismatch: {q_sum['T1A']['arcs'][0]['name']!r}")
        record("cpp_json_escapes_quote_in_guard_name_valid_output")

        # Explicit duplicate theorem-ID and reserved '_meta' rejection in BOTH C++17 and Arb
        c_dup_th = copy.deepcopy(base_cert)
        c_dup_th["theorems"].append(copy.deepcopy(get_th(base_cert, "T2")))
        f_dup_th = tmp_path / "cert_dup_tid.json"
        f_dup_th.write_text(json.dumps(c_dup_th))
        r_dth = subprocess.run([str(cpp_bin), "--cert", str(f_dup_th), "--out-dir", str(out_dup), "--only", "T2"], capture_output=True, text=True, check=False)
        require(r_dth.returncode in (1, 2) and "duplicate theorem id" in r_dth.stderr, f"C++ failed duplicate theorem id rejection: rc={r_dth.returncode}, err={r_dth.stderr!r}")
        caught_arb_dup = False
        try:
            arb_mod.load_cert_theorems_arb(f_dup_th)
        except arb_mod.VerificationError:
            caught_arb_dup = True
        require(caught_arb_dup, "Arb load_cert_theorems_arb accepted duplicate theorem id")
        c_meta_th = copy.deepcopy(base_cert); c_meta_th["theorems"][0]["id"] = "_meta"
        f_meta_th = tmp_path / "cert_meta_tid.json"
        f_meta_th.write_text(json.dumps(c_meta_th))
        r_mth = subprocess.run([str(cpp_bin), "--cert", str(f_meta_th), "--out-dir", str(out_dup)], capture_output=True, text=True, check=False)
        require(r_mth.returncode in (1, 2) and "_meta" in r_mth.stderr, f"C++ failed reserved _meta id rejection: rc={r_mth.returncode}, err={r_mth.stderr!r}")
        caught_arb_meta = False
        try:
            arb_mod.load_cert_theorems_arb(f_meta_th)
        except arb_mod.VerificationError:
            caught_arb_meta = True
        require(caught_arb_meta, "Arb load_cert_theorems_arb accepted reserved _meta theorem id")
        record("cpp_and_arb_reject_duplicate_theorem_id_and_meta")

        # Subnormal-safe directed binary64 conversion for Arb & mpmath.iv
        a_sub1 = arb_mod.arb(1) / arb_mod.arb(2**1075)
        a_sub2 = arb_mod.arb(3) / arb_mod.arb(2**1075)
        require(arb_mod.arb_lo_f(a_sub1) == 0.0 and arb_mod.arb_hi_f(a_sub1) == 2.0**-1074, "Arb subnormal 2^-1075 directed f64 failed")
        require(arb_mod.arb_lo_f(a_sub2) == 2.0**-1074 and arb_mod.arb_hi_f(a_sub2) == 2.0**-1073, "Arb subnormal 3*2^-1075 directed f64 failed")
        mp_sub1 = arb_mod.arb_to_mp_iv(a_sub1)
        mp_sub2 = arb_mod.arb_to_mp_iv(a_sub2)
        require(arb_mod.mp_lo_f(mp_sub1) == 0.0 and arb_mod.mp_hi_f(mp_sub1) == 2.0**-1074, "mpmath.iv subnormal 2^-1075 directed f64 failed")
        require(arb_mod.mp_lo_f(mp_sub2) == 2.0**-1074 and arb_mod.mp_hi_f(mp_sub2) == 2.0**-1073, "mpmath.iv subnormal 3*2^-1075 directed f64 failed")
        record("arb_and_mp_subnormal_directed_f64_conversion_verified")

        # Scientific formatting exact exponent tightness at 0 fractional digits
        r_sci0 = subprocess.run([str(cpp_bin), "--test-sci", "99.99999999999999", "0"], capture_output=True, text=True, check=False)
        require(r_sci0.returncode == 0 and r_sci0.stdout.strip() == "9e+01 1e+02",
                f"C++17 --test-sci 99.99999999999999 0 failed: {r_sci0.stdout!r}")
        require(arb_mod.fmt_floor_sci(99.99999999999999, 0) == "9e+01" and arb_mod.fmt_ceil_sci(99.99999999999999, 0) == "1e+02",
                "Arb fmt_floor_sci/fmt_ceil_sci 99.99999999999999 0 failed")
        record("cpp_and_arb_sci_zero_digits_99_9999_tight")

        # 15. Embedded-NUL ID rejection, RFC 8259 whitespace, subnormal CLI helpers, strict hex manifest
        #     digests, unreadable-dir/symlink-root rejection, complete table/header/unit binding,
        #     displayed inequality chains, grammatical commas, exact offsets & complete axiom stream (16)

        # Embedded decoded NUL bytes in theorem IDs (_meta\u0000test, q\u0000a + q\u0000b, \u0000x) rejected
        for nul_tag, mut_tids in (
            ("meta_nul", ["_meta\\u0000test"]),
            ("dup_nul", ["q\\u0000a", "q\\u0000b"]),
            ("lead_nul", ["\\u0000x"]),
        ):
            t2_only = copy.deepcopy(base_cert)
            t2_obj = copy.deepcopy(get_th(base_cert, "T2"))
            t2_only["theorems"] = []
            for k_i, raw_esc in enumerate(mut_tids):
                o = copy.deepcopy(t2_obj)
                o["id"] = f"PLACEHOLDER_{k_i}"
                t2_only["theorems"].append(o)
            txt_nul = json.dumps(t2_only)
            for k_i, raw_esc in enumerate(mut_tids):
                txt_nul = txt_nul.replace(f'"PLACEHOLDER_{k_i}"', f'"{raw_esc}"', 1)
            f_nul = tmp_path / f"cert_nul_{nul_tag}.json"
            d_nul = tmp_path / f"out_nul_{nul_tag}"
            d_nul.mkdir(parents=True, exist_ok=True)
            f_nul.write_text(txt_nul)
            r_nul = subprocess.run([str(cpp_bin), "--cert", str(f_nul), "--out-dir", str(d_nul)], capture_output=True, text=True, check=False)
            require(r_nul.returncode in (1, 2) and "NUL" in r_nul.stderr,
                    f"C++17 failed to reject NUL theorem id {nul_tag}: rc={r_nul.returncode}, stderr={r_nul.stderr!r}")
            caught_arb_nul = False
            try:
                arb_mod.load_cert_theorems_arb(f_nul)
            except arb_mod.VerificationError:
                caught_arb_nul = True
            require(caught_arb_nul, f"Arb failed to reject NUL theorem id {nul_tag}")
        record("cpp_rejects_nul_truncated_meta_and_dup_ids")

        # Non-RFC-8259 whitespace bytes (\v = 0x0b, \f = 0x0c) rejected
        raw_cert_txt = cert_path.read_text()
        for ws_tag, ws_ch in (("vt", "\x0b"), ("ff", "\x0c")):
            f_ws = tmp_path / f"cert_ws_{ws_tag}.json"
            f_ws.write_text(ws_ch + raw_cert_txt)
            r_ws = subprocess.run([str(cpp_bin), "--cert", str(f_ws), "--out-dir", str(out_dup), "--only", "T2"], capture_output=True, text=True, check=False)
            require(r_ws.returncode in (1, 2) and "ERROR:" in r_ws.stderr, f"C++17 non-JSON whitespace check failed on {ws_tag}: rc={r_ws.returncode}, err={r_ws.stderr!r}")
        record("cpp_json_rejects_rfc8259_non_ws_vt_and_ff")

        # Finite subnormal 5e-324 accepted by --test-exp/--test-fmt/--test-sci while overflow 1e400 rejected
        for flag, extra in (("--test-exp", []), ("--test-fmt", ["6"]), ("--test-sci", ["2"])):
            r_sub = subprocess.run([str(cpp_bin), flag, "5e-324", *extra], capture_output=True, text=True, check=False)
            require(r_sub.returncode == 0, f"C++17 {flag} rejected valid finite subnormal 5e-324: {r_sub.stderr!r}")
            r_ovf = subprocess.run([str(cpp_bin), flag, "1e400", *extra], capture_output=True, text=True, check=False)
            require(r_ovf.returncode in (1, 2) and "ERROR:" in r_ovf.stderr, f"C++17 {flag} overflow check failed: rc={r_ovf.returncode}, err={r_ovf.stderr!r}")
        record("cpp_test_helpers_accept_subnormal_5e_324")

        # Manifest strict lowercase 64-hex digest rejects '#' comment-prefixed & non-hex 64-char digests
        for m_tag, bad_digest in (("comment_hash", "#" + "0" * 63), ("nonhex", "g" * 64), ("upperhex", "A" * 64)):
            man_h = tmp_path / f"man_{m_tag}"
            man_h.mkdir()
            (man_h / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
            (man_h / "MANIFEST.sha256").write_text(f"{bad_digest}  LICENSE\n")
            caught_mh = False
            try:
                verify_manifest_inventory(man_h, verify_hashes=True)
            except AuditFailure:
                caught_mh = True
            require(caught_mh, f"verify_manifest_inventory failed to reject malformed digest {m_tag}")
        record("manifest_inventory_rejects_comment_and_nonhex_digests")

        # Unreadable directory containing unlisted file AND symlinked root alias both rejected
        man_unr = tmp_path / "man_unreadable"
        man_unr.mkdir()
        (man_unr / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
        (man_unr / "MANIFEST.sha256").write_text(f"{sha256_file(man_unr / 'LICENSE')}  LICENSE\n")
        secret_dir = man_unr / "locked"
        secret_dir.mkdir()
        (secret_dir / "hidden.txt").write_text("unlisted\n")
        os.chmod(secret_dir, 0o000)
        try:
            caught_unr = False
            try:
                verify_manifest_inventory(man_unr, verify_hashes=True)
            except AuditFailure:
                caught_unr = True
            require(caught_unr, "verify_manifest_inventory silently skipped unreadable directory")
        finally:
            os.chmod(secret_dir, 0o755)
        sym_root = tmp_path / "sym_root_alias"
        sym_root.symlink_to(root)
        caught_sr = False
        try:
            verify_manifest_inventory(sym_root, verify_hashes=True)
        except AuditFailure:
            caught_sr = True
        require(caught_sr, "verify_manifest_inventory failed to reject symlinked root alias")
        record("manifest_inventory_rejects_unreadable_dir_and_symlink_root")

        # Complete Markdown/LaTeX tabular, header/unit, and ordered subheader mutation controls
        m_r_t3c2 = re.search(r"^(\|\s*\*\*T3C-2\*\*.*)$", readme_txt, re.MULTILINE)
        require(m_r_t3c2 is not None, "Could not locate README T3C-2 row")
        pipeless_8th = readme_txt.replace(
            m_r_t3c2.group(1),
            m_r_t3c2.group(1) + "\nT2 | 3-level & 2-level `[1.30, 1.70]` | `[1.0, 2.0]` | `[1.0, 2.0]` | `[1.0, 2.0]` (`0.0 sw/hr`) | fake",
            1,
        )
        expect_fail(lambda: check_table_fidelity_readme(pipeless_8th, cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_8th_pipeless_row", (AuditFailure,))

        m_hdr_master = re.search(r"^(Thm & Whole-Box \$T\^\*\$ \[s\].*\\\\)$", tex_txt, re.MULTILINE)
        require(m_hdr_master is not None, "Could not locate tab:master header")
        extra_before_mid = tex_txt.replace(
            m_hdr_master.group(1),
            m_hdr_master.group(1) + "\n" + r"T2 & $[0.0,0.0]$ & $[0.0,0.0]$ & $0.0\times 10^{0}$ & $[0.0,0.0]$ & $0.0\times 10^{0}$ & $\lambda_1 \in [0.0,0.0]$ \\",
            1,
        )
        expect_fail(lambda: check_table_fidelity_tab_master(extra_before_mid, cpp_sum, arb_sum), "table_audit_catches_master_extra_row_before_midrule", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_master(tex_txt.replace("Global $P(t)$ [bar]", "Global $P(t)$ [MPa]", 1), cpp_sum, arb_sum), "table_audit_catches_master_bar_to_mpa", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_itinerary(tex_txt.replace("8 switches/cycle", "81 switches/cycle", 1), cpp_sum, base_cert), "table_audit_catches_itinerary_8_to_81_switches", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace(r"$60\,\mathrm{s}$ Rack Clock", r"$30\,\mathrm{s}$ Rack Clock", 1), pi_sum), "table_audit_catches_pi_60s_to_30s_rack_clock", (AuditFailure,))

        # Complete displayed inequality chain negative controls
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("`[1.34678, 1.56958]`", "`[1.20000, 1.80000]`", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t2_displayed_false_subset", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_readme(readme_txt.replace("`[1.26176, 1.46517]`", "`[1.20000, 1.46517]`", 1), cpp_sum, arb_sum, base_cert), "table_audit_catches_readme_t3b_displayed_false_gt", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_master(tex_txt.replace(r"5.75\times 10^{-3}", r"5.75\times 10^{3}", 1), cpp_sum, arb_sum), "table_audit_catches_tex_t3c2_displayed_incl_ge_1", (AuditFailure,))

        # Grammatical thousands-comma and exact prescribed offset controls
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace("$39.6$", "$3,9.6$", 1), pi_sum), "table_audit_catches_pi_malformed_comma_3_9_6", (AuditFailure,))
        expect_fail(lambda: check_table_fidelity_tab_pi(tex_txt.replace("$10^{-4}$", "$0.0001000000009$", 1), pi_sum), "table_audit_catches_pi_inexact_offset_1e_4_plus_9e_13", (AuditFailure,))

        # Complete Lean axiom stream rejects extra 15th theorem AND duplicate no-axiom report
        extra_15 = "\n".join(ax_lines[:-1] + ["'SupermarketRefrigCert.extra_15th' depends on axioms: [propext]", ax_lines[-1]]) + "\n"
        dup_noax = "\n".join(ax_lines[:-1] + ["'SupermarketRefrigCert.krawczyk_existence_uniqueness' does not depend on any axioms", ax_lines[-1]]) + "\n"
        caught_15 = False
        try:
            parse_lean_axioms_strict(extra_15, expected_thms)
        except AuditFailure:
            caught_15 = True
        caught_na = False
        try:
            parse_lean_axioms_strict(dup_noax, expected_thms)
        except AuditFailure:
            caught_na = True
        require(caught_15 and caught_na, "parse_lean_axioms_strict missed 15th theorem or no-axiom duplicate")
        record("lean_axioms_rejects_extra_15th_and_no_axiom_dup")

        # 16. Anchored 4-cone/deriv displays, single-line tabular uniqueness, CommonMark heading rule,
        #     strict LF-only manifest + trailing-dot symlink check, strict axiom grammar, explicit
        #     powers-of-ten math cells, and positive direct 4-arc T2 containment replay (9)
        expect_fail(
            lambda: check_table_fidelity_tab_master(tex_txt.replace(r"0.90542 < 1.", r"0.90542 < 0.", 1), cpp_sum, arb_sum),
            "table_audit_catches_t3c2_4cone_lt_0", (AuditFailure,),
        )
        expect_fail(
            lambda: check_table_fidelity_tab_master(
                tex_txt.replace(r"3.11\times 10^{-3}$)", r"3.11\times 10^{-3} \times 10^{-2}$)", 1),
                cpp_sum, arb_sum,
            ),
            "table_audit_catches_t3c2_deriv_extra_10_m2", (AuditFailure,),
        )
        inline_tab = r"\par\begin{tabular}{ll}T2 & Stable\end{tabular}"
        for lbl_t, fn_t in (
            ("tab:master", lambda t: check_table_fidelity_tab_master(t, cpp_sum, arb_sum)),
            ("tab:itinerary", lambda t: check_table_fidelity_tab_itinerary(t, cpp_sum, base_cert)),
            ("tab:pi", lambda t: check_table_fidelity_tab_pi(t, pi_sum)),
        ):
            m_env_t = next(m for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", tex_txt, re.DOTALL) if f"\\label{{{lbl_t}}}" in m.group(0))
            mut_t = tex_txt[: m_env_t.end() - len(r"\end{table}")] + "\n" + inline_tab + "\n" + r"\end{table}" + tex_txt[m_env_t.end():]
            caught_it = False
            try:
                fn_t(mut_t)
            except AuditFailure:
                caught_it = True
            require(caught_it, f"Failed to catch inline extra tabular injected into {lbl_t}")
        record("table_audit_catches_extra_inline_tabular_all_3_tables")

        hash_8th = readme_txt.replace(
            m_r_t3c2.group(1),
            m_r_t3c2.group(1) + "\n#T2 | 2-level | 1 | 2 | 3 | Stable",
            1,
        )
        expect_fail(
            lambda: check_table_fidelity_readme(hash_8th, cpp_sum, arb_sum, base_cert),
            "table_audit_catches_readme_hash_prefixed_8th_row", (AuditFailure,),
        )

        # Tab-only line and Unicode U+2028 line separator rejected in MANIFEST.sha256
        for mf_tag, bad_bytes in (
            ("tab_only", f"{sha256_file(root / 'LICENSE')}  LICENSE\n\t\n".encode("utf-8")),
            ("u2028", f"{sha256_file(root / 'LICENSE')}  LICENSE\u2028".encode("utf-8")),
        ):
            man_bad = tmp_path / f"man_lf_{mf_tag}"
            man_bad.mkdir()
            (man_bad / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
            (man_bad / "MANIFEST.sha256").write_bytes(bad_bytes)
            caught_mf = False
            try:
                verify_manifest_inventory(man_bad, verify_hashes=True, run_shasum=True)
            except AuditFailure:
                caught_mf = True
            require(caught_mf, f"verify_manifest_inventory failed to reject {mf_tag} manifest")
        record("manifest_inventory_rejects_tab_only_and_u2028_lines")

        # Symlinked-root invocation through trailing '/.' (bash alias/./verify_all.sh) rejected
        r_tdot = subprocess.run(
            ["bash", f"{sym_root}/./verify_all.sh"],
            capture_output=True, text=True, check=False,
        )
        require(r_tdot.returncode in (1, 2) and "sym_root_alias" in r_tdot.stderr, f"verify_all.sh trailing-dot symlink rejection missed sym_root_alias: rc={r_tdot.returncode}, err={r_tdot.stderr!r}")
        caught_tdot_py = False
        try:
            verify_manifest_inventory(f"{sym_root}/.", verify_hashes=True, run_shasum=True)
        except AuditFailure:
            caught_tdot_py = True
        require(caught_tdot_py, "verify_manifest_inventory unexpectedly accepted sym_root/.")
        record("verify_all_rejects_symlink_root_trailing_dot_alias")

        # Empty axiom field (propext,,propext) and duplicate allowed axiom (propext, propext) rejected
        for ax_tag, bad_ax_str in (
            ("empty_field", "propext,,propext"),
            ("dup_allowed", "propext, propext, Classical.choice, Quot.sound"),
        ):
            bad_ax_txt = ax_log.replace("propext, Classical.choice, Quot.sound", bad_ax_str, 1)
            caught_axf = False
            try:
                parse_lean_axioms_strict(bad_ax_txt, expected_thms)
            except AuditFailure:
                caught_axf = True
            require(caught_axf, f"parse_lean_axioms_strict failed to reject {ax_tag}")
        record("lean_axioms_rejects_empty_and_duplicate_axiom_fields")

        # Programming scientific notation (3.02e-9) rejected in manuscript math cell
        expect_fail(
            lambda: check_table_fidelity_tab_pi(tex_txt.replace(r"3.02\times 10^{-9}", "3.02e-9", 1), pi_sum),
            "table_audit_catches_pi_programming_sci_3_02e_9", (AuditFailure,),
        )

        # Positive direct 4-arc ordinary-closure T2 reconstruction contained inside doubled half-return enclosure
        t2_4arcs = copy.deepcopy(t2_a) + [swap_arc_dict(x) for x in t2_a]
        c_t2_4 = copy.deepcopy(base_cert)
        th_t2_4 = get_th(c_t2_4, "T2")
        th_t2_4["arcs"] = t2_4arcs
        th_t2_4["swap_at_end"] = False
        th_t2_4["period_mult"] = 1
        f_t2_4 = tmp_path / "cert_t2_direct_4arc.json"
        d_t2_4 = tmp_path / "out_t2_direct_4arc"
        d_t2_4.mkdir(parents=True, exist_ok=True)
        f_t2_4.write_text(json.dumps(c_t2_4))
        # Temporarily bypass the T2 swap_at_end==true ID-specific guard by naming the direct check ID "T2_DIRECT_4ARC"
        th_t2_4["id"] = "T2_DIRECT_4ARC"
        f_t2_4.write_text(json.dumps(c_t2_4))
        r_t2_4 = subprocess.run([str(cpp_bin), "--cert", str(f_t2_4), "--out-dir", str(d_t2_4), "--only", "T2_DIRECT_4ARC"], capture_output=True, text=True, check=False)
        require(r_t2_4.returncode == 0, f"Direct 4-arc ordinary-closure T2 replay failed: {r_t2_4.stderr!r}")
        s_t2_4 = json.loads((d_t2_4 / "cpp_summary.json").read_text())["T2_DIRECT_4ARC"]
        require(s_t2_4["pass"] is True, "Direct 4-arc T2 pass flag not True")
        t4_lo_q, t4_hi_q = _frac_f(s_t2_4["T_lo"]), _frac_f(s_t2_4["T_hi"])
        t2_lo_q, t2_hi_q = _frac_f(cpp_sum["T2"]["T_lo"]), _frac_f(cpp_sum["T2"]["T_hi"])
        require(
            t2_lo_q <= t4_lo_q <= t4_hi_q <= t2_hi_q
            and Fraction("610.66783") <= t4_lo_q and t4_hi_q <= Fraction("610.66804"),
            f"Direct 4-arc T2 period [{s_t2_4['T_lo']}, {s_t2_4['T_hi']}] not contained in doubled half-return [{cpp_sum['T2']['T_lo']}, {cpp_sum['T2']['T_hi']}]",
        )
        # Also bind README.md against the live direct 4-arc T2 replay and PI summary!
        check_table_fidelity_readme(readme_txt, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4)
        record("cpp_t2_direct_4arc_ordinary_closure_contained_in_doubled_half")

        # Commented correct displays above false active displays MUST be rejected (LaTeX comments stripped + theorem-scoped)
        t3c2_commented_4cone = tex_txt.replace(
            r"\|J_{\mathrm{swap,flip}}\|_P \le 0.90542 < 1.",
            r"\|J_{\mathrm{swap,flip}}\|_P \le 0.90542 < 0.",
            1,
        ).replace(
            r"\[" + "\n" + r"\|J_{\mathrm{same,stay}}\|_P \le 0.87595,\quad",
            "% \\[ \\|J_{\\mathrm{same,stay}}\\|_P \\le 0.87595, \\quad \\|J_{\\mathrm{same,flip}}\\|_P \\le 0.91289, \\quad \\|J_{\\mathrm{swap,stay}}\\|_P \\le 0.87352, \\quad \\|J_{\\mathrm{swap,flip}}\\|_P \\le 0.90542 < 1. \\]\n"
            + r"\[" + "\n" + r"\|J_{\mathrm{same,stay}}\|_P \le 0.87595,\quad",
            1,
        )
        require(r"0.90542 < 0." in t3c2_commented_4cone and "% \\[" in t3c2_commented_4cone, "commented 4-cone mutation was vacuous")
        expect_fail(
            lambda: check_table_fidelity_tab_master(t3c2_commented_4cone, cpp_sum, arb_sum),
            "table_audit_catches_commented_4cone_above_false_lt_0", (AuditFailure,), expected_diag="tex.t3c2_4cone_display",
        )
        t3c2_commented_deriv = tex_txt.replace(
            r"4D Krawczyk derivative contraction ($\|I - A(I-J_4)\|_w \le 3.11\times 10^{-3}$)",
            "% 4D Krawczyk derivative contraction ($\\|I - A(I-J_4)\\|_w \\le 3.11\\times 10^{-3}$)\n"
            + r"4D Krawczyk derivative contraction ($\|I - A(I-J_4)\|_w \le 3.11\times 10^{-3} 10^{-2}$)",
            1,
        )
        expect_fail(
            lambda: check_table_fidelity_tab_master(t3c2_commented_deriv, cpp_sum, arb_sum),
            "table_audit_catches_commented_deriv_above_extra_10_m2", (AuditFailure,), expected_diag="tex.t3c2_deriv",
        )

        # Unauthorized intercolumn injection into tabular colspec (@{\hspace{3pt}$-$}) rejected
        colspec_minus = tex_txt.replace(
            r"\begin{tabular}{@{}lllllll@{}}",
            r"\begin{tabular}{@{}lllll@{\hspace{3pt}$-$}ll@{}}",
            1,
        )
        expect_fail(
            lambda: check_table_fidelity_tab_master(colspec_minus, cpp_sum, arb_sum),
            "table_audit_catches_master_colspec_minus_injection", (AuditFailure,), expected_diag="unauthorized tabular column spec",
        )

        # Non-breaking space + '# T2 | ...' after row 7 in README.md MUST NOT terminate GFM table and MUST be rejected
        nbsp_hash_8th = readme_txt.replace(
            "0.91289 < 1$) |\n",
            "0.91289 < 1$) |\n\u00a0# T2 | 2-level | 1 | 2 | 3 | Stable\n",
            1,
        )
        expect_fail(
            lambda: check_table_fidelity_readme(nbsp_hash_8th, cpp_sum, arb_sum, base_cert),
            "table_audit_catches_readme_nbsp_hash_8th_row", (AuditFailure,), expected_diag="expected exactly 7 data rows",
        )

        # Duplicate conflicting T2 row in tab:centers rejected before replay
        dup_center_t2 = tex_txt.replace(
            r"T2 & $1.3471271048$ & $2.2471413548$ & $1.8465547209$ & $0$ \\",
            r"T2 & $1.3471271048$ & $2.2471413548$ & $1.8465547209$ & $0$ \\" + "\n"
            + r"T2 & $1.9471271048$ & $2.2471413548$ & $1.8465547209$ & $0$ \\",
            1,
        )
        expect_fail(
            lambda: parse_literal_centers_from_tex(dup_center_t2),
            "table_audit_catches_centers_duplicate_t2_row", (AuditFailure,), expected_diag="tab:centers",
        )

        # Reordered MANIFEST.sha256 (all file hashes still valid) caught by raw manifest SHA-256 equality check
        man_ord = tmp_path / "man_reordered"
        man_ord.mkdir()
        (man_ord / "LICENSE").write_bytes((root / "LICENSE").read_bytes())
        (man_ord / "CITATION.cff").write_bytes((root / "CITATION.cff").read_bytes())
        ln_a = f"{sha256_file(root / 'CITATION.cff')}  CITATION.cff"
        ln_b = f"{sha256_file(root / 'LICENSE')}  LICENSE"
        (man_ord / "MANIFEST.sha256").write_text(f"{ln_a}\n{ln_b}\n")
        init_man_sha = sha256_file(man_ord / "MANIFEST.sha256")
        verify_manifest_inventory(man_ord, verify_hashes=True, run_shasum=True, expected_manifest_sha256=init_man_sha)
        (man_ord / "MANIFEST.sha256").write_text(f"{ln_b}\n{ln_a}\n")
        expect_fail(
            lambda: verify_manifest_inventory(man_ord, verify_hashes=True, run_shasum=True, expected_manifest_sha256=init_man_sha),
            "manifest_inventory_rejects_reordered_manifest_digest", (AuditFailure,), expected_diag="MANIFEST.sha256 raw digest changed",
        )

        # Verify expect_fail itself does NOT accept an unrelated generic RuntimeError
        unrelated_escaped = False
        try:
            expect_fail(lambda: (_ for _ in ()).throw(RuntimeError("unrelated runtime bug")), "expect_fail_rejects_unrelated_runtime_error", (AuditFailure,))
        except RuntimeError as r_exc:
            unrelated_escaped = ("unrelated runtime bug" in str(r_exc))
        require(unrelated_escaped, "expect_fail unexpectedly swallowed an unrelated RuntimeError")
        record("expect_fail_rejects_unrelated_runtime_error")

        # Symlinked root with trailing '/lean/..' rejected by both verify_all.sh and verify_manifest_inventory;
        # real non-symlink root with '/.' accepted (confirming no false rejection of OS /tmp or /var symlinks)
        r_dd = subprocess.run(
            ["bash", f"{sym_root}/lean/../verify_all.sh"],
            capture_output=True, text=True, check=False,
        )
        require(
            r_dd.returncode in (1, 2) and "sym_root_alias" in r_dd.stderr,
            f"verify_all.sh failed to reject sym_root/lean/../verify_all.sh: rc={r_dd.returncode}, err={r_dd.stderr!r}",
        )
        caught_dd_py = False
        try:
            verify_manifest_inventory(f"{sym_root}/lean/..", verify_hashes=True, run_shasum=True)
        except AuditFailure as dd_exc:
            caught_dd_py = ("sym_root_alias" in str(dd_exc))
        require(caught_dd_py, "verify_manifest_inventory failed to reject sym_root/lean/..")
        # Positive check: real directory accessed via '/.' passes without false ancestor symlink rejection
        verify_manifest_inventory(f"{man_ord}/.", verify_hashes=True, run_shasum=True)
        record("verify_all_rejects_symlink_root_dotdot_alias")

        # Section 18 controls:
        # 18a. Symlink directory followed by '..' (both same-parent sym_dir/../man_ord AND cross-tree sym_to_sub/../verify_all.sh)
        real_sub_dir = tmp_path / "real_sub_dir"
        real_sub_dir.mkdir()
        sym_dir = tmp_path / "sym_dir_dotdot"
        sym_dir.symlink_to(real_sub_dir)
        expect_fail(
            lambda: verify_manifest_inventory(f"{sym_dir}/../man_reordered", verify_hashes=True, run_shasum=True),
            "verify_all_rejects_symlink_dir_dotdot_other_dir",
            (AuditFailure,),
            expected_diag="sym_dir_dotdot",
        )
        sym_to_sub = tmp_path / "sym_to_lean_sub"
        sym_to_sub.symlink_to(root / "lean")
        r_sym_dd = subprocess.run(
            ["bash", f"{sym_to_sub}/../verify_all.sh"],
            capture_output=True, text=True, check=False,
        )
        require(
            r_sym_dd.returncode in (1, 2) and "sym_to_lean_sub" in r_sym_dd.stderr,
            f"verify_all.sh failed to reject sym_to_lean_sub/../verify_all.sh: rc={r_sym_dd.returncode}, err={r_sym_dd.stderr!r}",
        )
        caught_sym_sub = False
        try:
            verify_manifest_inventory(f"{sym_to_sub}/..", verify_hashes=True, run_shasum=True)
        except AuditFailure as s_exc:
            caught_sym_sub = ("sym_to_lean_sub" in str(s_exc))
        require(caught_sym_sub, "verify_manifest_inventory failed to reject sym_to_lean_sub/..")
        # Exact two-directory symlink+dotdot divergence fixture (jump -> h/leaf, clean bundle vs tampered h/bundle)
        m1_dir = tmp_path / "m1_diverge"
        (m1_dir / "h" / "leaf").mkdir(parents=True)
        shutil.copytree(man_ord, m1_dir / "bundle")
        shutil.copytree(man_ord, m1_dir / "h" / "bundle")
        (m1_dir / "h" / "bundle" / "LICENSE").write_text("TAMPERED LICENSE\n")
        (m1_dir / "jump").symlink_to(m1_dir / "h" / "leaf")
        caught_div_py = False
        try:
            verify_manifest_inventory(f"{m1_dir}/jump/../bundle", verify_hashes=True, run_shasum=True)
        except AuditFailure as d_exc:
            caught_div_py = ("jump" in str(d_exc))
        require(caught_div_py, "verify_manifest_inventory failed to reject divergent jump/../bundle")
        shutil.copy2(root / "verify_all.sh", m1_dir / "bundle" / "verify_all.sh")
        shutil.copy2(root / "verify_all.sh", m1_dir / "h" / "bundle" / "verify_all.sh")
        r_div_sh = subprocess.run(
            ["bash", f"{m1_dir}/jump/../bundle/verify_all.sh"],
            capture_output=True, text=True, check=False,
        )
        require(
            r_div_sh.returncode in (1, 2) and "jump" in r_div_sh.stderr,
            f"verify_all.sh failed to reject divergent jump/../bundle/verify_all.sh: rc={r_div_sh.returncode}, err={r_div_sh.stderr!r}",
        )

        # 18b. README GFM HTML comment hiding (hidden real table + fake visible table, AND unexpected comment around valid table)
        tbl_hdr = "| Theorem | Rack Controller Law | Whole-Box Period $T^*$ [s] | Rigorous Global $P(t)$ [bar] | Rigorous Avg. Power $\\bar{W}$ [W] | Certified Dynamical Verdict |"
        tbl_pos = readme_txt.find(tbl_hdr)
        tbl_end_pos = readme_txt.find("\n\n### Prominent Scope Boundary", tbl_pos)
        require(tbl_pos != -1 and tbl_end_pos != -1, "Could not locate README main table block for HTML comment test")
        real_tbl_block = readme_txt[tbl_pos:tbl_end_pos]
        fake_tbl_block = real_tbl_block.replace("0.95699", "0.11000", 1)
        hidden_real_fake_vis = (
            readme_txt[:tbl_pos]
            + "<!--\n" + real_tbl_block + "\n-->\n"
            + fake_tbl_block
            + readme_txt[tbl_end_pos:]
        )
        caught_hc_1 = False
        try:
            check_table_fidelity_readme(hidden_real_fake_vis, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4)
        except AuditFailure as hc_exc:
            caught_hc_1 = ("0.11000" in str(hc_exc) or "inward" in str(hc_exc) or "T1A" in str(hc_exc))
        require(caught_hc_1, "README binder failed to strip hidden real table and catch fake visible table")
        benign_comment_near_tbl = readme_txt[:tbl_pos] + "<!-- hidden note -->\n" + readme_txt[tbl_pos:]
        expect_fail(
            lambda: check_table_fidelity_readme(benign_comment_near_tbl, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4),
            "table_audit_catches_readme_html_comment_hiding",
            (AuditFailure,),
            expected_diag="HTML comment",
        )
        unclosed_comment_rd = readme_txt[:tbl_pos] + "<!-- unclosed\n" + readme_txt[tbl_pos:]
        caught_hc_u = False
        try:
            check_table_fidelity_readme(unclosed_comment_rd, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4)
        except AuditFailure:
            caught_hc_u = True
        require(caught_hc_u, "README binder accepted unclosed HTML comment")
        # Hidden real table + visible fake table with extra space before Theorem, 4-space indented real header, and fenced code block
        fake_sp_tbl = fake_tbl_block.replace("| Theorem |", "|  Theorem |", 1)
        for bad_md_tag, bad_md in (
            ("comment_plus_spaced_fake", readme_txt[:tbl_pos] + "<!--\n" + real_tbl_block + "\n-->\n\n" + fake_sp_tbl + readme_txt[tbl_end_pos:]),
            ("indented_4sp_header", readme_txt[:tbl_pos] + "    " + real_tbl_block + readme_txt[tbl_end_pos:]),
            ("fenced_real_plus_fake", readme_txt[:tbl_pos] + "```markdown\n" + real_tbl_block + "\n```\n\n" + fake_sp_tbl + readme_txt[tbl_end_pos:]),
            ("duplicate_spaced_table", readme_txt[:tbl_end_pos] + "\n\n" + fake_sp_tbl + readme_txt[tbl_end_pos:]),
            ("raw_html_table_tag", readme_txt[:tbl_end_pos] + "\n<table><tr><td>fake</td></tr></table>" + readme_txt[tbl_end_pos:]),
        ):
            caught_md = False
            try:
                check_table_fidelity_readme(bad_md, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4)
            except AuditFailure:
                caught_md = True
            require(caught_md, f"README binder failed to reject GFM attack {bad_md_tag}")

        # 18c. LaTeX macro redefinitions (\let, \def, \gdef, \edef, \xdef, \renewcommand, \DeclareRobustCommand) rejected
        for macro_tag, macro_inj in (
            ("let_le_ge", r"\let\le\ge"),
            ("def_le", r"\def\le{\ge}"),
            ("gdef_le", r"\gdef\le{\ge}"),
            ("edef_le", r"\edef\le{\ge}"),
            ("xdef_le", r"\xdef\le{\ge}"),
            ("renewcommand_wbar", r"\renewcommand{\Wbar}{0}"),
            ("declare_robust", r"\DeclareRobustCommand{\le}{\ge}"),
            ("futurelet", r"\futurelet\le\ge"),
            ("phantom_hide", r"\phantom{x}"),
        ):
            mut_tex = tex_txt.replace(r"\begin{document}", macro_inj + "\n" + r"\begin{document}", 1)
            caught_m = False
            try:
                check_table_fidelity_tab_master(mut_tex, cpp_sum, arb_sum)
            except AuditFailure as m_exc:
                caught_m = ("forbidden LaTeX macro" in str(m_exc))
            require(caught_m, f"TeX auditor failed to reject macro redefinition {macro_tag}")
        # Exact tabcolsep dimension-injection attack: {3.2pt} -> {3.2pt\let\le\ge}
        tabcol_let_tex = tex_txt.replace(r"\setlength{\tabcolsep}{3.2pt}", r"\setlength{\tabcolsep}{3.2pt\let\le\ge}", 1)
        require(tabcol_let_tex != tex_txt, "Vacuous tabcolsep mutation")
        caught_tc = False
        try:
            check_table_fidelity_tab_master(tabcol_let_tex, cpp_sum, arb_sum)
        except AuditFailure:
            caught_tc = True
        require(caught_tc, r"TeX auditor failed to reject \let\le\ge injected inside \setlength{\tabcolsep}")
        # Exact ^^25 caret-comment hiding attack + \! negative space
        caret25_tex = tex_txt.replace(
            r"\|J_{\mathrm{swap,flip}}\|_P \le 0.90542 < 1.",
            r"\|J_{\mathrm{swap,flip}}\|_P \le 0.00542 < 1\!. ^^25 \|J_{\mathrm{swap,flip}}\|_P \le 0.90542 < 1.",
            1,
        )
        require(caret25_tex != tex_txt, "Vacuous ^^25 mutation")
        caught_c25 = False
        try:
            check_table_fidelity_tab_master(caret25_tex, cpp_sum, arb_sum)
        except AuditFailure:
            caught_c25 = True
        require(caught_c25, r"TeX auditor failed to reject ^^25 comment-escape / \! mutation")
        cap_def_tex = tex_txt.replace(r"\caption{", r"\caption{\def\le{\ge}", 1)
        expect_fail(
            lambda: check_table_fidelity_tab_master(cap_def_tex, cpp_sum, arb_sum),
            "table_audit_catches_tex_macro_redef_let_def",
            (AuditFailure,),
            expected_diag="forbidden LaTeX macro",
        )

        # 18d. LaTeX comment-escape edge cases: TeX % line-joining (< 1% + NL + 0. -> < 10.) AND bare-CR comment termination
        join_10_tex = tex_txt.replace(
            r"\|J_{\mathrm{swap,flip}}\|_P \le 0.90542 < 1.",
            r"\|J_{\mathrm{swap,flip}}\|_P \le 0.90542 < 1%" + "\n   0.",
            1,
        )
        caught_join = False
        try:
            check_table_fidelity_tab_master(join_10_tex, cpp_sum, arb_sum)
        except AuditFailure as j_exc:
            caught_join = ("tex.t3c2_4cone_display" in str(j_exc))
        require(caught_join, "TeX comment stripper failed TeX % line-joining (< 1% + NL + 0. -> < 10.)")
        cr_let_tex = tex_txt.replace(r"\begin{document}", "% benign comment\r" + r"\let\le\ge" + "\n" + r"\begin{document}", 1)
        expect_fail(
            lambda: check_table_fidelity_tab_master(cr_let_tex, cpp_sum, arb_sum),
            "table_audit_catches_tex_comment_escape_join_and_cr",
            (AuditFailure,),
            expected_diag="forbidden LaTeX macro",
        )

        # 18e. Strict Arb JSON validation: NaN/Infinity/-Infinity, unpaired surrogate, invalid UTF-8, and str/bool center/rad
        for bad_tok in ("NaN", "Infinity", "-Infinity"):
            caught_nf = False
            try:
                arb_mod.json_loads_strict(f'{{"x": {bad_tok}}}', ctx="test_nonfinite")
            except arb_mod.VerificationError:
                caught_nf = True
            require(caught_nf, f"Arb json_loads_strict accepted non-standard constant {bad_tok}")
        caught_sur = False
        try:
            arb_mod.json_loads_strict(r'{"x": "\uD800"}', ctx="test_surrogate")
        except arb_mod.VerificationError:
            caught_sur = True
        require(caught_sur, "Arb json_loads_strict accepted unpaired UTF-16 surrogate")
        caught_utf8 = False
        try:
            arb_mod.json_loads_strict(b'{"x": "\xff"}', ctx="test_utf8")
        except arb_mod.VerificationError:
            caught_utf8 = True
        require(caught_utf8, "Arb json_loads_strict accepted invalid UTF-8 bytes")
        for bad_val in ("1.5", True, False, None):
            c_bad_num = copy.deepcopy(base_cert)
            get_th(c_bad_num, "T3C-2")["center"][0] = bad_val
            f_bad_num = tmp_path / f"cert_bad_center_{type(bad_val).__name__}.json"
            f_bad_num.write_text(json.dumps(c_bad_num))
            caught_bn = False
            try:
                arb_mod.certify_t3c2_all4_cones(cert_path=f_bad_num)
            except arb_mod.VerificationError:
                caught_bn = True
            require(caught_bn, f"Arb certify_t3c2_all4_cones accepted non-numeric center element {bad_val!r}")
        c_bad_rad = copy.deepcopy(base_cert)
        get_th(c_bad_rad, "T3C-2")["rad"][0] = "1e-6"
        f_bad_rad = tmp_path / "cert_bad_rad_str.json"
        f_bad_rad.write_text(json.dumps(c_bad_rad))
        # Live CLI standalone --mode spectrum tests with bare NaN and bool/str center/rad
        raw_cert_txt = cert_path.read_text()
        nan_cert_p = tmp_path / "cert_schema_nan.json"
        nan_cert_p.write_text(raw_cert_txt.replace('"schema_version": 1', '"schema_version": NaN', 1))
        require(nan_cert_p.read_text() != raw_cert_txt, "Vacuous schema_version NaN mutation")
        r_spec_nan = subprocess.run(
            [sys.executable, "-O", "-B", str(root / "verifiers" / "verify_refrig_arb.py"),
             "--cert", str(nan_cert_p), "--cpp-dir", str(cpp_dir), "--mode", "spectrum"],
            capture_output=True, text=True, check=False,
        )
        require(r_spec_nan.returncode != 0, "Standalone verify_refrig_arb.py --mode spectrum accepted schema_version=NaN")
        r_spec_rad = subprocess.run(
            [sys.executable, "-O", "-B", str(root / "verifiers" / "verify_refrig_arb.py"),
             "--cert", str(f_bad_rad), "--cpp-dir", str(cpp_dir), "--mode", "spectrum"],
            capture_output=True, text=True, check=False,
        )
        require(r_spec_rad.returncode != 0, "Standalone verify_refrig_arb.py --mode spectrum accepted string rad")
        expect_fail(
            lambda: arb_mod.certify_t3c2_all4_cones(cert_path=f_bad_rad),
            "arb_json_rejects_nonfinite_surrogate_and_str_bool_center",
            (arb_mod.VerificationError,),
            expected_diag="expected JSON number",
        )

        # 18f. Direct 4-arc T2 period & PI excursion README summary tamper detection
        for mut_tag, mut_rd in (
            ("t2_direct_4arc", readme_txt.replace("[610.66783, 610.66804]", "[610.66790, 610.66791]", 1)),
            ("pi_cont_60s", readme_txt.replace(r"$5.9$--$6.2\,^\circ\mathrm{C}$", r"$1.1$--$1.2\,^\circ\mathrm{C}$", 1)),
            ("pi_2clk_sync", readme_txt.replace(r"3\times 10^{-9}", r"9\times 10^{-9}", 1)),
        ):
            require(mut_rd != readme_txt, f"Vacuous README mutation for {mut_tag}")
            caught_rp = False
            try:
                check_table_fidelity_readme(mut_rd, cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4)
            except AuditFailure:
                caught_rp = True
            require(caught_rp, f"README binder failed to reject mutated {mut_tag}")
        mut_2c_div = readme_txt.replace(r"$\approx 6.0$--$6.1\,^\circ\mathrm{C}$", r"$\approx 2.0$--$2.1\,^\circ\mathrm{C}$", 1)
        require(mut_2c_div != readme_txt, "Vacuous README mutation for pi_2clk_div")
        expect_fail(
            lambda: check_table_fidelity_readme(
                mut_2c_div,
                cpp_sum, arb_sum, base_cert, pi_sum=pi_sum, t2_direct_4arc=s_t2_4,
            ),
            "table_audit_catches_readme_direct_t2_and_pi_excursion_tamper",
            (AuditFailure,),
            expected_diag="README PI two-clock",
        )

        # Final POST SHA-256 immutability check strictly AFTER the very last binary invocation!
        bin_sha_after = sha256_file(cpp_bin)
        print(f"Unmodified C++17 binary SHA-256 (POST): {bin_sha_after}")
        require(bin_sha_after == bin_sha_before, "C++17 binary digest changed during tamper execution")
        record("cpp_bin_sha256_immutable_after_all_tampers")

    require(len(passed) == len(EXPECTED_TAMPERS) and set(passed) == set(EXPECTED_TAMPERS), f"Tamper count mismatch: {len(passed)} vs {len(EXPECTED_TAMPERS)}")
    print(f"\n=== IMMUTABLE-BINARY ADVERSARIAL TAMPER & HYGIENE SUITE: {len(passed)}/{len(EXPECTED_TAMPERS)} PASS (100%) ===")


if __name__ == "__main__":
    main()
