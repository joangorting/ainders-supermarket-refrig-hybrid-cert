/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Complex Gershgorin Localization, Spectral Exclusion, and Bouligand Ray Instability

This module formalizes:
1. Matrix invertibility via rigorous `ℓ∞` residual bound `‖I - R * V‖_∞ < 1`.
2. Complex Gershgorin disk localization for arbitrary matrices over `ℂ`.
3. Spectral stability (`|λ| ≤ ρ < 1`) for periodic attractors (Theorems T1A, T1B).
4. Codimension-1 saddle / Bouligand spectral separation (`λ₁` isolated outside the unit circle,
   all other eigenvalues strictly inside) (Theorems T2, T3A, T3B, T3C-1).
5. Eigenvector coordinate enclosure certifying nonzero transverse component and
   cone-invariant exponential escape along the Bouligand unstable ray.
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace SupermarketRefrigCert

/-- If `∀ i, ∑ j, ‖(I - R * V) i j‖ < 1` over `ℂ`, then `V` is injective and invertible
(`IsUnit V.det`). -/
theorem complex_matrix_invertible_of_residual_lt_one {n : ℕ}
    (R V : Matrix (Fin n) (Fin n) ℂ)
    (hE : ∀ i, ∑ j, ‖(1 - R * V) i j‖ < 1) :
    IsUnit V.det := by
  have hV_inj : Function.Injective (Matrix.toLin' V) := by
    intro u v huv
    have hzero : V *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]
      simpa [Matrix.toLin'_apply] using sub_eq_zero.mpr huv
    by_contra hne
    have hdne : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hex : ∃ i, (u - v) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdne (funext hall)
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
      rcases hex with ⟨i, _⟩
      exact ⟨i, Finset.mem_univ i⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(u - v) i‖) hne_univ
    have hpos : 0 < ‖(u - v) i₀‖ := by
      rcases hex with ⟨k, hk⟩
      exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi₀ k (Finset.mem_univ k))
    have hEq : (1 - R * V) *ᵥ (u - v) = u - v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hzero,
        Matrix.mulVec_zero, sub_zero]
    have hle : ‖(u - v) i₀‖ ≤ (∑ j, ‖(1 - R * V) i₀ j‖) * ‖(u - v) i₀‖ := by
      calc ‖(u - v) i₀‖
          = ‖((1 - R * V) *ᵥ (u - v)) i₀‖ := by rw [hEq]
        _ = ‖∑ j, (1 - R * V) i₀ j * (u - v) j‖ := by rfl
        _ ≤ ∑ j, ‖(1 - R * V) i₀ j * (u - v) j‖ := norm_sum_le _ _
        _ = ∑ j, ‖(1 - R * V) i₀ j‖ * ‖(u - v) j‖ := by
              refine Finset.sum_congr rfl (fun j _ => norm_mul _ _)
        _ ≤ ∑ j, ‖(1 - R * V) i₀ j‖ * ‖(u - v) i₀‖ := by
              refine Finset.sum_le_sum (fun j _ =>
                mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _))
        _ = (∑ j, ‖(1 - R * V) i₀ j‖) * ‖(u - v) i₀‖ := by rw [← Finset.sum_mul]
    have hlt : (∑ j, ‖(1 - R * V) i₀ j‖) * ‖(u - v) i₀‖ < 1 * ‖(u - v) i₀‖ :=
      mul_lt_mul_of_pos_right (hE i₀) hpos
    linarith
  have hbij : Function.Bijective (Matrix.toLin' V) :=
    ⟨hV_inj, LinearMap.injective_iff_surjective.mp hV_inj⟩
  let e := LinearEquiv.ofBijective (Matrix.toLin' V) hbij
  have hlin_inv : (Matrix.toLin' V) ∘ₗ e.symm.toLinearMap = LinearMap.id := by
    ext x; simp [e]
  let W : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hVW : V * W = 1 := by
    apply Matrix.toLin'.injective
    simpa [W, Matrix.toLin'_mul, Matrix.toLin'_one] using hlin_inv
  have hdet : V.det * W.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hVW
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- **Complex Gershgorin Circle Theorem**: every eigenvalue `λ` of `D ∈ M_n(ℂ)` lies in
at least one Gershgorin disk `B(D i i, ∑ j ≠ i, ‖D i j‖)`. -/
theorem complex_gershgorin {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) (heig : D *ᵥ v = lam • v) :
    ∃ i : Fin n, ‖lam - D i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖D i j‖ := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases hex with ⟨i, _⟩
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) hne_univ
  have hpos : 0 < ‖v i₀‖ := by
    rcases hex with ⟨k, hk⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi₀ k (Finset.mem_univ k))
  have hrow : (lam - D i₀ i₀) * v i₀ = ∑ j ∈ Finset.univ.erase i₀, D i₀ j * v j := by
    have h1 := congrFun heig i₀
    dsimp [Matrix.mulVec, dotProduct, Pi.smul_apply] at h1
    rw [← Finset.add_sum_erase Finset.univ (fun j => D i₀ j * v j) (Finset.mem_univ i₀)] at h1
    linear_combination -h1
  have hnorm : ‖lam - D i₀ i₀‖ * ‖v i₀‖ ≤ (∑ j ∈ Finset.univ.erase i₀, ‖D i₀ j‖) * ‖v i₀‖ := by
    calc ‖lam - D i₀ i₀‖ * ‖v i₀‖
        = ‖(lam - D i₀ i₀) * v i₀‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i₀, D i₀ j * v j‖ := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖D i₀ j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, ‖D i₀ j‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl (fun j _ => norm_mul _ _)
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖D i₀ j‖ * ‖v i₀‖ := by
            refine Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _))
      _ = (∑ j ∈ Finset.univ.erase i₀, ‖D i₀ j‖) * ‖v i₀‖ := by rw [← Finset.sum_mul]
  exact ⟨i₀, le_of_mul_le_mul_right hnorm hpos⟩

/-- Similarity transform `D = V⁻¹ * M * V` preserves eigenvalues when `IsUnit V.det`. -/
theorem similarity_eigenvalue {n : ℕ}
    (M V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V.det)
    (lam : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (heig : M *ᵥ v = lam • v) :
    (V⁻¹ * M * V) *ᵥ (V⁻¹ *ᵥ v) = lam • (V⁻¹ *ᵥ v) ∧ V⁻¹ *ᵥ v ≠ 0 := by
  have hVVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  constructor
  · calc (V⁻¹ * M * V) *ᵥ (V⁻¹ *ᵥ v)
        = (V⁻¹ * M * V * V⁻¹) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (V⁻¹ * M * (V * V⁻¹)) *ᵥ v := by rw [Matrix.mul_assoc (V⁻¹ * M) V V⁻¹]
      _ = (V⁻¹ * M) *ᵥ v := by rw [hVVinv, Matrix.mul_one]
      _ = V⁻¹ *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = V⁻¹ *ᵥ (lam • v) := by rw [heig]
      _ = lam • (V⁻¹ *ᵥ v) := Matrix.mulVec_smul V⁻¹ lam v
  · intro hzero
    apply hv
    calc v = (V * V⁻¹) *ᵥ v := by rw [hVVinv, Matrix.one_mulVec]
      _ = V *ᵥ (V⁻¹ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]

/-- **Spectral Stability via Preconditioned Gershgorin Disks** (Theorems T1A, T1B):
If `‖I - R * V‖_∞ < 1` and every Gershgorin disk of `D = V⁻¹ * M * V` lies inside the
closed disk of radius `ρ < 1`, then every eigenvalue `λ` of `M` satisfies `‖λ‖ ≤ ρ < 1`. -/
theorem spectral_stability_of_gershgorin {n : ℕ}
    (M V R : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ)
    (hE : ∀ i, ∑ j, ‖(1 - R * V) i j‖ < 1)
    (hG : ∀ i, ‖(V⁻¹ * M * V) i i‖ + ∑ j ∈ Finset.univ.erase i, ‖(V⁻¹ * M * V) i j‖ ≤ ρ)
    (lam : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (heig : M *ᵥ v = lam • v) :
    ‖lam‖ ≤ ρ := by
  have hV : IsUnit V.det := complex_matrix_invertible_of_residual_lt_one R V hE
  obtain ⟨hDeig, hune⟩ := similarity_eigenvalue M V hV lam v hv heig
  obtain ⟨i, hi⟩ := complex_gershgorin (V⁻¹ * M * V) lam (V⁻¹ *ᵥ v) hune hDeig
  have htri : ‖lam‖ - ‖(V⁻¹ * M * V) i i‖ ≤ ‖lam - (V⁻¹ * M * V) i i‖ :=
    norm_sub_norm_le lam ((V⁻¹ * M * V) i i)
  linarith [hG i]

/-- **Codimension-1 Saddle / Unstable Disk Spectral Dichotomy** (Theorems T2, T3A, T3B, T3C-1):
If disk `0` of `D = V⁻¹ * M * V` has center `c0` with `‖c0‖ - r0 > 1`, and every other disk
`i ≠ 0` lies inside radius `ρ_stab < 1`, then every eigenvalue `λ` of `M` either lies in the
isolated unstable disk (`‖λ - c0‖ ≤ r0` and `1 < ‖λ‖`) or strictly inside the stable disk
(`‖λ‖ ≤ ρ_stab < 1`). -/
theorem saddle_spectral_dichotomy_of_gershgorin {n : ℕ} (hn : 0 < n)
    (M V R : Matrix (Fin n) (Fin n) ℂ) (ρ_stab : ℝ)
    (hE : ∀ i, ∑ j, ‖(1 - R * V) i j‖ < 1)
    (h0_gt : 1 < ‖(V⁻¹ * M * V) ⟨0, hn⟩ ⟨0, hn⟩‖ -
      ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ‖(V⁻¹ * M * V) ⟨0, hn⟩ j‖)
    (hrest : ∀ i : Fin n, i ≠ ⟨0, hn⟩ →
      ‖(V⁻¹ * M * V) i i‖ + ∑ j ∈ Finset.univ.erase i, ‖(V⁻¹ * M * V) i j‖ ≤ ρ_stab)
    (lam : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (heig : M *ᵥ v = lam • v) :
    (‖lam - (V⁻¹ * M * V) ⟨0, hn⟩ ⟨0, hn⟩‖ ≤
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ‖(V⁻¹ * M * V) ⟨0, hn⟩ j‖ ∧ 1 < ‖lam‖) ∨
      ‖lam‖ ≤ ρ_stab := by
  have hV : IsUnit V.det := complex_matrix_invertible_of_residual_lt_one R V hE
  obtain ⟨hDeig, hune⟩ := similarity_eigenvalue M V hV lam v hv heig
  obtain ⟨i, hi⟩ := complex_gershgorin (V⁻¹ * M * V) lam (V⁻¹ *ᵥ v) hune hDeig
  by_cases hi0 : i = ⟨0, hn⟩
  · subst hi0
    left
    refine ⟨hi, ?_⟩
    have hrev : ‖(V⁻¹ * M * V) ⟨0, hn⟩ ⟨0, hn⟩‖ - ‖lam‖ ≤
        ‖(V⁻¹ * M * V) ⟨0, hn⟩ ⟨0, hn⟩ - lam‖ :=
      norm_sub_norm_le _ _
    rw [norm_sub_rev] at hrev
    linarith
  · right
    have htri : ‖lam‖ - ‖(V⁻¹ * M * V) i i‖ ≤ ‖lam - (V⁻¹ * M * V) i i‖ :=
      norm_sub_norm_le _ _
    linarith [hrest i hi0]

/-- **Rigorous Eigenvector Coordinate Enclosure** (Bouligand Cone Invariance):
For an eigenpair `D *ᵥ u = λ • u`, if every non-leading row `i ≠ 0` is diagonally separated
from `λ` by at least `δ > 0` after removing column `0`, then
`‖u i‖ ≤ (col0 / δ) * ‖u 0‖` for all `i ≠ 0`. -/
theorem eigenvector_off_component_bound {n : ℕ} (hn : 0 < n)
    (D : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (u : Fin n → ℂ)
    (heig : D *ᵥ u = lam • u)
    (δ col0 : ℝ) (hδ : 0 < δ)
    (hcol0 : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → ‖D i ⟨0, hn⟩‖ ≤ col0)
    (hsep : ∀ i : Fin n, i ≠ ⟨0, hn⟩ →
      δ ≤ ‖lam - D i i‖ - ∑ j ∈ (Finset.univ.erase ⟨0, hn⟩).erase i, ‖D i j‖) :
    ∀ i : Fin n, i ≠ ⟨0, hn⟩ → ‖u i‖ ≤ (col0 / δ) * ‖u ⟨0, hn⟩‖ := by
  let S : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
  intro i hi
  have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S (fun j => ‖u j‖) ⟨i, hiS⟩
  have hk_ne : k ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hkS).1
  have hrow : (lam - D k k) * u k =
      D k ⟨0, hn⟩ * u ⟨0, hn⟩ + ∑ j ∈ S.erase k, D k j * u j := by
    have h1 := congrFun heig k
    dsimp [Matrix.mulVec, dotProduct, Pi.smul_apply] at h1
    have hsplit : ∑ j, D k j * u j =
        D k ⟨0, hn⟩ * u ⟨0, hn⟩ + (D k k * u k + ∑ j ∈ S.erase k, D k j * u j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => D k j * u j) (Finset.mem_univ ⟨0, hn⟩)]
      congr 1
      exact (Finset.add_sum_erase S (fun j => D k j * u j) hkS).symm
    rw [hsplit] at h1
    linear_combination -h1
  have htri : ‖lam - D k k‖ * ‖u k‖ ≤
      col0 * ‖u ⟨0, hn⟩‖ + (∑ j ∈ S.erase k, ‖D k j‖) * ‖u k‖ := by
    calc ‖lam - D k k‖ * ‖u k‖
        = ‖(lam - D k k) * u k‖ := (norm_mul _ _).symm
      _ = ‖D k ⟨0, hn⟩ * u ⟨0, hn⟩ + ∑ j ∈ S.erase k, D k j * u j‖ := by rw [hrow]
      _ ≤ ‖D k ⟨0, hn⟩ * u ⟨0, hn⟩‖ + ‖∑ j ∈ S.erase k, D k j * u j‖ := norm_add_le _ _
      _ ≤ ‖D k ⟨0, hn⟩‖ * ‖u ⟨0, hn⟩‖ + ∑ j ∈ S.erase k, ‖D k j * u j‖ := by
            rw [norm_mul]
            linarith [norm_sum_le (S.erase k) (fun j => D k j * u j)]
      _ ≤ col0 * ‖u ⟨0, hn⟩‖ + ∑ j ∈ S.erase k, ‖D k j‖ * ‖u k‖ := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (hcol0 k hk_ne) (norm_nonneg _)
            · refine Finset.sum_le_sum (fun j hj => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hkmax j (Finset.mem_of_mem_erase hj)) (norm_nonneg _)
      _ = col0 * ‖u ⟨0, hn⟩‖ + (∑ j ∈ S.erase k, ‖D k j‖) * ‖u k‖ := by
            rw [← Finset.sum_mul]
  have hδk : δ * ‖u k‖ ≤ col0 * ‖u ⟨0, hn⟩‖ := by
    have h1 := hsep k hk_ne
    have h2 : δ * ‖u k‖ ≤ (‖lam - D k k‖ - ∑ j ∈ S.erase k, ‖D k j‖) * ‖u k‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    linarith
  have huk_le : ‖u k‖ ≤ (col0 / δ) * ‖u ⟨0, hn⟩‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  exact le_trans (hkmax i hiS) huk_le

/-- **Cone-Invariant Exponential Escape along a Real Bouligand Unstable Ray**:
If `M *ᵥ v = λ • v` with `1 < λ` and `v k ≠ 0`, then every iterate `M^m *ᵥ v` preserves
the strict sign of coordinate `k` and grows at least as `λ^m * |v k|`. -/
theorem bouligand_ray_exponential_escape {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (hlam : 1 < lam)
    (v : Fin n → ℝ) (heig : M *ᵥ v = lam • v) (k : Fin n) :
    ∀ m : ℕ, ((M ^ m) *ᵥ v) k = lam ^ m * v k ∧
      |((M ^ m) *ᵥ v) k| = lam ^ m * |v k| ∧
      (0 < v k → 0 < ((M ^ m) *ᵥ v) k) ∧
      (v k < 0 → ((M ^ m) *ᵥ v) k < 0) := by
  have hpow : ∀ m : ℕ, (M ^ m) *ᵥ v = (lam ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ', mul_comm]
  intro m
  have hcoord : ((M ^ m) *ᵥ v) k = lam ^ m * v k := by
    simpa [Pi.smul_apply] using congrFun (hpow m) k
  have hpos : 0 < lam ^ m := pow_pos (by linarith) m
  refine ⟨hcoord, ?_, ?_, ?_⟩
  · rw [hcoord, abs_mul, abs_of_pos hpos]
  · intro h; rw [hcoord]; exact mul_pos hpos h
  · intro h; rw [hcoord]; exact mul_neg_of_pos_of_neg hpos h

end SupermarketRefrigCert
