/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SupermarketRefrigCert.Gershgorin

/-!
# Common Quadratic Lyapunov Contraction Across Finite Switched / Bouligand Cone Pieces

This module formalizes the exact common-quadratic-Lyapunov criterion used in Theorem T3C-2
(`DB = 0.22`) to prove exponential stability across arbitrary switching sequences of all four
Bouligand subdifferential pieces (`J_same_stay`, `J_same_flip`, `J_swap_stay`, `J_swap_flip`).
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace SupermarketRefrigCert

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

/-- Squared quadratic Lyapunov norm `‖x‖_P² = ‖L *ᵥ x‖₂²` for `P = Lᵀ * L`. -/
def lyapSq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  sqNorm (L *ᵥ x)

/-- Product of matrices along a finite switching word `w` (applied right-to-left:
first element of `w` is applied last, matching standard left-multiplication `J_k * x`). -/
def switchedProd {n : ℕ} {ι : Type*} (J : ι → Matrix (Fin n) (Fin n) ℝ) :
    List ι → Matrix (Fin n) (Fin n) ℝ
  | [] => 1
  | k :: ks => J k * switchedProd J ks

/-- Squared Euclidean norm equals the dot product `x ⬝ᵥ x`. -/
lemma sqNorm_eq_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    sqNorm x = x ⬝ᵥ x := by
  simp [sqNorm, dotProduct, sq]

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Real Gershgorin upper bound: every real eigenvalue `μ` of a real matrix `H` is bounded
above by the maximum Gershgorin right endpoint `H i i + ∑ j ≠ i, |H i j|`. -/
theorem real_gershgorin_upper {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ)
    (hv : v ≠ 0) (heig : H *ᵥ v = μ • v) (β : ℝ)
    (hG : ∀ i, H i i + ∑ j ∈ Finset.univ.erase i, |H i j| ≤ β) :
    μ ≤ β := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases hex with ⟨i, _⟩
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne_univ
  have hpos : 0 < |v i₀| := by
    rcases hex with ⟨k, hk⟩
    exact lt_of_lt_of_le (abs_pos.mpr hk) (hi₀ k (Finset.mem_univ k))
  have hrow : (μ - H i₀ i₀) * v i₀ = ∑ j ∈ Finset.univ.erase i₀, H i₀ j * v j := by
    have h1 := congrFun heig i₀
    dsimp [Matrix.mulVec, dotProduct, Pi.smul_apply] at h1
    rw [← Finset.add_sum_erase Finset.univ (fun j => H i₀ j * v j) (Finset.mem_univ i₀)] at h1
    linarith
  have habs : |μ - H i₀ i₀| * |v i₀| ≤ (∑ j ∈ Finset.univ.erase i₀, |H i₀ j|) * |v i₀| := by
    calc |μ - H i₀ i₀| * |v i₀|
        = |(μ - H i₀ i₀) * v i₀| := (abs_mul _ _).symm
      _ = |∑ j ∈ Finset.univ.erase i₀, H i₀ j * v j| := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |H i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |H i₀ j| * |v j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |H i₀ j| * |v i₀| := by
            refine Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (abs_nonneg _))
      _ = (∑ j ∈ Finset.univ.erase i₀, |H i₀ j|) * |v i₀| := by rw [← Finset.sum_mul]
  have hle : |μ - H i₀ i₀| ≤ ∑ j ∈ Finset.univ.erase i₀, |H i₀ j| :=
    le_of_mul_le_mul_right habs hpos
  have hsub : μ - H i₀ i₀ ≤ |μ - H i₀ i₀| := le_abs_self _
  linarith [hG i₀]

/-- **Gram-Matrix Gershgorin Operator-Norm Bound**:
For any real matrix `A ∈ M_n(ℝ)` and invertible preconditioner `Q ∈ M_n(ℝ)`, if every
Gershgorin disk of `H = Q⁻¹ * (Aᵀ * A) * Q` has real upper bound `≤ β`, then
`‖A *ᵥ y‖₂² ≤ β * ‖y‖₂²` for every vector `y ∈ ℝⁿ`. -/
theorem gram_rayleigh_le_of_gershgorin {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (β : ℝ)
    (hG : ∀ i, (Q⁻¹ * (Aᵀ * A) * Q) i i +
      ∑ j ∈ Finset.univ.erase i, |(Q⁻¹ * (Aᵀ * A) * Q) i j| ≤ β) :
    ∀ y : Fin n → ℝ, sqNorm (A *ᵥ y) ≤ β * sqNorm y := by
  let G : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  have hSym : G.IsHermitian := by
    simp [G, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have heig_le : ∀ k : Fin n, hSym.eigenvalues k ≤ β := by
    intro k
    let vk : Fin n → ℝ := hSym.eigenvectorBasis k
    have hvk_ne : vk ≠ 0 := by
      intro hz
      have hnorm := hSym.eigenvectorBasis.orthonormal.1 k
      rw [show (hSym.eigenvectorBasis k : EuclideanSpace ℝ (Fin n)) = 0 from by
        ext i; exact congrFun hz i] at hnorm
      simp at hnorm
    have hvk_eig : G *ᵥ vk = (hSym.eigenvalues k) • vk := by
      simpa [vk] using hSym.mulVec_eigenvectorBasis k
    have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
    let uk : Fin n → ℝ := Q⁻¹ *ᵥ vk
    have huk_ne : uk ≠ 0 := by
      intro hz
      apply hvk_ne
      calc vk = (Q * Q⁻¹) *ᵥ vk := by rw [hQQinv, Matrix.one_mulVec]
        _ = Q *ᵥ uk := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    have huk_eig : (Q⁻¹ * G * Q) *ᵥ uk = (hSym.eigenvalues k) • uk := by
      calc (Q⁻¹ * G * Q) *ᵥ (Q⁻¹ *ᵥ vk)
          = (Q⁻¹ * G * Q * Q⁻¹) *ᵥ vk := by rw [Matrix.mulVec_mulVec]
        _ = (Q⁻¹ * G * (Q * Q⁻¹)) *ᵥ vk := by rw [Matrix.mul_assoc (Q⁻¹ * G) Q Q⁻¹]
        _ = (Q⁻¹ * G) *ᵥ vk := by rw [hQQinv, Matrix.mul_one]
        _ = Q⁻¹ *ᵥ (G *ᵥ vk) := by rw [Matrix.mulVec_mulVec]
        _ = Q⁻¹ *ᵥ ((hSym.eigenvalues k) • vk) := by rw [hvk_eig]
        _ = (hSym.eigenvalues k) • uk := Matrix.mulVec_smul Q⁻¹ _ vk
    exact real_gershgorin_upper (Q⁻¹ * G * Q) (hSym.eigenvalues k) uk huk_ne huk_eig β hG
  intro y
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hy_dot : sqNorm (A *ᵥ y) = y ⬝ᵥ (G *ᵥ y) := by
    calc sqNorm (A *ᵥ y)
        = (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := sqNorm_eq_dotProduct _
      _ = (y ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ y) := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ y)) := (Matrix.dotProduct_mulVec y Aᵀ (A *ᵥ y)).symm
      _ = y ⬝ᵥ (G *ᵥ y) := by rw [Matrix.mulVec_mulVec]
  let c : Fin n → ℝ := fun k => inner ℝ (hSym.eigenvectorBasis k) yE
  have hy_expand : yE = ∑ k, c k • hSym.eigenvectorBasis k :=
    (hSym.eigenvectorBasis.sum_repr' yE).symm
  have hsq_y : sqNorm y = ∑ k, (c k) ^ 2 := by
    have hinner : inner ℝ yE yE = ∑ k, (c k) ^ 2 := by
      have h1 := hSym.eigenvectorBasis.sum_sq_inner_right yE
      simpa [c, Real.norm_eq_abs, sq_abs] using h1.symm
    have h2 : inner ℝ yE yE = sqNorm y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [yE, sqNorm, dotProduct, sq]
    linarith
  have hGy : y ⬝ᵥ (G *ᵥ y) = ∑ k, hSym.eigenvalues k * (c k) ^ 2 := by
    have hinner_G : inner ℝ yE (WithLp.toLp 2 (G *ᵥ y)) = y ⬝ᵥ (G *ᵥ y) := by
      simp [yE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← hinner_G]
    have hG_expand : WithLp.toLp 2 (G *ᵥ y) =
        ∑ k, (hSym.eigenvalues k * c k) • hSym.eigenvectorBasis k := by
      ext i
      have hy_val : y = ∑ k, c k • (hSym.eigenvectorBasis k : Fin n → ℝ) := by
        funext j
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hy_expand
        simpa [yE] using this
      calc (G *ᵥ y) i
          = (G *ᵥ (∑ k, c k • (hSym.eigenvectorBasis k : Fin n → ℝ))) i := by rw [hy_val]
        _ = (∑ k, c k • (G *ᵥ (hSym.eigenvectorBasis k : Fin n → ℝ))) i := by
              rw [Matrix.mulVec_sum]
              exact congrFun (Finset.sum_congr rfl (fun k _ => Matrix.mulVec_smul G (c k) _)) i
        _ = (∑ k, (hSym.eigenvalues k * c k) • (hSym.eigenvectorBasis k : Fin n → ℝ)) i := by
              refine congrFun (Finset.sum_congr rfl (fun k _ => ?_)) i
              rw [hSym.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
        _ = (∑ k, (hSym.eigenvalues k * c k) • hSym.eigenvectorBasis k) i := by
              simp
    rw [hG_expand, hy_expand, inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sum_inner]
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        hSym.eigenvectorBasis.orthonormal.1 k]
      simp [sq]; ring
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, hSym.eigenvectorBasis.orthonormal.2 hjk]
      simp
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hy_dot, hGy, hsq_y, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (heig_le k) (sq_nonneg _))

/-- **Common Quadratic Lyapunov Switched Contraction Theorem** (Theorem T3C-2):
Given an invertible Cholesky factor `L ∈ M_n(ℝ)` (defining `‖x‖_P² = ‖L x‖₂²`) and a family
of Bouligand-cone Jacobians `{J_k}_{k ∈ ι}` such that every transformed piece
`A_k = L * J_k * L⁻¹` has Gram-Gershgorin upper bound `≤ γ²`,
EVERY arbitrary switching product `J_{k_m} ⋯ J_{k_1}` contracts at uniform rate `γ^m`
in the common quadratic Lyapunov norm `‖·‖_P`. -/
theorem common_lyapunov_switched_contraction {n : ℕ} {ι : Type*}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L.det)
    (J : ι → Matrix (Fin n) (Fin n) ℝ)
    (Q : ι → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ k, IsUnit (Q k).det)
    (γ : ℝ)
    (hG : ∀ k i,
      let A := L * J k * L⁻¹
      ((Q k)⁻¹ * (Aᵀ * A) * (Q k)) i i +
        ∑ j ∈ Finset.univ.erase i, |((Q k)⁻¹ * (Aᵀ * A) * (Q k)) i j| ≤ γ ^ 2) :
    ∀ (w : List ι) (x : Fin n → ℝ),
      lyapSq L (switchedProd J w *ᵥ x) ≤ (γ ^ 2) ^ w.length * lyapSq L x := by
  have hstep : ∀ k (x : Fin n → ℝ), lyapSq L (J k *ᵥ x) ≤ γ ^ 2 * lyapSq L x := by
    intro k x
    have hLLinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
    have hEq : L *ᵥ (J k *ᵥ x) = (L * J k * L⁻¹) *ᵥ (L *ᵥ x) := by
      calc L *ᵥ (J k *ᵥ x)
          = (L * J k) *ᵥ x := by rw [Matrix.mulVec_mulVec]
        _ = (L * J k * (L⁻¹ * L)) *ᵥ x := by rw [hLLinv, Matrix.mul_one]
        _ = ((L * J k * L⁻¹) * L) *ᵥ x := by rw [Matrix.mul_assoc (L * J k) L⁻¹ L]
        _ = (L * J k * L⁻¹) *ᵥ (L *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    dsimp [lyapSq]
    rw [hEq]
    exact gram_rayleigh_le_of_gershgorin (L * J k * L⁻¹) (Q k) (hQ k) (γ ^ 2) (hG k) (L *ᵥ x)
  intro w
  induction w with
  | nil =>
    intro x
    simp [switchedProd, lyapSq]
  | cons k ks ih =>
    intro x
    dsimp [switchedProd, List.length]
    rw [← Matrix.mulVec_mulVec, pow_succ']
    calc lyapSq L (J k *ᵥ (switchedProd J ks *ᵥ x))
        ≤ γ ^ 2 * lyapSq L (switchedProd J ks *ᵥ x) := hstep k _
      _ ≤ γ ^ 2 * ((γ ^ 2) ^ ks.length * lyapSq L x) :=
          mul_le_mul_of_nonneg_left (ih x) (sq_nonneg γ)
      _ = (γ ^ 2 * (γ ^ 2) ^ ks.length) * lyapSq L x := (mul_assoc _ _ _).symm

end SupermarketRefrigCert
