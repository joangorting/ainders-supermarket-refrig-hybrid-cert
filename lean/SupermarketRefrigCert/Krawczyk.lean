/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Krawczyk Contraction and Fixed-Point Uniqueness on Weighted Finite-Dimensional Boxes

This module formalizes the weighted-`ℓ∞` Krawczyk existence and uniqueness theorem
used to certify periodic orbits of hybrid Poincaré return maps on finite-dimensional
sections.
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace SupermarketRefrigCert

/-- Closed weighted `ℓ∞` box centered at `x0` with positive coordinate radii `w`. -/
def WeightedBox {n : ℕ} (x0 w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i - x0 i| ≤ w i}

/-- Weighted `ℓ∞` operator-norm row bound on a real matrix `M` with positive weights `w`. -/
def WeightedRowBound {n : ℕ} (w : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  ∀ i, ∑ j, |M i j| * (w j / w i) ≤ L

/-- Krawczyk operator `K(x) = x - A (x - Φ(x))` for fixed-point problem `Φ(x) = x`. -/
def krawczykOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - A *ᵥ (x - Φ x)

/-- If `‖I - A * B‖_w ≤ L < 1`, then `B` is injective on `Fin n → ℝ`. -/
theorem matrix_injective_of_weighted_perturbation_lt_one {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (A B : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) (hL : L < 1)
    (hM : WeightedRowBound w (1 - A * B) L) :
    Function.Injective (fun v : Fin n → ℝ => B *ᵥ v) := by
  intro u v huv
  dsimp at huv
  have hzero : B *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  by_contra hne
  have hdne : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ i, (u - v) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdne (funext hall)
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases hex with ⟨i, _⟩
    exact ⟨i, Finset.mem_univ i⟩
  let q : Fin n → ℝ := fun i => |(u - v) i| / w i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ q hne_univ
  have hq_pos : 0 < q i₀ := by
    rcases hex with ⟨k, hk⟩
    have hqk : 0 < q k := div_pos (abs_pos.mpr hk) (hw k)
    exact lt_of_lt_of_le hqk (hi₀ k (Finset.mem_univ k))
  have hEq : (1 - A * B) *ᵥ (u - v) = u - v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hzero,
      Matrix.mulVec_zero, sub_zero]
  have hcoord : |(u - v) i₀| ≤ ∑ j, |(1 - A * B) i₀ j| * |(u - v) j| := by
    calc |(u - v) i₀|
        = |((1 - A * B) *ᵥ (u - v)) i₀| := by rw [hEq]
      _ = |∑ j, (1 - A * B) i₀ j * (u - v) j| := by rfl
      _ ≤ ∑ j, |(1 - A * B) i₀ j * (u - v) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |(1 - A * B) i₀ j| * |(u - v) j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
  have hdiv : q i₀ ≤ L * q i₀ := by
    have hwi : 0 < w i₀ := hw i₀
    calc q i₀
        = |(u - v) i₀| / w i₀ := rfl
      _ ≤ (∑ j, |(1 - A * B) i₀ j| * |(u - v) j|) / w i₀ :=
            div_le_div_of_nonneg_right hcoord (le_of_lt hwi)
      _ = ∑ j, (|(1 - A * B) i₀ j| * (w j / w i₀)) * q j := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            dsimp [q]
            have hwj : w j ≠ 0 := ne_of_gt (hw j)
            field_simp [hwj, ne_of_gt hwi]
      _ ≤ ∑ j, (|(1 - A * B) i₀ j| * (w j / w i₀)) * q i₀ := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hnonneg : 0 ≤ |(1 - A * B) i₀ j| * (w j / w i₀) :=
              mul_nonneg (abs_nonneg _) (div_nonneg (le_of_lt (hw j)) (le_of_lt hwi))
            exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) hnonneg
      _ = (∑ j, |(1 - A * B) i₀ j| * (w j / w i₀)) * q i₀ := by
            rw [← Finset.sum_mul]
      _ ≤ L * q i₀ := mul_le_mul_of_nonneg_right (hM i₀) (le_of_lt hq_pos)
  nlinarith

/-- If `‖I - A * B‖_w ≤ L < 1`, then the left factor `A` is also injective on `Fin n → ℝ`. -/
theorem left_factor_injective_of_weighted_perturbation_lt_one {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (A B : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) (hL : L < 1)
    (hM : WeightedRowBound w (1 - A * B) L) :
    Function.Injective (fun v : Fin n → ℝ => A *ᵥ v) := by
  have hAB_inj : Function.Injective (Matrix.toLin' (A * B)) := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - 1 * (A * B) = 1 - A * B := by simp
    exact matrix_injective_of_weighted_perturbation_lt_one w hw 1 (A * B) L hL (by simpa [h1] using hM)
  have hAB_surj : Function.Surjective (Matrix.toLin' (A * B)) :=
    LinearMap.injective_iff_surjective.mp hAB_inj
  have hA_surj : Function.Surjective (Matrix.toLin' A) := by
    intro y
    obtain ⟨x, hx⟩ := hAB_surj y
    refine ⟨B *ᵥ x, ?_⟩
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hx
  exact LinearMap.injective_iff_surjective.mpr hA_surj

/-- Sufficient interval-Krawczyk self-mapping check: if the center step plus weighted
contraction margin stays inside `w i` for every coordinate `i`, then `K` maps
`WeightedBox x0 w` into itself. -/
theorem krawczyk_maps_box_of_mean_value {n : ℕ}
    (x0 w : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (hMV : ∀ x ∈ WeightedBox x0 w,
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        krawczykOp A Φ x - krawczykOp A Φ x0 = M *ᵥ (x - x0) ∧
        ∀ i, |krawczykOp A Φ x0 i - x0 i| + ∑ j, |M i j| * w j ≤ w i) :
    ∀ x ∈ WeightedBox x0 w, krawczykOp A Φ x ∈ WeightedBox x0 w := by
  intro x hx i
  obtain ⟨M, hEq, hBnd⟩ := hMV x hx
  have hdiff : krawczykOp A Φ x i - x0 i =
      (krawczykOp A Φ x0 i - x0 i) + (M *ᵥ (x - x0)) i := by
    have h1 := congrFun hEq i
    dsimp [Pi.sub_apply] at h1
    linarith
  have hmv_le : |(M *ᵥ (x - x0)) i| ≤ ∑ j, |M i j| * w j := by
    calc |(M *ᵥ (x - x0)) i|
        = |∑ j, M i j * (x j - x0 j)| := by rfl
      _ ≤ ∑ j, |M i j * (x j - x0 j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |M i j| * |x j - x0 j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j, |M i j| * w j := by
            refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
  have habs := abs_add_le (krawczykOp A Φ x0 i - x0 i) ((M *ᵥ (x - x0)) i)
  have hbi := hBnd i
  rw [hdiff]
  linarith

/-- **Krawczyk Fixed-Point Existence & Uniqueness Theorem on Weighted Boxes.**
If the Krawczyk operator `K(x) = x - A (x - Φ(x))` maps the closed weighted box
`WeightedBox x0 w` into itself, satisfies a uniform weighted mean-value contraction
bound `L < 1` on the box, and `A` is injective, then `Φ` admits a **unique** fixed
point `x* ∈ WeightedBox x0 w`. -/
theorem krawczyk_existence_uniqueness {n : ℕ}
    (x0 w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (L : NNReal) (hL : L < 1)
    (hA_inj : Function.Injective (fun v : Fin n → ℝ => A *ᵥ v))
    (hMaps : ∀ x ∈ WeightedBox x0 w, krawczykOp A Φ x ∈ WeightedBox x0 w)
    (hContr : ∀ x ∈ WeightedBox x0 w, ∀ y ∈ WeightedBox x0 w,
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        krawczykOp A Φ x - krawczykOp A Φ y = M *ᵥ (x - y) ∧
        WeightedRowBound w M (L : ℝ)) :
    ∃ xstar ∈ WeightedBox x0 w, Φ xstar = xstar ∧
      ∀ y ∈ WeightedBox x0 w, Φ y = y → y = xstar := by
  let B : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) 1
  let toBall : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => (x i - x0 i) / w i
  let fromBall : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => x0 i + w i * u i
  have hfrom_mem : ∀ u ∈ B, fromBall u ∈ WeightedBox x0 w := by
    intro u hu i
    have hdist : dist u 0 ≤ 1 := Metric.mem_closedBall.mp hu
    have hi_le : |u i| ≤ 1 := by
      have h1 : dist (u i) (0 : ℝ) ≤ dist u 0 := dist_le_pi_dist u 0 i
      simpa [Real.dist_eq] using le_trans h1 hdist
    have hwi : 0 ≤ w i := le_of_lt (hw i)
    calc |fromBall u i - x0 i|
        = |w i * u i| := by simp [fromBall]
      _ = |w i| * |u i| := abs_mul _ _
      _ = w i * |u i| := by rw [abs_of_nonneg hwi]
      _ ≤ w i * 1 := mul_le_mul_of_nonneg_left hi_le hwi
      _ = w i := mul_one _
  have hto_mem : ∀ x ∈ WeightedBox x0 w, toBall x ∈ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    have hwi : 0 < w i := hw i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_div, abs_of_pos hwi]
    exact (div_le_one hwi).mpr (hx i)
  have hfrom_to : ∀ x, fromBall (toBall x) = x := by
    intro x; funext i
    dsimp [fromBall, toBall]
    have hwi : w i ≠ 0 := ne_of_gt (hw i)
    field_simp [hwi]
    ring
  have hto_from : ∀ u, toBall (fromBall u) = u := by
    intro u; funext i
    dsimp [fromBall, toBall]
    have hwi : w i ≠ 0 := ne_of_gt (hw i)
    field_simp [hwi]
    ring
  let f : B → B := fun u =>
    ⟨toBall (krawczykOp A Φ (fromBall u.1)),
      hto_mem _ (hMaps _ (hfrom_mem u.1 u.2))⟩
  have hf_lip : LipschitzWith L f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    obtain ⟨M, hEq, hBnd⟩ := hContr _ (hfrom_mem u.1 u.2) _ (hfrom_mem v.1 v.2)
    have hdist_nonneg : 0 ≤ (L : ℝ) * dist u.1 v.1 :=
      mul_nonneg L.coe_nonneg dist_nonneg
    show dist (f u).1 (f v).1 ≤ (L : ℝ) * dist u.1 v.1
    rw [dist_pi_le_iff hdist_nonneg]
    intro i
    have hwi : 0 < w i := hw i
    have hcoord : (f u).1 i - (f v).1 i =
        (∑ j, M i j * (w j * (u.1 j - v.1 j))) / w i := by
      have h1 := congrFun hEq i
      dsimp [f, toBall, fromBall, Pi.sub_apply] at h1 ⊢
      have hsub : krawczykOp A Φ (fromBall u.1) i - krawczykOp A Φ (fromBall v.1) i =
          ∑ j, M i j * (w j * (u.1 j - v.1 j)) := by
        rw [h1]
        change ∑ j, M i j * ((x0 j + w j * u.1 j) - (x0 j + w j * v.1 j)) = _
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [← sub_div]
      congr 1
      change (krawczykOp A Φ (fromBall u.1) i - x0 i) - (krawczykOp A Φ (fromBall v.1) i - x0 i) = _
      linarith
    rw [Real.dist_eq, hcoord, abs_div, abs_of_pos hwi]
    calc |∑ j, M i j * (w j * (u.1 j - v.1 j))| / w i
        ≤ (∑ j, |M i j * (w j * (u.1 j - v.1 j))|) / w i :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hwi)
      _ = ∑ j, (|M i j| * (w j / w i)) * |u.1 j - v.1 j| := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [abs_mul, abs_mul, abs_of_pos (hw j)]
          field_simp [ne_of_gt hwi]
      _ ≤ ∑ j, (|M i j| * (w j / w i)) * dist u.1 v.1 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hnonneg : 0 ≤ |M i j| * (w j / w i) :=
            mul_nonneg (abs_nonneg _) (div_nonneg (le_of_lt (hw j)) (le_of_lt hwi))
          have hle : |u.1 j - v.1 j| ≤ dist u.1 v.1 := by
            simpa [Real.dist_eq] using dist_le_pi_dist u.1 v.1 j
          exact mul_le_mul_of_nonneg_left hle hnonneg
      _ = (∑ j, |M i j| * (w j / w i)) * dist u.1 v.1 := by rw [← Finset.sum_mul]
      _ ≤ (L : ℝ) * dist u.1 v.1 := mul_le_mul_of_nonneg_right (hBnd i) dist_nonneg
  have hContrWith : ContractingWith L f := ⟨hL, hf_lip⟩
  have _ : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have _ : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let ustar : B := hContrWith.fixedPoint f
  have hfix : f ustar = ustar := hContrWith.fixedPoint_isFixedPt
  have hK_iff_Phi : ∀ x, krawczykOp A Φ x = x ↔ Φ x = x := by
    intro x
    constructor
    · intro hK
      have h0 : A *ᵥ (x - Φ x) = 0 := by
        have := congrArg (fun z => x - z) hK
        simpa [krawczykOp] using this
      have h1 : x - Φ x = 0 := hA_inj (by simpa [Matrix.mulVec_zero] using h0)
      exact (sub_eq_zero.mp h1).symm
    · intro hP
      simp [krawczykOp, hP]
  refine ⟨fromBall ustar.1, hfrom_mem ustar.1 ustar.2, ?_, ?_⟩
  · apply (hK_iff_Phi _).mp
    have h1 : toBall (krawczykOp A Φ (fromBall ustar.1)) = ustar.1 := congrArg Subtype.val hfix
    have h2 := congrArg fromBall h1
    simpa [hfrom_to] using h2
  · intro y hy hPy
    have hKy : krawczykOp A Φ y = y := (hK_iff_Phi y).mpr hPy
    let uy : B := ⟨toBall y, hto_mem y hy⟩
    have hfuy : f uy = uy := by
      apply Subtype.ext
      change toBall (krawczykOp A Φ (fromBall (toBall y))) = toBall y
      rw [hfrom_to, hKy]
    have huy_eq : uy = ustar := hContrWith.fixedPoint_unique hfuy
    have hval : toBall y = ustar.1 := congrArg Subtype.val huy_eq
    have h3 := congrArg fromBall hval
    simpa [hfrom_to] using h3

end SupermarketRefrigCert
