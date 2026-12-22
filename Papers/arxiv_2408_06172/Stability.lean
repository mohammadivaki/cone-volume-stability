/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxiang Hu, Mohammad N. Ivaki,
   "Stability of the cone-volume measure with near constant density", arXiv:2408.06172v2,
   https://arxiv.org/abs/2408.06172, DOI: https://doi.org/10.1093/imrn/rnaf062. Original paper
   copyright (c) 2024–2025 the author(s). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

/-
Copyright (c) 2026 Formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalization contributors
-/
module

public import Papers.arxiv_2408_06172.Background
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare

/-!
# Quantitative $L^2$-Stability of the Cone-Volume Measure (Theorem 1.1 & Section 3)

Formalizes Proposition 3.2 (`\label{prop: basic est}`, lines `329`--`352`), Theorem 1.1
(`\label{s1:thm-stability}`, lines `259`--`270`, proof lines `354`--`402`), and Remark 3.3
(shifted unit ball sharpness computation, lines `404`--`420`) of Y. Hu and M. N. Ivaki,
*Stability of the cone-volume measure with near constant density* (`arXiv:2408.06172v2`,
*Int. Math. Res. Not. IMRN* **2025**, rnaf062).

## Main declarations

- **Pinching spread & dimensional constants**: `Papers.arxiv_2408_06172.coneVolumeRatioSpread`,
  `Papers.arxiv_2408_06172.capConst`, `Papers.arxiv_2408_06172.capConst_pos`,
  `Papers.arxiv_2408_06172.stabilityConst`, `Papers.arxiv_2408_06172.stabilityConst_pos`.
- **Proposition 3.2 (`\label{prop: basic est}`)**:
  `Papers.arxiv_2408_06172.mul_integral_norm_sq_gradient_shifted_le`.
- **Gradient & spherical-cap estimates**:
  `Papers.arxiv_2408_06172.mul_integral_norm_sq_mgradient_shifted_le`,
  `Papers.arxiv_2408_06172.sphereAvg_shifted_sub_avg_sq_le`,
  `Papers.arxiv_2408_06172.shifted_innerSupportFun_le_div_capConst_meanWidthHalf`,
  `Papers.arxiv_2408_06172.sphereAvg_shifted_sq_le`.
- **Theorem 1.1 (`\label{s1:thm-stability}`)**:
  `Papers.arxiv_2408_06172.l2Dist_normalizedBody_unitBall_sq_le`,
  `Papers.arxiv_2408_06172.l2Dist_normalizedBody_unitBall_le`,
  `Papers.arxiv_2408_06172.theorem_1_1_stability`.
- **Remark 3.3 (shifted unit ball sharpness)**:
  `Papers.arxiv_2408_06172.coneVolumeCentroid_vadd_unitBall`,
  `Papers.arxiv_2408_06172.shiftedBody_vadd_unitBall`,
  `Papers.arxiv_2408_06172.meanWidthHalf_vadd_unitBall`,
  `Papers.arxiv_2408_06172.normalizedBody_vadd_unitBall`,
  `Papers.arxiv_2408_06172.l2Dist_normalizedBody_vadd_unitBall`,
  `Papers.arxiv_2408_06172.coneVolumeRatioSpread_vadd_unitBall`,
  `Papers.arxiv_2408_06172.not_forall_l2Dist_le_rpow_of_one_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06172

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TauCeti.Probability Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private lemma sphere_val_ne_zero' {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma closedUnitBall_eq_closedBall (n : ℕ) :
    closedUnitBall (Euc n) = ConvexBody.closedBall (0 : Euc n) 1 zero_le_one :=
  SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm)

private lemma gaussCurvature_closedUnitBall_one {n : ℕ} (x : Sph n) :
    (closedUnitBall (Euc n)).gaussCurvature x = 1 := by
  rw [closedUnitBall_eq_closedBall, ConvexBody.gaussCurvature_closedBall_one]

/-- Fixed reference pole $e_0 \in \mathbb{S}^n$ used to define `capConst`. -/
def northPoleVec (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

/-- A linear isometry equivalence mapping any unit vector `w` to `northPoleVec n`. -/
private def sphereToNorthPole {n : ℕ} (w : Sph n) : Euc n ≃ₗᵢ[ℝ] Euc n :=
  if w.val = (northPoleVec n).val then LinearIsometryEquiv.refl ℝ (Euc n)
  else (ℝ ∙ (w.val - (northPoleVec n).val))ᗮ.reflection

private lemma sphereToNorthPole_apply {n : ℕ} (w : Sph n) :
    sphereToNorthPole w w.val = (northPoleVec n).val := by
  unfold sphereToNorthPole
  split_ifs with h
  · simpa using h
  · set u : Euc n := w.val - (northPoleVec n).val
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr h
    have hu_norm_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
    have hnw : ‖w.val‖ = 1 := norm_eq_of_mem_sphere w
    have hne : ‖(northPoleVec n).val‖ = 1 := norm_eq_of_mem_sphere (northPoleVec n)
    have hnorm_sq : ‖u‖ ^ 2 = 2 * (1 - ⟪w.val, (northPoleVec n).val⟫_ℝ) := by
      dsimp only [u]; rw [norm_sub_sq_real, hnw, hne]; ring
    have hinner : ⟪u, w.val⟫_ℝ = 1 - ⟪w.val, (northPoleVec n).val⟫_ℝ := by
      dsimp only [u]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hnw,
        real_inner_comm (northPoleVec n).val w.val]
      ring
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hcoeff : (2 : ℝ) * (⟪u, w.val⟫_ℝ / ‖u‖ ^ 2) = 1 := by
      rw [hinner, hnorm_sq]
      have hsub_ne : 1 - ⟪w.val, (northPoleVec n).val⟫_ℝ ≠ 0 := by
        intro hz; apply hu_norm_ne; rw [hnorm_sq, hz, mul_zero]
      field_simp [hsub_ne]
    dsimp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [two_smul, ← add_smul, ← two_mul, show w.val - (northPoleVec n).val = u from rfl, hcoeff,
      one_smul]
    simp only [u]; abel

private lemma sphereAvg_eq_integral_uniformSphere {n : ℕ} (φ : Sph n → ℝ) :
    sphereAvg φ = ∫ x : Sph n, φ x ∂uniformSphereMeasure (Euc n) := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hσ0 : σ univ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : σ univ ≠ ⊤ := measure_ne_top _ _
  rw [sphereAvg_def, uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, integral_const, smul_eq_mul, mul_one, Measure.real, div_eq_inv_mul]

private lemma integral_norm_sub_centroid_sq_mul_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    (∫ x : Sph n, ‖gradient K.innerSupportFun x.val - coneVolumeCentroid K‖ ^ 2 *
        coneVolumeDensity K x ∂σ) =
      (∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x ∂σ) -
        ‖∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ‖ ^ 2 /
          coneVolumeTotal K := by
  intro σ
  have hV_pos : 0 < coneVolumeTotal K := coneVolumeTotal_pos hK h0
  let c : Euc n := coneVolumeCentroid K
  let M : Euc n := ∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ
  have hc_eq : c = (coneVolumeTotal K)⁻¹ • M := coneVolumeCentroid_def K
  have hpt (x : Sph n) :
      ‖gradient K.innerSupportFun x.val - c‖ ^ 2 * coneVolumeDensity K x =
        (‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x -
          2 * ⟪c, coneVolumeDensity K x • gradient K.innerSupportFun x.val⟫_ℝ) +
          ‖c‖ ^ 2 * coneVolumeDensity K x := by
    have hsm : ⟪c, coneVolumeDensity K x • gradient K.innerSupportFun x.val⟫_ℝ =
        coneVolumeDensity K x * ⟪gradient K.innerSupportFun x.val, c⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    rw [norm_sub_sq_real, hsm]; ring
  have hint_sq : Integrable (fun x : Sph n ↦
      ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x) σ :=
    integrable_of_continuous_toSphere
      (((continuous_gradient_innerSupportFun_sphere hK).norm.pow 2).mul
        (continuous_coneVolumeDensity hK))
  have hint_wY : Integrable (fun x : Sph n ↦
      coneVolumeDensity K x • gradient K.innerSupportFun x.val) σ :=
    integrable_of_continuous_toSphere
      ((continuous_coneVolumeDensity hK).smul (continuous_gradient_innerSupportFun_sphere hK))
  have hint_in : Integrable (fun x : Sph n ↦
      2 * ⟪c, coneVolumeDensity K x • gradient K.innerSupportFun x.val⟫_ℝ) σ :=
    ((innerSL ℝ c).integrable_comp hint_wY).const_mul 2
  have hint_c : Integrable (fun x : Sph n ↦ ‖c‖ ^ 2 * coneVolumeDensity K x) σ :=
    (integrable_of_continuous_toSphere (continuous_coneVolumeDensity hK)).const_mul (‖c‖ ^ 2)
  have hcross : ∫ x : Sph n,
      ⟪c, coneVolumeDensity K x • gradient K.innerSupportFun x.val⟫_ℝ ∂σ =
      ‖M‖ ^ 2 / coneVolumeTotal K := by
    change ∫ x : Sph n, (innerSL ℝ c)
      (coneVolumeDensity K x • gradient K.innerSupportFun x.val) ∂σ = _
    rw [(innerSL ℝ c).integral_comp_comm hint_wY]
    change ⟪c, M⟫_ℝ = ‖M‖ ^ 2 / coneVolumeTotal K
    rw [hc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  have hnorm_c : ‖c‖ ^ 2 * coneVolumeTotal K = ‖M‖ ^ 2 / coneVolumeTotal K := by
    rw [hc_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le), mul_pow, inv_pow]
    field_simp [hV_pos.ne']
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun x ↦ ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x -
        2 * ⟪c, coneVolumeDensity K x • gradient K.innerSupportFun x.val⟫_ℝ)
      (g := fun x ↦ ‖c‖ ^ 2 * coneVolumeDensity K x) (hint_sq.sub hint_in) hint_c,
    integral_sub (f := fun x ↦ ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x)
      (g := fun x ↦ 2 * ⟪c, coneVolumeDensity K x • gradient K.innerSupportFun x.val⟫_ℝ)
      hint_sq hint_in,
    integral_const_mul, integral_const_mul, hcross, ← coneVolumeTotal_def]
  change (∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x ∂σ) -
      2 * (‖M‖ ^ 2 / coneVolumeTotal K) + ‖c‖ ^ 2 * coneVolumeTotal K = _
  rw [hnorm_c]; ring

end Helpers

/-! ### Section 1: Pinching spread, dimensional constants, and Proposition 3.2 -/

section Proposition32

variable {n : ℕ}

/-- The relative pinching spread $\frac{\max (h / \mathcal{K})}{\min (h / \mathcal{K})} - 1$
appearing in Theorem 1.1. -/
def coneVolumeRatioSpread (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  sSup (Set.range (coneVolumeDensity K)) / sInf (Set.range (coneVolumeDensity K)) - 1

/-- Definitional unfolding of `coneVolumeRatioSpread`. -/
theorem coneVolumeRatioSpread_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    coneVolumeRatioSpread K =
      sSup (Set.range (coneVolumeDensity K)) / sInf (Set.range (coneVolumeDensity K)) - 1 := (rfl)

/-- Explicit dimensional constant $c_1(n) = \frac{1}{2} \mu_{\mathbb{S}^n}(\{x : \langle x, e_0
\rangle \ge 1/2\})$ from Eq. `(3.11)` (`\eqref{s1:lower-bound-width}`). -/
def capConst (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ}).toReal

/-- Definitional unfolding of `capConst`. -/
theorem capConst_def (n : ℕ) :
    capConst n = (1 / 2 : ℝ) * (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ}).toReal := (rfl)

/-- Explicit stability constant $\gamma(n) = ((n + 1)^{1/2} c_1(n))^{-1}$ for Theorem 1.1. -/
def stabilityConst (n : ℕ) : ℝ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ) * capConst n)⁻¹

/-- Definitional unfolding of `stabilityConst`. -/
theorem stabilityConst_def (n : ℕ) :
    stabilityConst n = (Real.sqrt ((n + 1 : ℕ) : ℝ) * capConst n)⁻¹ := (rfl)

/-- Strict positivity $0 < c_1(n)$ for every $n \in \mathbb{N}$. -/
theorem capConst_pos (n : ℕ) : 0 < capConst n := by
  rw [capConst_def]
  let U : Set (Sph n) := {x : Sph n | (1 / 2 : ℝ) < ⟪x.val, (northPoleVec n).val⟫_ℝ}
  have hopen : IsOpen U :=
    isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)
  have hmem : northPoleVec n ∈ U := by
    change (1 / 2 : ℝ) < ⟪(northPoleVec n).val, (northPoleVec n).val⟫_ℝ
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (northPoleVec n)]
    norm_num
  have hpos_open : 0 < uniformSphereMeasure (Euc n) U := by
    rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (hopen.measure_pos (volume : Measure (Euc n)).toSphere ⟨northPoleVec n, hmem⟩).ne'
  have hsub : U ⊆ {x : Sph n | (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ} :=
    fun _ (hx : (1 / 2 : ℝ) < _) ↦ le_of_lt hx
  have hpos_closed : 0 < uniformSphereMeasure (Euc n)
      {x : Sph n | (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ} :=
    hpos_open.trans_le (measure_mono hsub)
  have hne_top : uniformSphereMeasure (Euc n)
      {x : Sph n | (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ} ≠ ⊤ := measure_ne_top _ _
  exact mul_pos (by norm_num) (ENNReal.toReal_pos hpos_closed.ne' hne_top)

/-- Upper bound $c_1(n) \le 1/2$. -/
theorem capConst_le_half (n : ℕ) : capConst n ≤ 1 / 2 := by
  rw [capConst_def]
  have hle : (uniformSphereMeasure (Euc n)
      {x : Sph n | (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ}).toReal ≤ 1 := by
    have hprob : uniformSphereMeasure (Euc n)
        {x : Sph n | (1 / 2 : ℝ) ≤ ⟪x.val, (northPoleVec n).val⟫_ℝ} ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hprob)
  linarith

/-- Strict positivity $0 < \gamma(n)$ for every $n \in \mathbb{N}$. -/
theorem stabilityConst_pos (n : ℕ) : 0 < stabilityConst n := by
  rw [stabilityConst_def]
  exact inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) (capConst_pos n))

/-- **Proposition 3.2** (`\label{prop: basic est}`, lines `329`--`352`):
if $0 < m \le h / \mathcal{K} \le M$ on $\mathbb{S}^n$, then
$$n \int_{\mathbb{S}^n} \|D\tilde{h}\|^2\, d\theta \le
  \frac{M}{m} \int_{\mathbb{S}^n} \tilde{h}(\bar{\Delta}\tilde{h} + n \tilde{h})\, d\theta.$$ -/
theorem mul_integral_norm_sq_gradient_shifted_le (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {m M : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, m ≤ coneVolumeDensity K x)
    (hM : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, coneVolumeDensity K x ≤ M) :
    (n : ℝ) * (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (M / m) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (shiftedBody K).innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
  have h31 := mul_integral_norm_sq_gradient_coneVolume_le hK hK3 h0
  have hvar := integral_norm_sub_centroid_sq_mul_eq hK h0
  -- Rewrite Eq. (3.2) and Eq. (3.5)
  have hstep1 :
      (n : ℝ) * (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 *
          coneVolumeDensity K x ∂σ) ≤
        ∫ x : Sph n, K.innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) *
          coneVolumeDensity K x ∂σ := by
    have hlhs_eq :
        (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 *
            coneVolumeDensity K x ∂σ) =
          ∫ x : Sph n, ‖gradient K.innerSupportFun x.val - coneVolumeCentroid K‖ ^ 2 *
            coneVolumeDensity K x ∂σ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [gradient_innerSupportFun_shiftedBody hK (sphere_val_ne_zero' x)])
    have hrhs_eq :
        (∫ x : Sph n, K.innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * (shiftedBody K).innerSupportFun x.val) *
            coneVolumeDensity K x ∂σ) =
          ∫ x : Sph n, K.innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.val) *
            coneVolumeDensity K x ∂σ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [laplaceBeltrami_add_shiftedBody_eq hK x])
    rw [hlhs_eq, hrhs_eq, hvar]
    have hmul : (n : ℝ) *
        ((∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x ∂σ) -
          ‖∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ‖ ^ 2 /
            coneVolumeTotal K) =
        (n : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 *
            coneVolumeDensity K x ∂σ) -
          (n : ℝ) * ‖∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ‖ ^ 2 /
            coneVolumeTotal K := by ring
    rw [hmul]
    linarith
  -- Bound coneVolumeDensity below by m on LHS and above by M on RHS
  have hlhs_lb :
      m * (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 ∂σ) ≤
        ∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 *
          coneVolumeDensity K x ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_of_continuous_toSphere
        (continuous_const.mul ((continuous_gradient_innerSupportFun_sphere hKtilde).norm.pow 2)))
      (integrable_of_continuous_toSphere
        (((continuous_gradient_innerSupportFun_sphere hKtilde).norm.pow 2).mul
          (continuous_coneVolumeDensity hK))) fun x ↦ ?_
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (hm x) (sq_nonneg _)
  have hrhs_ub :
      (∫ x : Sph n, K.innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) *
          coneVolumeDensity K x ∂σ) ≤
        M * ∫ x : Sph n, K.innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_of_continuous_toSphere
        (((contMDiff_innerSupportFun_sphere hK).continuous.mul
          (continuous_laplaceBeltrami_add hKtilde)).mul (continuous_coneVolumeDensity hK)))
      (integrable_of_continuous_toSphere
        (continuous_const.mul ((contMDiff_innerSupportFun_sphere hK).continuous.mul
          (continuous_laplaceBeltrami_add hKtilde)))) fun x ↦ ?_
    have hnn : 0 ≤ K.innerSupportFun x.val *
        (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * (shiftedBody K).innerSupportFun x.val) := by
      rw [laplaceBeltrami_add_shiftedBody_eq hK x]
      exact mul_nonneg (innerSupportFun_pos_of_zero_mem_interior h0 x).le
        (laplaceBeltrami_add_pos hn hK x).le
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x) hnn
  -- Eq. (3.6) equality: replace h by tilde h using self-adjointness of Δ + n
  have hrhs_eq_tilde :
      (∫ x : Sph n, K.innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ) =
        ∫ x : Sph n, (shiftedBody K).innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ := by
    let c := coneVolumeCentroid K
    let L (x : Sph n) : ℝ :=
      laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
        (n : ℝ) * (shiftedBody K).innerSupportFun x.val
    have hsplit (x : Sph n) :
        K.innerSupportFun x.val * L x =
          (shiftedBody K).innerSupportFun x.val * L x + ⟪c, x.val⟫_ℝ * L x := by
      have hsub := innerSupportFun_shiftedBody K x.val
      have : K.innerSupportFun x.val = (shiftedBody K).innerSupportFun x.val + ⟪c, x.val⟫_ℝ := by
        linarith
      rw [this]; ring
    have hint1 : Integrable (fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val * L x) σ :=
      integrable_of_continuous_toSphere
        ((contMDiff_innerSupportFun_sphere hKtilde).continuous.mul
          (continuous_laplaceBeltrami_add hKtilde))
    have hint2 : Integrable (fun x : Sph n ↦ ⟪c, x.val⟫_ℝ * L x) σ :=
      integrable_of_continuous_toSphere
        ((continuous_const.inner continuous_subtypeVal).mul
          (continuous_laplaceBeltrami_add hKtilde))
    have hzero : ∫ x : Sph n, ⟪c, x.val⟫_ℝ * L x ∂σ = 0 := by
      have hexp (x : Sph n) :
          ⟪c, x.val⟫_ℝ * L x =
            ⟪c, x.val⟫_ℝ *
              laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (⟪c, x.val⟫_ℝ * (shiftedBody K).innerSupportFun x.val) := by
        dsimp only [L]; ring
      have hcont_lap : Continuous (fun x : Sph n ↦
          laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x) := by
        have heq : (fun x : Sph n ↦
            laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x) =
            fun x : Sph n ↦ L x - (n : ℝ) * (shiftedBody K).innerSupportFun x.val :=
          funext fun x ↦ by dsimp only [L]; ring
        rw [heq]
        exact (continuous_laplaceBeltrami_add hKtilde).sub
          (continuous_const.mul (contMDiff_innerSupportFun_sphere hKtilde).continuous)
      have hiA : Integrable (fun x : Sph n ↦
          ⟪c, x.val⟫_ℝ *
            laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x) σ :=
        integrable_of_continuous_toSphere
          ((continuous_const.inner continuous_subtypeVal).mul hcont_lap)
      have hiB : Integrable (fun x : Sph n ↦
          (n : ℝ) * (⟪c, x.val⟫_ℝ * (shiftedBody K).innerSupportFun x.val)) σ :=
        integrable_of_continuous_toSphere
          (continuous_const.mul ((continuous_const.inner continuous_subtypeVal).mul
            (contMDiff_innerSupportFun_sphere hKtilde).continuous))
      have hlap_eq (x : Sph n) :
          laplaceBeltrami (𝓡 n) (fun y : Sph n ↦ ⟪c, y.val⟫_ℝ) x = -((n : ℝ) * ⟪c, x.val⟫_ℝ) :=
        eq_neg_of_add_eq_zero_left (laplaceBeltrami_inner_add_eq_zero c x)
      have hsymm := integral_mul_laplaceBeltrami_toSphere_symm
        ((contMDiff_height_sphere c).of_le (by simp))
        (contMDiff_innerSupportFun_sphere hKtilde)
      change (∫ x : Sph n, ⟪c, x.val⟫_ℝ *
            laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x ∂σ) =
          ∫ x : Sph n, laplaceBeltrami (𝓡 n) (fun y : Sph n ↦ ⟪c, y.val⟫_ℝ) x *
            (shiftedBody K).innerSupportFun x.val ∂σ at hsymm
      rw [integral_congr_ae (.of_forall hexp), integral_add hiA hiB, hsymm]
      have hiA' : Integrable (fun x : Sph n ↦
          laplaceBeltrami (𝓡 n) (fun y : Sph n ↦ ⟪c, y.val⟫_ℝ) x *
            (shiftedBody K).innerSupportFun x.val) σ :=
        integrable_of_continuous_toSphere
          (((continuous_const.mul
              (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal)).neg).congr
            (fun x ↦ (hlap_eq x).symm) |>.mul (contMDiff_innerSupportFun_sphere hKtilde).continuous)
      rw [← integral_add hiA' hiB]
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [hlap_eq x]
      ring
    rw [integral_congr_ae (.of_forall hsplit), integral_add hint1 hint2, hzero, add_zero]
  -- Combine bounds and divide by m > 0
  have hcomb :
      m * ((n : ℝ) * (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 ∂σ)) ≤
        M * (∫ x : Sph n, (shiftedBody K).innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ) := by
    calc m * ((n : ℝ) * (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 ∂σ))
        = (n : ℝ) * (m * ∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 ∂σ) := by
          ring
      _ ≤ (n : ℝ) * (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 *
            coneVolumeDensity K x ∂σ) :=
          mul_le_mul_of_nonneg_left hlhs_lb (Nat.cast_nonneg n)
      _ ≤ ∫ x : Sph n, K.innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * (shiftedBody K).innerSupportFun x.val) *
            coneVolumeDensity K x ∂σ := hstep1
      _ ≤ M * ∫ x : Sph n, K.innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ := hrhs_ub
      _ = M * ∫ x : Sph n, (shiftedBody K).innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ := by rw [hrhs_eq_tilde]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hm_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul, ← mul_assoc, inv_mul_eq_div] at hdiv
  exact hdiv

end Proposition32

/-! ### Section 2: Gradient estimate, spherical cap bound, and Theorem 1.1 -/

section Theorem11

variable {n : ℕ}

/-- **Eq. `(3.6)`** (`\label{s1:stability-estimate}`, line `360`):
under $0 < m \le h/\mathcal{K} \le M$ with $\varepsilon := M / m - 1$,
$$(n + 1 + \varepsilon) \int_{\mathbb{S}^n} \|\bar{\nabla}\tilde{h}\|^2\, d\theta \le
  n \varepsilon \int_{\mathbb{S}^n} \tilde{h}^2\, d\theta.$$ -/
theorem mul_integral_norm_sq_mgradient_shifted_le (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {m M : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, m ≤ coneVolumeDensity K x)
    (hM : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, coneVolumeDensity K x ≤ M) :
    ((n : ℝ) + 1 + (M / m - 1)) *
        (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (n : ℝ) * (M / m - 1) *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (shiftedBody K).innerSupportFun x.val ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
  have hprop := mul_integral_norm_sq_gradient_shifted_le hn hK hK3 h0 hm_pos hm hM
  have hint_sq : Integrable (fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val ^ 2) σ :=
    integrable_of_continuous_toSphere ((contMDiff_innerSupportFun_sphere hKtilde).continuous.pow 2)
  have hint_grad : Integrable (fun x : Sph n ↦
      ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2) σ :=
    integrable_of_continuous_toSphere (continuous_norm_sq_mgradient_innerSupportFun hKtilde)
  have hlhs :
      (∫ x : Sph n, ‖gradient (shiftedBody K).innerSupportFun x.val‖ ^ 2 ∂σ) =
        (∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂σ) +
          ∫ x : Sph n,
            ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 ∂σ := by
    rw [← integral_add hint_sq hint_grad]
    exact integral_congr_ae (.of_forall fun x ↦ norm_gradient_innerSupportFun_sq_eq hKtilde x)
  have hcont_lap : Continuous (fun x : Sph n ↦
      laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x) := by
    have heq : (fun x : Sph n ↦
        laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x) =
        fun x : Sph n ↦ (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * (shiftedBody K).innerSupportFun x.val) -
          (n : ℝ) * (shiftedBody K).innerSupportFun x.val := funext fun x ↦ by ring
    rw [heq]
    exact (continuous_laplaceBeltrami_add hKtilde).sub
      (continuous_const.mul (contMDiff_innerSupportFun_sphere hKtilde).continuous)
  have hrhs :
      (∫ x : Sph n, (shiftedBody K).innerSupportFun x.val *
          (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
            (n : ℝ) * (shiftedBody K).innerSupportFun x.val) ∂σ) =
        -(∫ x : Sph n,
            ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 ∂σ) +
          (n : ℝ) * (∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂σ) := by
    have hsplit (x : Sph n) :
        (shiftedBody K).innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * (shiftedBody K).innerSupportFun x.val) =
          (shiftedBody K).innerSupportFun x.val *
            laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * (shiftedBody K).innerSupportFun x.val ^ 2 := by ring
    have hibp := integral_mul_laplaceBeltrami_toSphere
      ((contMDiff_innerSupportFun_sphere hKtilde).of_le one_le_two)
      (contMDiff_innerSupportFun_sphere hKtilde)
    change (∫ x : Sph n, (shiftedBody K).innerSupportFun x.val *
          laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x ∂σ) =
        -∫ x : Sph n, ⟪mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x,
          mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x⟫_ℝ ∂σ at hibp
    rw [integral_congr_ae (.of_forall hsplit),
      integral_add
        (f := fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val *
          laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x)
        (integrable_of_continuous_toSphere
          ((contMDiff_innerSupportFun_sphere hKtilde).continuous.mul hcont_lap))
        (hint_sq.const_mul (n : ℝ)),
      integral_const_mul, hibp]
    congr 2
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
  rw [hlhs, hrhs] at hprop
  linarith

/-- Variance estimate from combining Eq. `(3.6)` with the spherical Poincaré inequality
Eq. `(3.7)` (lines `364`--`374`):
$$\fint_{\mathbb{S}^n} \bigl(\tilde{h} - \fint \tilde{h}\bigr)^2\, d\theta \le
  \frac{M / m - 1}{n + 1} \fint_{\mathbb{S}^n} \tilde{h}^2\, d\theta.$$ -/
theorem sphereAvg_shifted_sub_avg_sq_le (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {m M : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, m ≤ coneVolumeDensity K x)
    (hM : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, coneVolumeDensity K x ≤ M) :
    sphereAvg (fun x ↦ ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2) ≤
      ((M / m - 1) / ((n + 1 : ℕ) : ℝ)) *
        sphereAvg (fun x ↦ (shiftedBody K).innerSupportFun x.val ^ 2) := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
  have hε_nn : 0 ≤ M / m - 1 := by
    have hmM : m ≤ M := (hm (northPoleVec n)).trans (hM (northPoleVec n))
    have : 1 ≤ M / m := (one_le_div hm_pos).mpr hmM
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgrad := mul_integral_norm_sq_mgradient_shifted_le hn hK hK3 h0 hm_pos hm hM
  have hpoinc := ConvexBody.poincare_sphere_sub_avg_le hn
    (contMDiff_innerSupportFun_sphere hKtilde)
  have havg_eq :
      (∫ v : Sph n, (shiftedBody K).innerSupportFun v.val ∂σ) /
          (∫ _ : Sph n, (1 : ℝ) ∂σ) = meanWidthHalf K := by
    rw [← meanWidthHalf_shiftedBody_eq hK, meanWidthHalf_def, sphereAvg_def]
  change (n : ℝ) * (∫ x : Sph n,
      ((shiftedBody K).innerSupportFun x.val -
        (∫ v : Sph n, (shiftedBody K).innerSupportFun v.val ∂σ) /
          (∫ _ : Sph n, (1 : ℝ) ∂σ)) ^ 2 ∂σ) ≤ _ at hpoinc
  rw [havg_eq] at hpoinc
  have hden_ge : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 + (M / m - 1) := by push_cast; linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 + (M / m - 1) := by positivity
  have hcomb :
      ((n + 1 : ℕ) : ℝ) * ((n : ℝ) *
          ∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ) ≤
        (n : ℝ) * (M / m - 1) * ∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂σ := by
    have hnn_int : 0 ≤ (n : ℝ) *
        ∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ :=
      mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
    calc ((n + 1 : ℕ) : ℝ) * ((n : ℝ) *
            ∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ)
        ≤ ((n : ℝ) + 1 + (M / m - 1)) * ((n : ℝ) *
            ∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ) :=
          mul_le_mul_of_nonneg_right hden_ge hnn_int
      _ ≤ ((n : ℝ) + 1 + (M / m - 1)) * (∫ x : Sph n,
            ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 ∂σ) :=
          mul_le_mul_of_nonneg_left hpoinc hden_pos.le
      _ ≤ (n : ℝ) * (M / m - 1) * ∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂σ := hgrad
  have hcancel :
      ((n + 1 : ℕ) : ℝ) *
          (∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ) ≤
        (M / m - 1) * ∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂σ := by
    have : (n : ℝ) * (((n + 1 : ℕ) : ℝ) *
        ∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ) ≤
        (n : ℝ) * ((M / m - 1) * ∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂σ) := by
      linarith
    exact le_of_mul_le_mul_left this hn_pos
  have hvol_pos : 0 < ∫ _ : Sph n, (1 : ℝ) ∂σ := integral_one_toSphere_pos n
  rw [sphereAvg_def, sphereAvg_def]
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hvol_pos (mul_pos hn1_pos hvol_pos)]
  have : (∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ) *
      (((n + 1 : ℕ) : ℝ) * ∫ _ : Sph n, (1 : ℝ) ∂σ) =
      (((n + 1 : ℕ) : ℝ) *
        ∫ x : Sph n, ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2 ∂σ) *
        ∫ _ : Sph n, (1 : ℝ) ∂σ := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hcancel hvol_pos.le

/-- **Spherical-cap width lower bound** (`\label{s1:lower-bound-width}`, lines `385`--`393`):
for every $x \in \mathbb{S}^n$,
$$c_1(n)\, \tilde{h}(x) \le \fint_{\mathbb{S}^n} h\, d\theta.$$
Equivalently, $\max_{\mathbb{S}^n} \tilde{h} \le c_1(n)^{-1} \fint h\, d\theta$ and
$h_{\bar{K}} \le c_1(n)^{-1}$. -/
theorem shifted_innerSupportFun_le_div_capConst_meanWidthHalf
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (shiftedBody K).innerSupportFun x.val ≤ meanWidthHalf K / capConst n := by
  have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
  have hnn : ∀ u : Sph n, 0 ≤ (shiftedBody K).innerSupportFun u.val :=
    innerSupportFun_shiftedBody_nonneg hK h0
  -- Choose y₀ ∈ shiftedBody K maximizing ‖y‖
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    (shiftedBody K).isCompact.exists_isMaxOn (shiftedBody K).nonempty continuous_norm.continuousOn
  have hle_y₀ (u : Sph n) : (shiftedBody K).innerSupportFun u.val ≤ ‖y₀‖ := by
    rw [ConvexBody.innerSupportFun_le_iff]
    intro y hy
    calc ⟪y, u.val⟫_ℝ ≤ ‖y‖ * ‖u.val‖ := real_inner_le_norm y u.val
      _ = ‖y‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ ‖y₀‖ := hy₀_max hy
  -- Handle ‖y₀‖ = 0 trivially
  by_cases hy₀ : y₀ = 0
  · have hzero : (shiftedBody K).innerSupportFun x.val ≤ 0 := by
      simpa [hy₀] using hle_y₀ x
    exact hzero.trans (div_nonneg (meanWidthHalf_pos hK h0).le (capConst_pos n).le)
  -- Otherwise w = y₀ / ‖y₀‖ ∈ S^n and tilde h(u) ≥ ⟪u, w⟫ * ‖y₀‖
  let w : Sph n := ⟨‖y₀‖⁻¹ • y₀, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hy₀).ne'])⟩
  have hlower (u : Sph n) : ⟪u.val, w.val⟫_ℝ * ‖y₀‖ ≤ (shiftedBody K).innerSupportFun u.val := by
    have hsm : ‖y₀‖ • w.val = y₀ := by
      simp [w, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hy₀).ne']
    have hin := (shiftedBody K).inner_le_innerSupportFun u.val hy₀_mem
    rw [← hsm, real_inner_smul_left, real_inner_comm] at hin
    linarith
  -- Integrate over the spherical cap C_w = {u | 1/2 ≤ ⟪u, w⟫}
  set μ : Measure (Sph n) := uniformSphereMeasure (Euc n)
  let Cw : Set (Sph n) := {u : Sph n | (1 / 2 : ℝ) ≤ ⟪u.val, w.val⟫_ℝ}
  let C0 : Set (Sph n) := {u : Sph n | (1 / 2 : ℝ) ≤ ⟪u.val, (northPoleVec n).val⟫_ℝ}
  have hCw_meas : MeasurableSet Cw :=
    (isClosed_le continuous_const (continuous_subtypeVal.inner continuous_const)).measurableSet
  have hC0_meas : MeasurableSet C0 :=
    (isClosed_le continuous_const (continuous_subtypeVal.inner continuous_const)).measurableSet
  have hμ_eq : μ Cw = μ C0 := by
    let L := sphereToNorthPole w
    let φ : Sph n → Sph n := Subtype.map L fun z hz ↦ by simpa using hz
    have hpre : φ ⁻¹' C0 = Cw := by
      ext u
      simp only [mem_preimage, C0, Cw, mem_ofPred_eq, φ, Subtype.map_coe]
      rw [← sphereToNorthPole_apply w, L.inner_map_map]
    have hmap := L.map_uniformSphereMeasure
    have hmeas_φ : AEMeasurable φ μ :=
      (L.continuous.measurable.subtype_map _).aemeasurable
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hmeas_φ hC0_meas, hmap]
  have hmean_ge : capConst n * ‖y₀‖ ≤ meanWidthHalf K := by
    rw [← meanWidthHalf_shiftedBody_eq hK, meanWidthHalf_def, sphereAvg_eq_integral_uniformSphere]
    have hint : Integrable (fun u : Sph n ↦ (shiftedBody K).innerSupportFun u.val) μ :=
      ((contMDiff_innerSupportFun_sphere hKtilde).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ _u in Cw, ((1 / 2 : ℝ) * ‖y₀‖) ∂μ) ≤
        ∫ u in Cw, (shiftedBody K).innerSupportFun u.val ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Cw))
        hint.integrableOn hCw_meas fun u hu ↦ ?_
      exact (mul_le_mul_of_nonneg_right hu (norm_nonneg y₀)).trans (hlower u)
    have h2 : (∫ u in Cw, (shiftedBody K).innerSupportFun u.val ∂μ) ≤
        ∫ u : Sph n, (shiftedBody K).innerSupportFun u.val ∂μ :=
      setIntegral_le_integral hint (.of_forall hnn)
    have hconst : (∫ _u in Cw, ((1 / 2 : ℝ) * ‖y₀‖) ∂μ) = capConst n * ‖y₀‖ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hμ_eq, capConst_def]; ring
    linarith
  rw [le_div_iff₀ (capConst_pos n)]
  calc (shiftedBody K).innerSupportFun x.val * capConst n
      ≤ ‖y₀‖ * capConst n := mul_le_mul_of_nonneg_right (hle_y₀ x) (capConst_pos n).le
    _ = capConst n * ‖y₀‖ := mul_comm _ _
    _ ≤ meanWidthHalf K := hmean_ge

/-- **$L^2$-to-$L^1$ reverse bound for $\tilde{h}$** (Section 3, Eq. `(3.12)`, line `396`):
$$\fint_{\mathbb{S}^n} \tilde{h}^2\, d\theta \le c_1(n)^{-2} \Bigl(\fint_{\mathbb{S}^n} h\,
d\theta\Bigr)^2.$$ -/
theorem sphereAvg_shifted_sq_le
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    sphereAvg (fun x ↦ (shiftedBody K).innerSupportFun x.val ^ 2) ≤
      (capConst n)⁻¹ ^ 2 * meanWidthHalf K ^ 2 := by
  have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
  rw [sphereAvg_eq_integral_uniformSphere]
  set μ : Measure (Sph n) := uniformSphereMeasure (Euc n)
  have hle : (∫ x : Sph n, (shiftedBody K).innerSupportFun x.val ^ 2 ∂μ) ≤
      ∫ _x : Sph n, (meanWidthHalf K / capConst n) ^ 2 ∂μ := by
    refine integral_mono
      (((contMDiff_innerSupportFun_sphere hKtilde).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const _) fun x ↦ ?_
    have hnn := innerSupportFun_shiftedBody_nonneg hK h0 x
    have hub := shifted_innerSupportFun_le_div_capConst_meanWidthHalf hK h0 x
    exact pow_le_pow_left₀ hnn hub 2
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    div_eq_inv_mul, mul_pow] at hle
  exact hle

/-- **Eq. `(3.13)`** (`\label{s1:quantitative-estimate}`, line `400`):
$$\delta_2(\bar{K}, B)^2 \le \frac{1}{(n + 1)\, c_1(n)^2}
  \left(\frac{\max (h / \mathcal{K})}{\min (h / \mathcal{K})} - 1\right).$$ -/
theorem l2Dist_normalizedBody_unitBall_sq_le (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    l2Dist (normalizedBody K) (closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) ^ 2 ≤
      coneVolumeRatioSpread K / (((n + 1 : ℕ) : ℝ) * capConst n ^ 2) := by
  have : Nonempty (Sph n) := ⟨northPoleVec n⟩
  let S : Set ℝ := Set.range (coneVolumeDensity K)
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_comp : IsCompact S := isCompact_range (continuous_coneVolumeDensity hK)
  let m : ℝ := sInf S
  let M : ℝ := sSup S
  have hm_mem : m ∈ S := hS_comp.sInf_mem hS_ne
  obtain ⟨xm, hxm⟩ := hm_mem
  have hm_pos : 0 < m := by rw [← hxm]; exact coneVolumeDensity_pos hK h0 xm
  have hm_le : ∀ x : Sph n, m ≤ coneVolumeDensity K x := fun x ↦
    csInf_le hS_comp.bddBelow ⟨x, rfl⟩
  have hM_ge : ∀ x : Sph n, coneVolumeDensity K x ≤ M := fun x ↦
    le_csSup hS_comp.bddAbove ⟨x, rfl⟩
  have hvar := sphereAvg_shifted_sub_avg_sq_le hn hK hK3 h0 hm_pos hm_le hM_ge
  have hrev := sphereAvg_shifted_sq_le hK h0
  have hμ_pos : 0 < meanWidthHalf K := meanWidthHalf_pos hK h0
  have hε_nn : 0 ≤ M / m - 1 := by
    have hmM : m ≤ M := (hm_le (northPoleVec n)).trans (hM_ge (northPoleVec n))
    linarith [(one_le_div hm_pos).mpr hmM]
  have hl2_sq :
      l2Dist (normalizedBody K) (closedUnitBall (Euc n)) ^ 2 =
        sphereAvg (fun x ↦ ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2) /
          meanWidthHalf K ^ 2 := by
    rw [l2Dist_def, Real.sq_sqrt (by
      rw [sphereAvg_eq_integral_uniformSphere]; exact integral_nonneg fun _ ↦ sq_nonneg _),
      sphereAvg_eq_integral_uniformSphere, sphereAvg_eq_integral_uniformSphere, ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [innerSupportFun_normalizedBody hK h0 x.val, innerSupportFun_closedUnitBall,
      norm_eq_of_mem_sphere x]
    field_simp [hμ_pos.ne']
  rw [hl2_sq, coneVolumeRatioSpread_def]
  have hstep :
      sphereAvg (fun x ↦ ((shiftedBody K).innerSupportFun x.val - meanWidthHalf K) ^ 2) ≤
        ((M / m - 1) / ((n + 1 : ℕ) : ℝ)) * ((capConst n)⁻¹ ^ 2 * meanWidthHalf K ^ 2) :=
    hvar.trans (mul_le_mul_of_nonneg_left hrev (div_nonneg hε_nn (by positivity)))
  have hdiv := div_le_div_of_nonneg_right hstep (sq_nonneg (meanWidthHalf K))
  refine hdiv.trans_eq ?_
  have hc_ne : capConst n ≠ 0 := (capConst_pos n).ne'
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [m, M, S]
  field_simp [hμ_pos.ne', hc_ne, hn1_ne, hm_pos.ne']

/-- **Theorem 1.1** (`\label{s1:thm-stability}`, explicit-constant form, lines `259`--`270`):
for `1 ≤ n` and any smooth, strictly convex body `K` in $\mathbb{R}^{n+1}$ with
$0 \in \mathrm{int}(K)$ (no smallness assumption required),
$$\delta_2(\bar{K}, B) \le \gamma(n) \left(\frac{\max (h / \mathcal{K})}{\min (h / \mathcal{K})}
  - 1\right)^{1/2}.$$ -/
theorem l2Dist_normalizedBody_unitBall_le (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    l2Dist (normalizedBody K) (closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      stabilityConst n * Real.sqrt (coneVolumeRatioSpread K) := by
  have hsq := l2Dist_normalizedBody_unitBall_sq_le hn hK.isC2Plus
    (hK.contDiffOn_of_le (by simp)) h0
  have hlhs_nn : 0 ≤ l2Dist (normalizedBody K) (closedUnitBall (Euc n)) := by
    rw [l2Dist_def]; exact Real.sqrt_nonneg _
  have hsr := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hlhs_nn, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (capConst_pos n).le] at hsr
  simpa only [stabilityConst_def, div_eq_inv_mul] using hsr

/-- **Theorem 1.1** (`\label{s1:thm-stability}`, existential dimensional constant form):
there exists $\gamma > 0$ depending only on $n$ such that for every smooth, strictly convex body
$K$ in $\mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$,
$$\delta_2(\bar{K}, B) \le \gamma \left(\frac{\max (h / \mathcal{K})}{\min (h / \mathcal{K})}
  - 1\right)^{1/2}.$$ -/
theorem theorem_1_1_stability (hn : 1 ≤ n) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))),
      K.IsSmoothStrictlyConvex →
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      l2Dist (normalizedBody K) (closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) ≤
        γ * Real.sqrt (coneVolumeRatioSpread K) :=
  ⟨stabilityConst n, stabilityConst_pos n, fun _ hK h0 ↦
    l2Dist_normalizedBody_unitBall_le hn hK h0⟩

end Theorem11

/-! ### Section 3: Remark 3.3 (Shifted unit ball sharpness computation, lines `404`--`420`) -/

section Remark33

variable {n : ℕ}

private lemma innerSupportFun_vadd_unitBall (w z : Euc n) :
    (w +ᵥ closedUnitBall (Euc n)).innerSupportFun z = ‖z‖ + ⟪w, z⟫_ℝ := by
  rw [innerSupportFun_vadd, innerSupportFun_closedUnitBall, add_comm]

private lemma gradient_innerSupportFun_vadd_unitBall (w : Euc n) {z : Euc n} (hz : z ≠ 0) :
    gradient (w +ᵥ closedUnitBall (Euc n)).innerSupportFun z = w + ‖z‖⁻¹ • z := by
  have heq : (w +ᵥ closedUnitBall (Euc n)).innerSupportFun = fun y : Euc n ↦ ⟪w, y⟫_ℝ + ‖y‖ :=
    funext fun y ↦ by rw [innerSupportFun_vadd, innerSupportFun_closedUnitBall]
  rw [heq]
  have h1 : HasGradientAt (fun y : Euc n ↦ ⟪w, y⟫_ℝ) w z := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ w).hasFDerivAt
  have h2 : HasGradientAt (fun y : Euc n ↦ ‖y‖) (‖z‖⁻¹ • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_pos_iff.mpr hz).ne')).comp_hasFDerivAt
      z hsq
    have hfun : ((fun x : ℝ ↦ Real.sqrt x) ∘ fun x : Euc n ↦ ‖x‖ ^ 2) = fun y ↦ ‖y‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [hfun] at hsqrt
    refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hnz : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
    simp [Real.sqrt_sq (norm_nonneg z)]
    field_simp [hnz]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by
    rw [map_add]; exact h1.hasFDerivAt.add h2.hasFDerivAt)).gradient

private lemma coneVolumeDensity_vadd_unitBall (w : Euc n) (x : Sph n) :
    coneVolumeDensity (w +ᵥ closedUnitBall (Euc n)) x = 1 + ⟪w, x.val⟫_ℝ := by
  rw [coneVolumeDensity_def, gaussCurvature_vadd
    (isC2Plus_iff.mp (isC2Plus_closedUnitBall (n + 1))).1 w x,
    gaussCurvature_closedUnitBall_one, div_one,
    innerSupportFun_vadd_unitBall, norm_eq_of_mem_sphere x]

/-- Exact cone-volume centroid of a shifted unit ball $B + w$ (`Remark 3.3`, Eq. `(3.14)`):
$c(B + w) = \frac{n + 2}{n + 1} w$. -/
theorem coneVolumeCentroid_vadd_unitBall (w : EuclideanSpace ℝ (Fin (n + 1))) :
    coneVolumeCentroid (w +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) =
      (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • w := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hS_pos : 0 < ∫ _x : Sph n, (1 : ℝ) ∂σ := integral_one_toSphere_pos n
  have htot : coneVolumeTotal (w +ᵥ closedUnitBall (Euc n)) = ∫ _x : Sph n, (1 : ℝ) ∂σ := by
    rw [coneVolumeTotal_def]
    have hfun : coneVolumeDensity (w +ᵥ closedUnitBall (Euc n)) =
        fun x : Sph n ↦ 1 + ⟪w, x.val⟫_ℝ :=
      funext (coneVolumeDensity_vadd_unitBall w)
    rw [hfun, integral_add (integrable_const 1)
      (integrable_of_continuous_toSphere (continuous_const.inner continuous_subtypeVal)),
      integral_inner_toSphere_eq_zero, add_zero]
  have hnum :
      (∫ x : Sph n, coneVolumeDensity (w +ᵥ closedUnitBall (Euc n)) x •
          gradient (w +ᵥ closedUnitBall (Euc n)).innerSupportFun x.val ∂σ) =
        (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ∫ _x : Sph n, (1 : ℝ) ∂σ) • w := by
    have hfun : (fun x : Sph n ↦ coneVolumeDensity (w +ᵥ closedUnitBall (Euc n)) x •
          gradient (w +ᵥ closedUnitBall (Euc n)).innerSupportFun x.val) =
        fun x : Sph n ↦ ((1 : ℝ) • w + ⟪w, x.val⟫_ℝ • w) + (x.val + ⟪w, x.val⟫_ℝ • x.val) := by
      funext x
      rw [coneVolumeDensity_vadd_unitBall,
        gradient_innerSupportFun_vadd_unitBall w (sphere_val_ne_zero' x),
        norm_eq_of_mem_sphere x, inv_one, one_smul]
      module
    have h1 : Integrable (fun _x : Sph n ↦ (1 : ℝ) • w) σ := integrable_const _
    have h2 : Integrable (fun x : Sph n ↦ ⟪w, x.val⟫_ℝ • w) σ :=
      integrable_of_continuous_toSphere
        ((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).smul continuous_const)
    have h3 : Integrable (fun x : Sph n ↦ x.val) σ :=
      integrable_of_continuous_toSphere continuous_subtypeVal
    have h4 : Integrable (fun x : Sph n ↦ ⟪w, x.val⟫_ℝ • x.val) σ :=
      integrable_of_continuous_toSphere
        ((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).smul continuous_subtypeVal)
    have hi1 : (∫ _x : Sph n, (1 : ℝ) • w ∂σ) = (∫ _x : Sph n, (1 : ℝ) ∂σ) • w := by
      rw [integral_const, integral_const, smul_eq_mul, mul_one, one_smul]
    have hi2 : (∫ x : Sph n, ⟪w, x.val⟫_ℝ • w ∂σ) = 0 := by
      rw [integral_smul_const, integral_inner_toSphere_eq_zero, zero_smul]
    have hi3 : (∫ x : Sph n, x.val ∂σ) = 0 := Measure.integral_coe_toSphere volume
    have hi4 : (∫ x : Sph n, ⟪w, x.val⟫_ℝ • x.val ∂σ) =
        ((1 / ((n + 1 : ℕ) : ℝ)) * ∫ _x : Sph n, (1 : ℝ) ∂σ) • w := by
      apply ext_inner_left ℝ; intro u
      change (innerSL ℝ u) (∫ x : Sph n, ⟪w, x.val⟫_ℝ • x.val ∂σ) =
        ⟪u, ((1 / ((n + 1 : ℕ) : ℝ)) * ∫ _x : Sph n, (1 : ℝ) ∂σ) • w⟫_ℝ
      rw [← (innerSL ℝ u).integral_comp_comm h4, real_inner_smul_right]
      have : (∫ x : Sph n, (innerSL ℝ u) (⟪w, x.val⟫_ℝ • x.val) ∂σ) =
          ∫ x : Sph n, ⟪u, x.val⟫_ℝ * ⟪w, x.val⟫_ℝ ∂σ :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [innerSL_apply_apply, real_inner_smul_right]; ring)
      rw [this, integral_inner_mul_inner_toSphere u w]; ring
    have h12 : Integrable (fun x : Sph n ↦ (1 : ℝ) • w + ⟪w, x.val⟫_ℝ • w) σ := h1.add h2
    have h34 : Integrable (fun x : Sph n ↦ x.val + ⟪w, x.val⟫_ℝ • x.val) σ := h3.add h4
    rw [hfun, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4,
      hi1, hi2, hi3, hi4, add_zero, zero_add, ← add_smul]
    congr 1
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
    ring
  rw [coneVolumeCentroid_def, htot, hnum, smul_smul]
  congr 1
  field_simp [hS_pos.ne']

/-- Exact shifted body of $B + w$ (`Remark 3.3`, Eq. `(3.16)`):
$(B + w) - c(B + w) = B - \frac{1}{n + 1} w$. -/
theorem shiftedBody_vadd_unitBall (w : EuclideanSpace ℝ (Fin (n + 1))) :
    shiftedBody (w +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) =
      (-(1 / ((n + 1 : ℕ) : ℝ)) • w) +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [shiftedBody_def, coneVolumeCentroid_vadd_unitBall, vadd_vadd]
  congr 1
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcoef : -(((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) + 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [hn1]; ring
  calc -((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • w) + w
      = (-(((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) • w + (1 : ℝ) • w := by rw [neg_smul, one_smul]
    _ = (-(((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) + 1) • w := (add_smul _ _ _).symm
    _ = (-(1 / ((n + 1 : ℕ) : ℝ))) • w := by rw [hcoef]

/-- Mean width half of a shifted unit ball equals $1$: $\fint h_{B + w}\, d\theta = 1$. -/
theorem meanWidthHalf_vadd_unitBall (w : EuclideanSpace ℝ (Fin (n + 1))) :
    meanWidthHalf (w +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) = 1 := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hS_pos : 0 < ∫ _x : Sph n, (1 : ℝ) ∂σ := integral_one_toSphere_pos n
  rw [meanWidthHalf_def, sphereAvg_def]
  have hfun : (fun x : Sph n ↦ (w +ᵥ closedUnitBall (Euc n)).innerSupportFun x.val) =
      fun x : Sph n ↦ 1 + ⟪w, x.val⟫_ℝ :=
    funext fun x ↦ by rw [innerSupportFun_vadd_unitBall, norm_eq_of_mem_sphere x]
  rw [hfun, integral_add (integrable_const 1)
    (integrable_of_continuous_toSphere (continuous_const.inner continuous_subtypeVal)),
    integral_inner_toSphere_eq_zero, add_zero, div_self hS_pos.ne']

/-- Exact normalized body of $B + w$ (`Remark 3.3`): $\overline{B + w} = B - \frac{1}{n + 1} w$. -/
theorem normalizedBody_vadd_unitBall (w : EuclideanSpace ℝ (Fin (n + 1))) :
    normalizedBody (w +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) =
      (-(1 / ((n + 1 : ℕ) : ℝ)) • w) +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [normalizedBody_def, meanWidthHalf_vadd_unitBall, inv_one, one_smul, shiftedBody_vadd_unitBall]

/-- Exact $L^2$-distance in `Remark 3.3` (line `417`):
$\delta_2(\overline{B + w}, B) = \frac{\|w\|}{(n + 1)^{3/2}}$. -/
theorem l2Dist_normalizedBody_vadd_unitBall (w : EuclideanSpace ℝ (Fin (n + 1))) :
    l2Dist (normalizedBody (w +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))))
        (closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) =
      ‖w‖ / ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hS_pos : 0 < ∫ _x : Sph n, (1 : ℝ) ∂σ := integral_one_toSphere_pos n
  rw [normalizedBody_vadd_unitBall, l2Dist_def, sphereAvg_def]
  have hfun : (fun x : Sph n ↦
        (((-(1 / ((n + 1 : ℕ) : ℝ)) • w) +ᵥ closedUnitBall (Euc n)).innerSupportFun x.val -
          (closedUnitBall (Euc n)).innerSupportFun x.val) ^ 2) =
      fun x : Sph n ↦ (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * (⟪w, x.val⟫_ℝ * ⟪w, x.val⟫_ℝ) := by
    funext x
    rw [innerSupportFun_vadd, add_sub_cancel_right, real_inner_smul_left]; ring
  rw [hfun, integral_const_mul, integral_inner_mul_inner_toSphere w w,
    real_inner_self_eq_norm_sq]
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsimp :
      (1 / ((n + 1 : ℕ) : ℝ) ^ 2 *
          (1 / ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ 2 * ∫ _x : Sph n, (1 : ℝ) ∂σ)) /
          (∫ _x : Sph n, (1 : ℝ) ∂σ) =
        ‖w‖ ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
    field_simp [hS_pos.ne', hn1_pos.ne']
  rw [hsimp, Real.sqrt_div (sq_nonneg ‖w‖), Real.sqrt_sq (norm_nonneg w),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 3,
    ← Real.rpow_mul hn1_pos.le]
  norm_num

/-- Exact pinching spread in `Remark 3.3` (line `418`): for $\|w\| < 1$,
$$\frac{\max (h_{B + w} / \mathcal{K}_{B + w})}{\min (h_{B + w} / \mathcal{K}_{B + w})} - 1 =
  \frac{2 \|w\|}{1 - \|w\|}.$$ -/
theorem coneVolumeRatioSpread_vadd_unitBall {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : ‖w‖ < 1) :
    coneVolumeRatioSpread (w +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) =
      2 * ‖w‖ / (1 - ‖w‖) := by
  have : Nonempty (Sph n) := ⟨northPoleVec n⟩
  rw [coneVolumeRatioSpread_def]
  have hfun : Set.range (coneVolumeDensity (w +ᵥ closedUnitBall (Euc n))) =
      Set.range (fun x : Sph n ↦ 1 + ⟪w, x.val⟫_ℝ) := by
    congr 1; exact funext (coneVolumeDensity_vadd_unitBall w)
  rw [hfun]
  have hne : (Set.range fun x : Sph n ↦ 1 + ⟪w, x.val⟫_ℝ).Nonempty := Set.range_nonempty _
  have hsup : sSup (Set.range fun x : Sph n ↦ 1 + ⟪w, x.val⟫_ℝ) = 1 + ‖w‖ := by
    apply le_antisymm
    · refine csSup_le hne ?_
      rintro _ ⟨x, rfl⟩
      have := real_inner_le_norm w x.val
      rw [norm_eq_of_mem_sphere x, mul_one] at this
      linarith
    · by_cases hw0 : w = 0
      · subst hw0
        simp
      · let u : Sph n := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne'])⟩
        have hu : 1 + ⟪w, u.val⟫_ℝ = 1 + ‖w‖ := by
          dsimp only [u]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne', one_mul]
        rw [← hu]
        exact le_csSup (isCompact_range (continuous_const.add
          (continuous_const.inner continuous_subtypeVal))).bddAbove ⟨u, rfl⟩
  have hinf : sInf (Set.range fun x : Sph n ↦ 1 + ⟪w, x.val⟫_ℝ) = 1 - ‖w‖ := by
    apply le_antisymm
    · by_cases hw0 : w = 0
      · subst hw0
        simp
      · let u : Sph n := ⟨(-(‖w‖⁻¹)) • w, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne'])⟩
        have hu : 1 + ⟪w, u.val⟫_ℝ = 1 - ‖w‖ := by
          dsimp only [u]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
            neg_mul, ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne', one_mul,
            sub_eq_add_neg]
        rw [← hu]
        exact csInf_le (isCompact_range (continuous_const.add
          (continuous_const.inner continuous_subtypeVal))).bddBelow ⟨u, rfl⟩
    · refine le_csInf hne ?_
      rintro _ ⟨x, rfl⟩
      have h1 : -‖w‖ ≤ ⟪w, x.val⟫_ℝ := by
        have := neg_le_of_abs_le (abs_real_inner_le_norm w x.val)
        rwa [norm_eq_of_mem_sphere x, mul_one] at this
      linarith
  rw [hsup, hinf]
  have hden : 1 - ‖w‖ ≠ 0 := by linarith
  field_simp [hden]; ring

/-- **Sharp exponent obstruction from `Remark 3.3`**: no exponent $\beta > 1$ can replace $1/2$ in
Theorem 1.1. For every $\beta > 1$ and $\gamma > 0$, there exists $w \in \mathbb{R}^{n+1}$ with
$\|w\| < 1$ such that $K = B + w$ is smooth, strictly convex, contains $0$ in its interior, and
satisfies
$$\gamma \left(\frac{\max (h / \mathcal{K})}{\min (h / \mathcal{K})} - 1\right)^\beta <
  \delta_2(\bar{K}, B).$$ -/
theorem not_forall_l2Dist_le_rpow_of_one_lt (n : ℕ) {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))),
      K.IsSmoothStrictlyConvex ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      γ * coneVolumeRatioSpread K ^ β <
        l2Dist (normalizedBody K) (closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ
  let c : ℝ := (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  let A : ℝ := γ * (4 : ℝ) ^ β / c
  have hA_pos : 0 < A := div_pos (mul_pos hγ (Real.rpow_pos_of_pos (by norm_num) β)) hc_pos
  -- Choose t ∈ (0, 1/2) small enough that A * t^(β - 1) < 1
  let t : ℝ := min (1 / 4 : ℝ) (((2 * A)⁻¹) ^ (β - 1)⁻¹)
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _)
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_lt_half : t < 1 / 2 := by linarith
  have ht_lt_one : t < 1 := by linarith
  let w : Euc n := t • (northPoleVec n).val
  have hw_norm : ‖w‖ = t := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere (northPoleVec n), mul_one]
  refine ⟨w +ᵥ closedUnitBall (Euc n), ?_, ?_, ?_⟩
  · rw [closedUnitBall_eq_closedBall]
    exact (IsSmoothStrictlyConvex.closedBall 0 zero_lt_one).vadd w
  · rw [ConvexBody.zero_mem_interior_iff_forall_sphere_pos]
    intro x
    rw [innerSupportFun_vadd_unitBall, norm_eq_of_mem_sphere x]
    have h1 : -‖w‖ ≤ ⟪w, x.val⟫_ℝ := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm w x.val)
      rwa [norm_eq_of_mem_sphere x, mul_one] at this
    linarith
  · rw [coneVolumeRatioSpread_vadd_unitBall (by rwa [hw_norm]),
      l2Dist_normalizedBody_vadd_unitBall, hw_norm]
    have hspread_le : 2 * t / (1 - t) ≤ 4 * t := by
      have hden : 1 / 2 ≤ 1 - t := by linarith
      rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
      nlinarith
    have hpow_le : (2 * t / (1 - t)) ^ β ≤ (4 * t) ^ β :=
      Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) hspread_le (by linarith)
    have h4t : (4 * t) ^ β = (4 : ℝ) ^ β * t ^ β :=
      Real.mul_rpow (by norm_num) ht_pos.le
    have ht_split : t ^ β = t * t ^ (β - 1) := by
      rw [← Real.rpow_one_add' ht_pos.le (by linarith : 1 + (β - 1) ≠ 0)]
      ring_nf
    have ht_pow_le : t ^ (β - 1) ≤ (2 * A)⁻¹ := by
      calc t ^ (β - 1)
          ≤ (((2 * A)⁻¹) ^ (β - 1)⁻¹) ^ (β - 1) :=
            Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hβ1_pos.le
        _ = (2 * A)⁻¹ := by
            rw [← Real.rpow_mul (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ hβ1_pos.ne',
              Real.rpow_one]
    have hlt : γ * (4 * t) ^ β < t * c := by
      rw [h4t, ht_split]
      have h1 : γ * ((4 : ℝ) ^ β * (t * t ^ (β - 1))) = (A * t ^ (β - 1)) * (t * c) := by
        dsimp only [A]; field_simp [hc_pos.ne']
      rw [h1]
      have h2 : A * t ^ (β - 1) ≤ 1 / 2 := by
        calc A * t ^ (β - 1) ≤ A * (2 * A)⁻¹ := mul_le_mul_of_nonneg_left ht_pow_le hA_pos.le
          _ = 1 / 2 := by field_simp [hA_pos.ne']
      have htc_pos : 0 < t * c := mul_pos ht_pos hc_pos
      nlinarith
    have hrhs : t * c = t / ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
      (div_eq_mul_inv t (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))).symm
    rw [← hrhs]
    exact (mul_le_mul_of_nonneg_left hpow_le hγ.le).trans_lt hlt

end Remark33

end Papers.arxiv_2408_06172
