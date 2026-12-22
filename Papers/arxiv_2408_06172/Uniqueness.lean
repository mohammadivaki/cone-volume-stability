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

import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
import PaperLib.Geometry.Riemannian.SphereMoments

/-!
# Uniqueness for Isotropic $L_p$ Minkowski Problems and Centro-Affine Identities

Formalizes Section 4 (`\label{Appendix}`, lines `483`--`614`) and the Introduction uniqueness
theorem (lines `251`--`254`) of Y. Hu and M. N. Ivaki,
*Stability of the cone-volume measure with near constant density* (`arXiv:2408.06172v2`,
*Int. Math. Res. Not. IMRN* **2025**, rnaf062).

## Main declarations

- **Eq. `\eqref{div x x polar}` and Lemma 4.4** (`lines 497`--`508`, `592`--`607`):
  `Papers.arxiv_2408_06172.integral_inner_mul_inner_gradient_div_gaussCurvature_eq`,
  `Papers.arxiv_2408_06172.integral_inner_gradient_mul_inner_div_innerSupportFun_coneVolume_eq`,
  `Papers.arxiv_2408_06172.integral_inner_mgradient_log_mul_inner_coneVolume_eq_zero`, and
  `integral_inner_mgradient_log_mgradient_height_mul_inner_coneVolume_eq_zero`.
- **Lemma 4.2 (`\label{s2:lem-isotropic}`, lines `490`--`531`)**:
  `Papers.arxiv_2408_06172.integral_inner_mul_inner_coneVolume_eq_of_eq_rpow`.
- **Lemma 4.3 (`\label{some lemma}`, lines `533`--`575`)**:
  `Papers.arxiv_2408_06172.integral_innerSupportFun_mul_inner_coneVolume_eq_of_eq_rpow`,
  `Papers.arxiv_2408_06172.integral_norm_sq_mgradient_eq_shifted_add`.
- **Theorem 4.1 (`\label{s2:main-thm}` for $p \in (-n - 1, 0]$, lines `485`--`487`, `577`--`588`)**:
  `Papers.arxiv_2408_06172.integral_norm_sq_mgradient_le_of_eq_rpow`,
  `Papers.arxiv_2408_06172.eq_closedUnitBall_of_gaussCurvature_eq_rpow`,
  `Papers.arxiv_2408_06172.theorem_4_1_uniqueness`,
  `Papers.arxiv_2408_06172.eq_closedUnitBall_of_gaussCurvature_eq_innerSupportFun`,
  `Papers.arxiv_2408_06172.closedUnitBall_gaussCurvature_eq_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06172

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private linear-algebraic and spherical calculus helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private lemma sphere_val_ne_zeroU {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma norm_inv_smul_eq_oneU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDirU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_oneU hx)⟩

private lemma norm_smul_unitDirU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDirU hx : E) = x := by
  simp [unitDirU, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private def northPoleU (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

private def rankOneLin {n : ℕ} (a b : Euc n) : Euc n →ₗ[ℝ] Euc n :=
  LinearMap.toSpanSingleton ℝ (Euc n) a ∘ₗ (innerSL ℝ b).toLinearMap

private lemma rankOneLin_apply {n : ℕ} (a b z : Euc n) :
    rankOneLin a b z = ⟪b, z⟫_ℝ • a := rfl

private lemma det_id_add_smul_rankOneLin {n : ℕ} (a b : Euc n) (t : ℝ) :
    LinearMap.det (LinearMap.id + t • rankOneLin b a) = 1 + t * ⟪a, b⟫_ℝ := by
  by_cases hb : b = 0
  · subst hb
    have h0 : rankOneLin (0 : Euc n) a = 0 := LinearMap.ext fun z ↦ by simp [rankOneLin_apply]
    simp [h0]
  · let R : Euc n →ₗ[ℝ] Euc n := LinearMap.id + t • rankOneLin b a
    let U : Submodule ℝ (Euc n) := ℝ ∙ b
    have hRb : R b = (1 + t * ⟪a, b⟫_ℝ) • b := by
      change b + t • (⟪a, b⟫_ℝ • b) = (1 + t * ⟪a, b⟫_ℝ) • b
      rw [smul_smul, add_smul, one_smul]
    have hU_inv : U ≤ U.comap R := fun u hu ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [Submodule.mem_comap, map_smul, hRb, smul_smul]
      exact Submodule.smul_mem U _ (Submodule.mem_span_singleton_self b)
    have hR_rest : R.restrict hU_inv = (1 + t * ⟪a, b⟫_ℝ) • LinearMap.id :=
      LinearMap.ext fun (x : U) ↦ Subtype.ext <| by
        obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.mp x.property
        change R x.val = (1 + t * ⟪a, b⟫_ℝ) • x.val
        rw [← hcx, map_smul, hRb, smul_comm]
    have hR_quot : U.mapQ U R hU_inv = LinearMap.id := by
      refine Submodule.linearMap_qext U (LinearMap.ext fun w ↦ ?_)
      change U.mkQ (R w) = U.mkQ w
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (w + t • (⟪a, w⟫_ℝ • b)) - w ∈ U
      rw [add_sub_cancel_left, smul_smul]
      exact Submodule.smul_mem U _ (Submodule.mem_span_singleton_self b)
    change LinearMap.det R = 1 + t * ⟪a, b⟫_ℝ
    rw [LinearMap.det_eq_det_mul_det U R hU_inv, hR_rest, hR_quot, LinearMap.det_id, mul_one,
      LinearMap.det_smul, finrank_span_singleton hb, pow_one, LinearMap.det_id, mul_one]

private lemma contMDiff_rpow_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (q : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ K.innerSupportFun x.val ^ q) := by
  have heq : (fun x : Sph n ↦ K.innerSupportFun x.val ^ q) =
      fun x : Sph n ↦ Real.exp (q * Real.log (K.innerSupportFun x.val)) :=
    funext fun x ↦ by
      rw [Real.rpow_def_of_pos (innerSupportFun_pos_of_zero_mem_interior h0 x), mul_comm]
  rw [heq]
  have hlog : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ Real.log (K.innerSupportFun x.val)) :=
    fun x ↦ (Real.contDiffAt_log.mpr
      (innerSupportFun_pos_of_zero_mem_interior h0 x).ne').contMDiffAt.comp x
        (((contMDiff_innerSupportFun_sphere hK).of_le one_le_two) x)
  exact Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hlog)

private lemma mgradient_rpow_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (q : ℝ) (x : Sph n) :
    mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.val ^ q) x =
      (q * K.innerSupportFun x.val ^ (q - 1)) •
        mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x := by
  have hh_pos : 0 < K.innerSupportFun x.val := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hh_mdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (K.innerSupportFun ∘ Subtype.val) x :=
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two).mdifferentiable one_ne_zero x
  have hlog_mdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun y : Sph n ↦ Real.log (K.innerSupportFun y.val)) x :=
    ((Real.contDiffAt_log.mpr hh_pos.ne').contMDiffAt.comp x
      (((contMDiff_innerSupportFun_sphere hK).of_le one_le_two) x)).mdifferentiableAt one_ne_zero
  have heq : (fun y : Sph n ↦ K.innerSupportFun y.val ^ q) =
      fun y : Sph n ↦ Real.exp (q * Real.log (K.innerSupportFun y.val)) :=
    funext fun y ↦ by
      rw [Real.rpow_def_of_pos (innerSupportFun_pos_of_zero_mem_interior h0 y), mul_comm]
  rw [heq, mgradient_exp_const_mul q hlog_mdiff,
    mgradient_log (f := fun y : Sph n ↦ K.innerSupportFun y.val) hh_mdiff, smul_smul]
  congr 1
  rw [mul_comm q (Real.log _), ← Real.rpow_def_of_pos hh_pos, Real.rpow_sub hh_pos, Real.rpow_one,
    div_eq_mul_inv]
  ring

private lemma inner_mgradient_height_eq_inner_ambient {n : ℕ} (v : Euc n) (x : Sph n)
    (u : TangentSpace (𝓡 n) x) :
    ⟪u, mgradient (𝓡 n) (fun y : Sph n ↦ ⟪v, y.val⟫_ℝ) x⟫_ℝ =
      ⟪(TauCeti.sphereTangentEquiv x u : Euc n), v⟫_ℝ := by
  rw [← (TauCeti.sphereTangentEquiv x).inner_map_map, Submodule.coe_inner,
    coe_sphereTangentEquiv_mgradient_inner v x, inner_sub_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (TauCeti.sphereTangentEquiv x u).property,
    mul_zero, sub_zero]

private lemma inner_mgradient_innerSupportFun_height {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (v : Euc n) (x : Sph n) :
    ⟪mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x,
        mgradient (𝓡 n) (fun y : Sph n ↦ ⟪v, y.val⟫_ℝ) x⟫_ℝ =
      ⟪gradient K.innerSupportFun x.val, v⟫_ℝ - K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ := by
  rw [inner_mgradient_height_eq_inner_ambient v x]
  have hdec := gradient_innerSupportFun_eq_add_mgradient hK x
  have hsub : (TauCeti.sphereTangentEquiv x
        (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) : Euc n) =
      gradient K.innerSupportFun x.val - K.innerSupportFun x.val • x.val :=
    eq_sub_of_add_eq' hdec.symm
  rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_comm x.val v]

private lemma laplaceBeltrami_mul_height {n : ℕ} (w₁ w₂ : Euc n) (x : Sph n) :
    laplaceBeltrami (𝓡 n) (fun y : Sph n ↦ ⟪w₁, y.val⟫_ℝ * ⟪w₂, y.val⟫_ℝ) x =
      2 * ⟪w₁, w₂⟫_ℝ - 2 * ((n + 1 : ℕ) : ℝ) * (⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ) := by
  let ℓ₁ : Sph n → ℝ := fun y ↦ ⟪w₁, y.val⟫_ℝ
  let ℓ₂ : Sph n → ℝ := fun y ↦ ⟪w₂, y.val⟫_ℝ
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ₁ := (contMDiff_height_sphere w₁).of_le (by simp)
  have h2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ₂ := (contMDiff_height_sphere w₂).of_le (by simp)
  change laplaceBeltrami (𝓡 n) (ℓ₁ * ℓ₂) x = _
  rw [laplaceBeltrami_mul (𝓡 n) h1 h2 x,
    PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere (d := n) w₁ x,
    PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere (d := n) w₂ x,
    PaperLib.Geometry.Riemannian.inner_mgradient_inner_coe_sphere (d := n) w₁ w₂ x]
  dsimp only [ℓ₁, ℓ₂]
  push_cast
  ring

private lemma eq_zero_of_integral_eq_zero_of_continuous_nonneg {n : ℕ} {f : Sph n → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hint : ∫ x : Sph n, f x ∂(volume : Measure (Euc n)).toSphere = 0) (x : Sph n) :
    f x = 0 := by
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm hne)
  let U : Set (Sph n) := {y : Sph n | f x / 2 < f y}
  have hopen : IsOpen U := isOpen_lt continuous_const hf_cont
  have hmem : x ∈ U := by change f x / 2 < f x; linarith
  have hU_meas : MeasurableSet U := hopen.measurableSet
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hU_pos : 0 < (σ U).toReal :=
    ENNReal.toReal_pos (hopen.measure_pos σ ⟨x, hmem⟩).ne' (measure_ne_top σ U)
  have h1 : (∫ _y in U, f x / 2 ∂σ) ≤ ∫ y in U, f y ∂σ :=
    setIntegral_mono_on (integrable_const _).integrableOn
      (integrable_of_continuous_toSphere hf_cont).integrableOn hU_meas fun y hy ↦ le_of_lt hy
  have h2 : (∫ y in U, f y ∂σ) ≤ ∫ y : Sph n, f y ∂σ :=
    setIntegral_le_integral (integrable_of_continuous_toSphere hf_cont) (.of_forall hf_nn)
  rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
  have hprod_pos : 0 < (σ U).toReal * (f x / 2) := mul_pos hU_pos (by linarith)
  linarith

end Helpers

/-! ### Section 1: First-variation divergence identity Eq. `(4.1)` and Lemma 4.4 -/

section CentroAffineIdentities

variable {n : ℕ}

private lemma mul_integral_inner_gradient_rankOneLin_eq (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (a b : Euc n) :
    ((n + 1 : ℕ) : ℝ) *
        ∫ u : Sph n, ⟪gradient K.innerSupportFun u.val, rankOneLin a b u.val⟫_ℝ *
          principalRadiiSymm n K u ∂(volume : Measure (Euc n)).toSphere =
      ⟪a, b⟫_ℝ *
        ∫ u : Sph n, K.innerSupportFun u.val * principalRadiiSymm n K u
          ∂(volume : Measure (Euc n)).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hK2 := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  let N : Euc n →ₗ[ℝ] Euc n := rankOneLin b a
  let M : Euc n →ₗ[ℝ] Euc n := rankOneLin a b
  let T (t : ℝ) : Euc n →ₗ[ℝ] Euc n := LinearMap.id + t • N
  let L (t : ℝ) : ConvexBody (Euc n) := K.map (T t).toContinuousLinearMap
  have hL_supp (t : ℝ) (u : Euc n) :
      (L t).innerSupportFun u = K.innerSupportFun (u + t • M u) := by
    have hadj (x : Euc n) : ⟪T t x, u⟫_ℝ = ⟪x, u + t • M u⟫_ℝ := by
      change ⟪x + t • (⟪a, x⟫_ℝ • b), u⟫_ℝ = ⟪x, u + t • (⟪b, u⟫_ℝ • a)⟫_ℝ
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_comm a x]
      ring
    rw [innerSupportFun_def, innerSupportFun_def, coe_map]; congr 1; ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by rwa [← hadj]⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨T t x, ⟨x, hx, rfl⟩, by rwa [hadj]⟩⟩
  have harea_eq (f : Sph n → ℝ) :
      ∫ u : Sph n, f u ∂areaMeasure n K =
        ∫ u : Sph n, f u * principalRadiiSymm n K u ∂σ := by
    rw [areaMeasure_def]
    have hC : (fun i : Fin (n + 1 - 1) ↦
          if i.val < n then K else closedUnitBall (Euc n)) =
        fun _ ↦ K := funext fun i ↦ by simp [show i.val < n by have := i.isLt; omega]
    rw [hC, integral_mixedAreaMeasure_eq_integral_of_isC2Plus (Nat.le_add_left 1 n) (fun _ ↦ hK)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [LinearMap.mixedDiscriminant_const, ← principalRadiiSymm_top]
  let I_fn (t : ℝ) : ℝ :=
    ∫ u : Sph n, K.innerSupportFun (u.val + t • M u.val) * principalRadiiSymm n K u ∂σ
  have hW_eq (t : ℝ) :
      mixedQuermassintegral 0 K (L t) = (((n + 1 : ℕ) : ℝ))⁻¹ * I_fn t := by
    have hmq := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure
      (n := n + 1) (i := n + 1) (by omega) le_rfl K (L t)
    simp only [Nat.sub_self, Nat.add_sub_cancel] at hmq
    rw [hmq, harea_eq]; congr 1
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [hL_supp])
  let V₀ : ℝ := quermassintegralMixed 0 K
  have hV₀_pos : 0 < V₀ := quermassintegralMixed_pos_of_nonempty_interior 0 ⟨0, h0⟩
  have hV₀_eq : V₀ = (((n + 1 : ℕ) : ℝ))⁻¹ * I_fn 0 := by
    have hL0 : L 0 = K := by
      apply SetLike.coe_injective; simp [L, T, coe_map]
    have h0_eq := hW_eq 0
    rwa [hL0, mixedQuermassintegral_self] at h0_eq
  let δ : ℝ := (2 * (‖a‖ * ‖b‖ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have ht_bound {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) : |t| * (‖a‖ * ‖b‖) < 1 / 2 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h1 : |t| * (‖a‖ * ‖b‖ + 1) < δ * (‖a‖ * ‖b‖ + 1) :=
      mul_lt_mul_of_pos_right ht (by positivity)
    have h2 : δ * (‖a‖ * ‖b‖ + 1) = 1 / 2 := by
      dsimp only [δ]; field_simp [show (‖a‖ * ‖b‖ + 1 : ℝ) ≠ 0 by positivity]
    nlinarith [abs_nonneg t]
  have hL_vol {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) :
      quermassintegralMixed 0 (L t) = (1 + t * ⟪a, b⟫_ℝ) * V₀ := by
    have hab : |t * ⟪a, b⟫_ℝ| ≤ |t| * (‖a‖ * ‖b‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a b) (abs_nonneg t)
    have hdet_pos : 0 < 1 + t * ⟪a, b⟫_ℝ := by linarith [neg_abs_le (t * ⟪a, b⟫_ℝ), ht_bound ht]
    have himg : ((L t : ConvexBody (Euc n)) : Set (Euc n)) = T t '' (K : Set (Euc n)) := by
      rw [coe_map]; rfl
    rw [quermassintegralMixed_zero (Nat.le_add_left 1 n), himg, Measure.real,
      Measure.addHaar_image_linearMap volume (T t) (K : Set (Euc n)), ENNReal.toReal_mul,
      det_id_add_smul_rankOneLin a b t, abs_of_pos hdet_pos, ENNReal.toReal_ofReal hdet_pos.le,
      ← Measure.real, ← quermassintegralMixed_zero (Nat.le_add_left 1 n)]
  have huz_ne {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) (u : Sph n) : u.val + t • M u.val ≠ 0 := by
    intro hzero
    have hnorm1 : ‖u.val‖ = ‖-(t • M u.val)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    rw [norm_eq_of_mem_sphere u, norm_neg, norm_smul, Real.norm_eq_abs] at hnorm1
    have hMu : ‖M u.val‖ ≤ ‖a‖ * ‖b‖ := by
      dsimp only [M, rankOneLin_apply]
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm b u.val).trans
        (by rw [norm_eq_of_mem_sphere u, mul_one])) (norm_nonneg a)
    nlinarith [abs_nonneg t, ht_bound ht]
  have hgrad_cont : Continuous (fun u : Sph n ↦ ‖gradient K.innerSupportFun u.val‖) :=
    continuous_norm.comp (continuous_gradient_innerSupportFun_sphere hK)
  have : Nonempty (Sph n) := ⟨northPoleU n⟩
  obtain ⟨u_g, -, hu_g⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hgrad_cont.continuousOn
  obtain ⟨u_σ, -, hu_σ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_principalRadiiSymm hK n).continuousOn
  let C_g : ℝ := ‖gradient K.innerSupportFun u_g.val‖
  let C_σ : ℝ := principalRadiiSymm n K u_σ
  have hCg_nonneg : 0 ≤ C_g := norm_nonneg _
  have hgrad_le {z : Euc n} (hz : z ≠ 0) : ‖gradient K.innerSupportFun z‖ ≤ C_g := by
    have hhom : gradient K.innerSupportFun z = gradient K.innerSupportFun (unitDirU hz).val := by
      conv_lhs => rw [← norm_smul_unitDirU hz]
      exact gradient_smul_of_pos hK2 hh_hom (sphere_val_ne_zeroU (unitDirU hz))
        (norm_pos_iff.mpr hz)
    rw [hhom]; exact hu_g (mem_univ (unitDirU hz))
  let F (t : ℝ) (u : Sph n) : ℝ :=
    K.innerSupportFun (u.val + t • M u.val) * principalRadiiSymm n K u
  let F' (t : ℝ) (u : Sph n) : ℝ :=
    ⟪gradient K.innerSupportFun (u.val + t • M u.val), M u.val⟫_ℝ * principalRadiiSymm n K u
  have hF_cont {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) : Continuous (F t) := by
    have hφ_cont : Continuous (fun u : Sph n ↦ u.val + t • M u.val) :=
      continuous_subtypeVal.add
        ((M.toContinuousLinearMap.continuous.comp continuous_subtypeVal).const_smul t)
    exact (hK2.continuousOn.comp_continuous hφ_cont (fun u ↦ huz_ne ht u)).mul
      (continuous_principalRadiiSymm hK n)
  have hF'0_cont : Continuous (F' 0) := by
    have h0_eq : F' 0 = fun u : Sph n ↦
        ⟪gradient K.innerSupportFun u.val, M u.val⟫_ℝ * principalRadiiSymm n K u :=
      funext fun u ↦ by simp [F']
    rw [h0_eq]
    exact (((continuous_gradient_innerSupportFun_sphere hK).inner (𝕜 := ℝ)
      (M.toContinuousLinearMap.continuous.comp continuous_subtypeVal)).mul
      (continuous_principalRadiiSymm hK n))
  let B : ℝ := (C_g * (‖a‖ * ‖b‖)) * C_σ
  have hI_deriv : HasDerivAt I_fn (∫ u : Sph n, F' 0 u ∂σ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 hδ_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos)
        fun t ht ↦ (hF_cont ht).aestronglyMeasurable)
      (integrable_of_continuous_toSphere (hF_cont (Metric.mem_ball_self hδ_pos)))
      hF'0_cont.aestronglyMeasurable
      (.of_forall fun u t ht ↦ ?_)
      (integrable_const B)
      (.of_forall fun u t ht ↦ ?_)).2
    · have hσ_pos := (principalRadiiSymm_pos hK le_rfl u).le
      have hσ_le : principalRadiiSymm n K u ≤ C_σ := hu_σ (mem_univ u)
      have hMu : ‖M u.val‖ ≤ ‖a‖ * ‖b‖ := by
        dsimp only [M, rankOneLin_apply]
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm b u.val).trans
          (by rw [norm_eq_of_mem_sphere u, mul_one])) (norm_nonneg a)
      dsimp only [F', B]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ_pos]
      refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_) hσ_le hσ_pos
        (mul_nonneg hCg_nonneg (by positivity))
      exact mul_le_mul (hgrad_le (huz_ne ht u)) hMu (norm_nonneg _) hCg_nonneg
    · have hdiff : DifferentiableAt ℝ K.innerSupportFun (u.val + t • M u.val) :=
        (hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
          (huz_ne ht u))).differentiableAt (by norm_num)
      have hlin : HasDerivAt (fun s : ℝ ↦ u.val + s • M u.val) (M u.val) t := by
        simpa using (hasDerivAt_id t).smul_const (M u.val) |>.const_add u.val
      have hcomp := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hlin
      rw [InnerProductSpace.toDual_apply_apply] at hcomp
      simpa [F, F'] using hcomp.mul_const (principalRadiiSymm n K u)
  let W_fn (t : ℝ) : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹ * I_fn t
  let J : ℝ :=
    ∫ u : Sph n, ⟪gradient K.innerSupportFun u.val, M u.val⟫_ℝ * principalRadiiSymm n K u ∂σ
  have hF'0_eq : (∫ u : Sph n, F' 0 u ∂σ) = J :=
    integral_congr_ae (.of_forall fun u ↦ by simp [F'])
  have hW_deriv : HasDerivAt W_fn ((((n + 1 : ℕ) : ℝ))⁻¹ * J) 0 := by
    rw [← hF'0_eq]; exact hI_deriv.const_mul (((n + 1 : ℕ) : ℝ))⁻¹
  let Φ (t : ℝ) : ℝ := W_fn t ^ (n + 1) - (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1)
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ, W_fn]; rw [← hV₀_eq]; ring
  have hΦ_min : IsLocalMin Φ 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with t ht
    rw [hΦ0]
    have hgen := quermassintegralMixed_genMinkowski (n := n + 1) (i := n + 1)
      (by omega) le_rfl K (L t)
    simp only [Nat.sub_self, Nat.add_sub_cancel] at hgen
    rw [hW_eq t, hL_vol ht] at hgen
    change V₀ ^ n * ((1 + t * ⟪a, b⟫_ℝ) * V₀) ≤ W_fn t ^ (n + 1) at hgen
    have hpow_eq : V₀ ^ n * ((1 + t * ⟪a, b⟫_ℝ) * V₀) = (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1) := by
      ring
    rw [hpow_eq] at hgen
    change 0 ≤ W_fn t ^ (n + 1) - (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1)
    linarith
  have hΦ_deriv : HasDerivAt Φ (V₀ ^ n * (J - ⟪a, b⟫_ℝ * V₀)) 0 := by
    have h1 := hW_deriv.pow (n + 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t * ⟪a, b⟫_ℝ) * V₀ ^ (n + 1))
        (⟪a, b⟫_ℝ * V₀ ^ (n + 1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ⟪a, b⟫_ℝ).const_add 1).mul_const
        (V₀ ^ (n + 1))
    refine (h1.sub h2).congr_deriv ?_
    have hW0 : W_fn 0 = V₀ := hV₀_eq.symm
    rw [hW0, (by omega : n + 1 - 1 = n)]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]; ring
  have hderiv_zero : V₀ ^ n * (J - ⟪a, b⟫_ℝ * V₀) = 0 :=
    hΦ_deriv.deriv.symm.trans hΦ_min.deriv_eq_zero
  have hJ_eq : J = ⟪a, b⟫_ℝ * V₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hderiv_zero).resolve_left (pow_ne_zero n hV₀_pos.ne'))
  have hI0_eq : I_fn 0 =
      ∫ u : Sph n, K.innerSupportFun u.val * principalRadiiSymm n K u ∂σ :=
    integral_congr_ae (.of_forall fun u ↦ by simp)
  change ((n + 1 : ℕ) : ℝ) * J = ⟪a, b⟫_ℝ *
    ∫ u : Sph n, K.innerSupportFun u.val * principalRadiiSymm n K u ∂σ
  rw [hJ_eq, hV₀_eq, hI0_eq]
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

/-- **Eq. `\eqref{div x x polar}`** (Section 4, lines `498`--`508`): for any `C²_+` convex body `K`
in $\mathbb{R}^{n+1}$ with `0 ∈ interior K` and any $w_1, w_2 \in \mathbb{R}^{n+1}$,
$$\int_{\mathbb{S}^n} \langle w_1, x \rangle \langle Dh(x), w_2 \rangle \frac{1}{\mathcal{K}(x)}\,
  d\theta(x) = \frac{\int_{\mathbb{S}^n} dV_K}{n + 1} \langle w_1, w_2 \rangle.$$ -/
theorem integral_inner_mul_inner_gradient_div_gaussCurvature_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪w₁, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, w₂⟫_ℝ * (K.gaussCurvature x)⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hK2 := (isC2Plus_iff.mp hK).1
    let e := EuclideanSpace.basisFun (Fin 1) ℝ
    have hpt (x : Sph 0) :
        ⟪w₁, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, w₂⟫_ℝ * (K.gaussCurvature x)⁻¹ =
          ⟪w₁, w₂⟫_ℝ * coneVolumeDensity K x := by
      have hx_eq : x.val = ⟪e 0, x.val⟫_ℝ • e 0 := by
        conv_lhs => rw [← e.sum_repr' x.val]; rw [Fin.sum_univ_one]
      have hw₂_eq : w₂ = ⟪e 0, w₂⟫_ℝ • e 0 := by
        conv_lhs => rw [← e.sum_repr' w₂]; rw [Fin.sum_univ_one]
      have hw₁_eq : w₁ = ⟪e 0, w₁⟫_ℝ • e 0 := by
        conv_lhs => rw [← e.sum_repr' w₁]; rw [Fin.sum_univ_one]
      have hsq : ⟪e 0, x.val⟫_ℝ ^ 2 = 1 := by
        have h1 : ‖x.val‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x]; norm_num
        rw [← h1]
        conv_rhs => rw [hx_eq]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, e.orthonormal.1 0, one_pow, mul_one]
      have hin1 : ⟪w₁, x.val⟫_ℝ = ⟪e 0, w₁⟫_ℝ * ⟪e 0, x.val⟫_ℝ := by
        conv_lhs => rw [hw₁_eq, hx_eq]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          e.orthonormal.1 0, one_pow, mul_one]
      have hin12 : ⟪w₁, w₂⟫_ℝ = ⟪e 0, w₁⟫_ℝ * ⟪e 0, w₂⟫_ℝ := by
        conv_lhs => rw [hw₁_eq, hw₂_eq]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          e.orthonormal.1 0, one_pow, mul_one]
      have hg_x : ⟪gradient K.innerSupportFun x.val, x.val⟫_ℝ = K.innerSupportFun x.val :=
        inner_gradient_self_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
          (sphere_val_ne_zeroU x)
      have hin_gw : ⟪gradient K.innerSupportFun x.val, w₂⟫_ℝ =
          ⟪e 0, w₂⟫_ℝ * ⟪e 0, x.val⟫_ℝ * K.innerSupportFun x.val := by
        have he0 : e 0 = ⟪e 0, x.val⟫_ℝ • x.val := by
          conv_rhs => arg 2; rw [hx_eq]
          rw [smul_smul, ← sq, hsq, one_smul]
        have hw₂' : w₂ = (⟪e 0, w₂⟫_ℝ * ⟪e 0, x.val⟫_ℝ) • x.val := by
          rw [mul_smul, ← he0]; exact hw₂_eq
        conv_lhs => rw [hw₂']
        rw [real_inner_smul_right, hg_x]
      rw [hin1, hin12, hin_gw, coneVolumeDensity_def, div_eq_mul_inv]
      linear_combination (⟪e 0, w₁⟫_ℝ * ⟪e 0, w₂⟫_ℝ * K.innerSupportFun x.val *
        (K.gaussCurvature x)⁻¹) * hsq
    rw [integral_congr_ae (.of_forall hpt), integral_const_mul, ← coneVolumeTotal_def]
    simp only [Nat.reduceAdd, Nat.cast_one, div_one]
    ring
  · have hfv := mul_integral_inner_gradient_rankOneLin_eq hn hK h0 w₂ w₁
    have hlhs :
        (∫ u : Sph n, ⟪gradient K.innerSupportFun u.val, rankOneLin w₂ w₁ u.val⟫_ℝ *
            principalRadiiSymm n K u ∂σ) =
          ∫ x : Sph n, ⟪w₁, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, w₂⟫_ℝ *
            (K.gaussCurvature x)⁻¹ ∂σ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [rankOneLin_apply]
      rw [real_inner_smul_right, ← inv_gaussCurvature_eq_principalRadiiSymm_top]
    have hrhs :
        (∫ u : Sph n, K.innerSupportFun u.val * principalRadiiSymm n K u ∂σ) =
          coneVolumeTotal K := by
      rw [coneVolumeTotal_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      rw [coneVolumeDensity_eq_mul_principalRadiiSymm_top]
    rw [hlhs, hrhs, real_inner_comm w₁ w₂] at hfv
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hn1_ne]
    linarith

/-- **Lemma 4.4 (second identity)** (Section 4, line `596`): for any `C²_+` convex body `K` in
$\mathbb{R}^{n+1}$ with `0 ∈ interior K` and any $w_1, w_2 \in \mathbb{R}^{n+1}$,
$$\int_{\mathbb{S}^n} \langle Dh(x), w_2 \rangle \frac{\langle w_1, x \rangle}{h(x)}\, dV_K(x)
  = \frac{\int_{\mathbb{S}^n} dV_K}{n + 1} \langle w_1, w_2 \rangle.$$ -/
theorem integral_inner_gradient_mul_inner_div_innerSupportFun_coneVolume_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪gradient K.innerSupportFun x.val, w₂⟫_ℝ *
          (⟪w₁, x.val⟫_ℝ / K.innerSupportFun x.val) * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ := by
  rw [← integral_inner_mul_inner_gradient_div_gaussCurvature_eq hK h0 w₁ w₂]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hh_ne : K.innerSupportFun x.val ≠ 0 := (innerSupportFun_pos_of_zero_mem_interior h0 x).ne'
  rw [coneVolumeDensity_def]
  field_simp [hh_ne]

private lemma coneVolume_smul_mgradient_log_eq
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (Euc n)))
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    coneVolumeDensity K x •
        mgradient (𝓡 n)
          (fun y : Sph n ↦ Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) x =
      mgradient (𝓡 n) (coneVolumeDensity K) x +
        (((n + 1 : ℕ) : ℝ) * principalRadiiSymm n K x) •
          mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x := by
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let σ_n : Sph n → ℝ := principalRadiiSymm n K
  have hh_pos : 0 < h x := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hσ_pos : 0 < σ_n x := principalRadiiSymm_pos hK le_rfl x
  have hh_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) h :=
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two).mdifferentiable one_ne_zero
  have hσ_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) σ_n :=
    (contMDiff_principalRadiiSymm hK3 n).mdifferentiable one_ne_zero
  let P : Sph n → ℝ := fun y ↦ h y ^ (n + 1)
  have hP_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) P :=
    ((contDiff_id.pow (n + 1)).contMDiff.comp
      ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two)).mdifferentiable one_ne_zero
  have hP_grad : mgradient (𝓡 n) P x =
      (((n + 1 : ℕ) : ℝ) * h x ^ n) • mgradient (𝓡 n) h x :=
    mgradient_comp_hasDerivAt (f := h) (hasDerivAt_pow (n + 1) (h x)) (hh_mdiff x)
  let Q : Sph n → ℝ := coneVolumeDensity K
  have hQ_eq : Q = fun y ↦ h y * σ_n y :=
    funext fun y ↦ coneVolumeDensity_eq_mul_principalRadiiSymm_top K y
  have hQ_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) Q := by
    rw [hQ_eq]; exact hh_mdiff.mul hσ_mdiff
  have hlog_eq :
      (fun y : Sph n ↦ Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) =
        fun y : Sph n ↦ Real.log ((P * Q) y) := funext fun y ↦ congrArg Real.log <| by
    change h y ^ (n + 2) / K.gaussCurvature y = h y ^ (n + 1) * coneVolumeDensity K y
    dsimp only [h, Function.comp_apply]
    rw [coneVolumeDensity_def]; ring
  have hmul_grad := congrFun (mgradient_mul hP_mdiff hQ_mdiff) x
  rw [hlog_eq, mgradient_log ((hP_mdiff.mul hQ_mdiff) x), hmul_grad, hP_grad]
  dsimp only [Pi.mul_apply, P, Q]
  rw [coneVolumeDensity_eq_mul_principalRadiiSymm_top K x, smul_smul, smul_add, smul_smul,
    smul_smul, smul_smul]
  have hc1 : h x * σ_n x * (h x ^ (n + 1) * (h x * σ_n x))⁻¹ * h x ^ (n + 1) = 1 := by
    field_simp [hh_pos.ne', hσ_pos.ne']
  have hc2 : h x * σ_n x * (h x ^ (n + 1) * (h x * σ_n x))⁻¹ * (h x * σ_n x) *
      (((n + 1 : ℕ) : ℝ) * h x ^ n) = ((n + 1 : ℕ) : ℝ) * σ_n x := by
    field_simp [hh_pos.ne', hσ_pos.ne']; ring
  dsimp only [h, σ_n, Function.comp_apply] at hc1 hc2 ⊢
  rw [hc1, hc2, one_smul]

/-- **Lemma 4.4 (first identity, intrinsic form)** (Section 4, line `595`): for any `C²_+` convex
body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$
and `0 ∈ interior K`, and any $w_1, w_2 \in \mathbb{R}^{n+1}$,
$$\int_{\mathbb{S}^n} \left\langle \bar{\nabla} \log \frac{h^{n+2}}{\mathcal{K}}(x),
  \bar{\nabla} \langle w_1, \cdot \rangle(x) \right\rangle \langle w_2, x \rangle\, dV_K(x) = 0.$$
-/
theorem integral_inner_mgradient_log_mgradient_height_mul_inner_coneVolume_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) x,
          mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ ⟪w₁, y.val⟫_ℝ) x⟫_ℝ *
          ⟪w₂, x.val⟫_ℝ * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let σ_n : Sph n → ℝ := principalRadiiSymm n K
  let Q : Sph n → ℝ := coneVolumeDensity K
  let ℓ₁ : Sph n → ℝ := fun y ↦ ⟪w₁, y.val⟫_ℝ
  let ℓ₂ : Sph n → ℝ := fun y ↦ ⟪w₂, y.val⟫_ℝ
  have hh_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 h := (contMDiff_innerSupportFun_sphere hK).of_le one_le_two
  have hQ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 Q := by
    have hQ_eq : Q = fun y ↦ h y * σ_n y :=
      funext fun y ↦ coneVolumeDensity_eq_mul_principalRadiiSymm_top K y
    rw [hQ_eq]
    exact hh_c1.mul (contMDiff_principalRadiiSymm hK3 n)
  have hℓ₁_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ₁ := (contMDiff_height_sphere w₁).of_le (by simp)
  have hℓ₂_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 ℓ₂ := (contMDiff_height_sphere w₂).of_le (by simp)
  have hQℓ₂_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (Q * ℓ₂) := hQ_c1.mul hℓ₂_c1
  have hprod_grad (x : Sph n) :
      ⟪mgradient (𝓡 n) Q x, mgradient (𝓡 n) ℓ₁ x⟫_ℝ * ℓ₂ x =
        ⟪mgradient (𝓡 n) (Q * ℓ₂) x, mgradient (𝓡 n) ℓ₁ x⟫_ℝ -
          Q x * (⟪w₁, w₂⟫_ℝ - ℓ₁ x * ℓ₂ x) := by
    have hm := congrFun (mgradient_mul
      (hQ_c1.mdifferentiable one_ne_zero) (hℓ₂_c1.mdifferentiable one_ne_zero)) x
    have hin_21 : ⟪mgradient (𝓡 n) ℓ₂ x, mgradient (𝓡 n) ℓ₁ x⟫_ℝ =
        ⟪w₁, w₂⟫_ℝ - ℓ₁ x * ℓ₂ x := by
      rw [PaperLib.Geometry.Riemannian.inner_mgradient_inner_coe_sphere (d := n) w₂ w₁ x,
        real_inner_comm w₂ w₁]
      dsimp only [ℓ₁, ℓ₂]; ring
    rw [hm, inner_add_left, real_inner_smul_left, real_inner_smul_left, hin_21]
    ring
  have hpt (x : Sph n) :
      ⟪mgradient (𝓡 n)
          (fun y : Sph n ↦ Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) x,
        mgradient (𝓡 n) ℓ₁ x⟫_ℝ * ℓ₂ x * Q x =
        ⟪mgradient (𝓡 n) (Q * ℓ₂) x, mgradient (𝓡 n) ℓ₁ x⟫_ℝ +
          (((n + 1 : ℕ) : ℝ) * (ℓ₂ x * ⟪gradient K.innerSupportFun x.val, w₁⟫_ℝ *
              (K.gaussCurvature x)⁻¹) -
            ⟪w₁, w₂⟫_ℝ * Q x - (n : ℝ) * (Q x * ℓ₂ x * ℓ₁ x)) := by
    have hmul_comm :
        ⟪mgradient (𝓡 n)
            (fun y : Sph n ↦ Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) x,
          mgradient (𝓡 n) ℓ₁ x⟫_ℝ * ℓ₂ x * Q x =
        ⟪Q x • mgradient (𝓡 n)
            (fun y : Sph n ↦ Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) x,
          mgradient (𝓡 n) ℓ₁ x⟫_ℝ * ℓ₂ x := by
      rw [real_inner_smul_left]; ring
    rw [hmul_comm, coneVolume_smul_mgradient_log_eq hK hK3 h0 x, inner_add_left,
      real_inner_smul_left, add_mul, hprod_grad x,
      inner_mgradient_innerSupportFun_height hK w₁ x]
    have hQ_val : Q x = K.innerSupportFun x.val * (K.gaussCurvature x)⁻¹ := by
      dsimp only [Q]; rw [coneVolumeDensity_def, div_eq_mul_inv]
    rw [← inv_gaussCurvature_eq_principalRadiiSymm_top, hQ_val]
    dsimp only [ℓ₁, ℓ₂]
    push_cast
    ring
  have hint_ibp :
      ∫ x : Sph n, ⟪mgradient (𝓡 n) (Q * ℓ₂) x, mgradient (𝓡 n) ℓ₁ x⟫_ℝ ∂σ =
        ∫ x : Sph n, (n : ℝ) * (Q x * ℓ₂ x * ℓ₁ x) ∂σ := by
    have hibp := integral_mul_laplaceBeltrami_toSphere hQℓ₂_c1 hℓ₁_c2
    have hneg := neg_eq_iff_eq_neg.mpr hibp
    rw [← hneg, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, ℓ₁]
    rw [PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere (d := n) w₁ x]
    ring
  have hint1 : Integrable (fun x : Sph n ↦
      ⟪mgradient (𝓡 n) (Q * ℓ₂) x, mgradient (𝓡 n) ℓ₁ x⟫_ℝ) σ :=
    integrable_of_continuous_toSphere
      (continuous_inner_mgradient hQℓ₂_c1 (hℓ₁_c2.of_le one_le_two))
  have hint_g : Integrable (fun x : Sph n ↦
      ((n + 1 : ℕ) : ℝ) * (ℓ₂ x * ⟪gradient K.innerSupportFun x.val, w₁⟫_ℝ *
        (K.gaussCurvature x)⁻¹)) σ :=
    (integrable_of_continuous_toSphere
      (((hℓ₂_c1.continuous.mul
        ((continuous_gradient_innerSupportFun_sphere hK).inner (𝕜 := ℝ) continuous_const)).mul
        ((continuous_gaussCurvature hK).inv₀ fun x ↦ hK.gaussCurvature_ne_zero x)))).const_mul _
  have hint_Q : Integrable (fun x : Sph n ↦ ⟪w₁, w₂⟫_ℝ * Q x) σ :=
    (integrable_of_continuous_toSphere hQ_c1.continuous).const_mul _
  have hint_Q21 : Integrable (fun x : Sph n ↦ (n : ℝ) * (Q x * ℓ₂ x * ℓ₁ x)) σ :=
    integrable_of_continuous_toSphere
      (continuous_const.mul ((hQ_c1.continuous.mul hℓ₂_c1.continuous).mul hℓ₁_c2.continuous))
  have hint_diff : Integrable (fun x : Sph n ↦
      ((n + 1 : ℕ) : ℝ) * (ℓ₂ x * ⟪gradient K.innerSupportFun x.val, w₁⟫_ℝ *
          (K.gaussCurvature x)⁻¹) -
        ⟪w₁, w₂⟫_ℝ * Q x) σ := hint_g.sub hint_Q
  have hint2 : Integrable (fun x : Sph n ↦
      ((n + 1 : ℕ) : ℝ) * (ℓ₂ x * ⟪gradient K.innerSupportFun x.val, w₁⟫_ℝ *
          (K.gaussCurvature x)⁻¹) -
        ⟪w₁, w₂⟫_ℝ * Q x - (n : ℝ) * (Q x * ℓ₂ x * ℓ₁ x)) σ := hint_diff.sub hint_Q21
  have hdiv_zero :
      ∫ x : Sph n, (((n + 1 : ℕ) : ℝ) * (ℓ₂ x * ⟪gradient K.innerSupportFun x.val, w₁⟫_ℝ *
          (K.gaussCurvature x)⁻¹) - ⟪w₁, w₂⟫_ℝ * Q x) ∂σ = 0 := by
    rw [integral_sub hint_g hint_Q, integral_const_mul, integral_const_mul,
      integral_inner_mul_inner_gradient_div_gaussCurvature_eq hK h0 w₂ w₁,
      real_inner_comm w₂ w₁, ← coneVolumeTotal_def]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn1_ne]; ring
  rw [integral_congr_ae (.of_forall hpt), integral_add hint1 hint2,
    integral_sub hint_diff hint_Q21, hint_ibp, hdiv_zero]
  ring

/-- **Lemma 4.4 (first identity, ambient tensor form)** (Section 4, line `595`):
$$\int_{\mathbb{S}^n} \left\langle \bar{\nabla} \log \frac{h^{n+2}}{\mathcal{K}}(x), w_1
  \right\rangle \langle w_2, x \rangle\, dV_K(x) = 0,$$
where $\bar{\nabla}\log(h^{n+2}/\mathcal{K})(x)$ is identified with its image in
$x^\perp \subset \mathbb{R}^{n+1}$ via `TauCeti.sphereTangentEquiv`. -/
theorem integral_inner_mgradient_log_mul_inner_coneVolume_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪(TauCeti.sphereTangentEquiv x (mgradient (𝓡 n)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              Real.log (K.innerSupportFun y.val ^ (n + 2) / K.gaussCurvature y)) x) :
            EuclideanSpace ℝ (Fin (n + 1))), w₁⟫_ℝ *
          ⟪w₂, x.val⟫_ℝ * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  rw [← integral_inner_mgradient_log_mgradient_height_mul_inner_coneVolume_eq_zero hK hK3 h0 w₁ w₂]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_mgradient_height_eq_inner_ambient w₁ x]

end CentroAffineIdentities

/-! ### Section 2: Lemma 4.2 (`\label{s2:lem-isotropic}`, lines `490`--`531`) -/

section Lemma42

variable {n : ℕ}

/-- **Lemma 4.2** (`\label{s2:lem-isotropic}`, lines `490`--`531`):
if $K$ is a `C²_+` convex body in $\mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$,
$dV_K = h_K^p\, d\theta$, and $p \ne -(n + 1)$, then the cone-volume measure is isotropic:
$$\int_{\mathbb{S}^n} \langle w_1, x \rangle \langle w_2, x \rangle\, dV_K(x)
  = \frac{\int_{\mathbb{S}^n} dV_K}{n + 1} \langle w_1, w_2 \rangle.$$ -/
theorem integral_inner_mul_inner_coneVolume_eq_of_eq_rpow
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : p ≠ -((n + 1 : ℕ) : ℝ))
    (hdens : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      coneVolumeDensity K x = K.innerSupportFun x.val ^ p)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let ℓ₁ : Sph n → ℝ := fun y ↦ ⟪w₁, y.val⟫_ℝ
  let ℓ₂ : Sph n → ℝ := fun y ↦ ⟪w₂, y.val⟫_ℝ
  let hp_fn : Sph n → ℝ := fun y ↦ K.innerSupportFun y.val ^ p
  have hℓ₁_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ₁ := (contMDiff_height_sphere w₁).of_le (by simp)
  have hℓ₂_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ₂ := (contMDiff_height_sphere w₂).of_le (by simp)
  have hprod_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ ℓ₁ y * ℓ₂ y) := hℓ₁_c2.mul hℓ₂_c2
  have hhp_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 hp_fn := contMDiff_rpow_innerSupportFun hK h0 p
  -- Way 1: Green's first identity with f = h^p (C¹) and g = ℓ₁ ℓ₂ (C²)
  have hway1 :
      ∫ x : Sph n, ⟪mgradient (𝓡 n) hp_fn x,
          mgradient (𝓡 n) (fun y : Sph n ↦ ℓ₁ y * ℓ₂ y) x⟫_ℝ ∂σ =
        2 * ((n + 1 : ℕ) : ℝ) * (∫ x : Sph n, ℓ₁ x * ℓ₂ x * coneVolumeDensity K x ∂σ) -
          2 * ⟪w₁, w₂⟫_ℝ * coneVolumeTotal K := by
    have hibp := integral_mul_laplaceBeltrami_toSphere hhp_c1 hprod_c2
    have hneg := neg_eq_iff_eq_neg.mpr hibp
    rw [← hneg, ← integral_neg]
    have hpt (x : Sph n) :
        -(hp_fn x * laplaceBeltrami (𝓡 n) (fun y : Sph n ↦ ℓ₁ y * ℓ₂ y) x) =
          2 * ((n + 1 : ℕ) : ℝ) * (ℓ₁ x * ℓ₂ x * coneVolumeDensity K x) -
            2 * ⟪w₁, w₂⟫_ℝ * coneVolumeDensity K x := by
      rw [laplaceBeltrami_mul_height w₁ w₂ x]
      dsimp only [hp_fn, ℓ₁, ℓ₂]
      rw [← hdens x]
      ring
    have hi1 : Integrable (fun x : Sph n ↦
        2 * ((n + 1 : ℕ) : ℝ) * (ℓ₁ x * ℓ₂ x * coneVolumeDensity K x)) σ :=
      (integrable_of_continuous_toSphere
        ((hℓ₁_c2.continuous.mul hℓ₂_c2.continuous).mul (continuous_coneVolumeDensity hK))).const_mul
        _
    have hi2 : Integrable (fun x : Sph n ↦ 2 * ⟪w₁, w₂⟫_ℝ * coneVolumeDensity K x) σ :=
      (integrable_of_continuous_toSphere (continuous_coneVolumeDensity hK)).const_mul _
    rw [integral_congr_ae (.of_forall hpt), integral_sub hi1 hi2, integral_const_mul,
      integral_const_mul, ← coneVolumeTotal_def]
  -- Way 2: expand mgradient(h^p) = p h^{p-1} mgradient(h) and mgradient(ℓ₁ ℓ₂) = ℓ₁ ∇ℓ₂ + ℓ₂ ∇ℓ₁
  have hway2 :
      ∫ x : Sph n, ⟪mgradient (𝓡 n) hp_fn x,
          mgradient (𝓡 n) (fun y : Sph n ↦ ℓ₁ y * ℓ₂ y) x⟫_ℝ ∂σ =
        2 * p * ((coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ) -
          2 * p * (∫ x : Sph n, ℓ₁ x * ℓ₂ x * coneVolumeDensity K x ∂σ) := by
    have hterm (a b : Euc n) :
        ∫ x : Sph n, (⟪a, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, b⟫_ℝ *
              (K.gaussCurvature x)⁻¹ -
            ⟪a, x.val⟫_ℝ * ⟪b, x.val⟫_ℝ * coneVolumeDensity K x) ∂σ =
          (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪a, b⟫_ℝ -
            ∫ x : Sph n, ⟪a, x.val⟫_ℝ * ⟪b, x.val⟫_ℝ * coneVolumeDensity K x ∂σ := by
      have hiA : Integrable (fun x : Sph n ↦
          ⟪a, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, b⟫_ℝ * (K.gaussCurvature x)⁻¹) σ :=
        integrable_of_continuous_toSphere
          (((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).mul
            ((continuous_gradient_innerSupportFun_sphere hK).inner (𝕜 := ℝ) continuous_const)).mul
            ((continuous_gaussCurvature hK).inv₀ fun x ↦ hK.gaussCurvature_ne_zero x))
      have hiB : Integrable (fun x : Sph n ↦
          ⟪a, x.val⟫_ℝ * ⟪b, x.val⟫_ℝ * coneVolumeDensity K x) σ :=
        integrable_of_continuous_toSphere
          (((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).mul
            (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal)).mul
            (continuous_coneVolumeDensity hK))
      rw [integral_sub hiA hiB, integral_inner_mul_inner_gradient_div_gaussCurvature_eq hK h0 a b]
    have hpt (x : Sph n) :
        ⟪mgradient (𝓡 n) hp_fn x, mgradient (𝓡 n) (fun y : Sph n ↦ ℓ₁ y * ℓ₂ y) x⟫_ℝ =
          p * ((⟪w₁, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, w₂⟫_ℝ *
                (K.gaussCurvature x)⁻¹ -
              ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ * coneVolumeDensity K x) +
            (⟪w₂, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, w₁⟫_ℝ *
                (K.gaussCurvature x)⁻¹ -
              ⟪w₂, x.val⟫_ℝ * ⟪w₁, x.val⟫_ℝ * coneVolumeDensity K x)) := by
      have hh_pos : 0 < K.innerSupportFun x.val := innerSupportFun_pos_of_zero_mem_interior h0 x
      have hpm1 : K.innerSupportFun x.val ^ (p - 1) = (K.gaussCurvature x)⁻¹ := by
        rw [Real.rpow_sub hh_pos, Real.rpow_one, ← hdens x, coneVolumeDensity_def]
        field_simp [hh_pos.ne']
      have hm := congrFun (mgradient_mul
        ((hℓ₁_c2.of_le one_le_two).mdifferentiable one_ne_zero)
        ((hℓ₂_c2.of_le one_le_two).mdifferentiable one_ne_zero)) x
      change ⟪mgradient (𝓡 n) hp_fn x, mgradient (𝓡 n) (ℓ₁ * ℓ₂) x⟫_ℝ = _
      rw [mgradient_rpow_innerSupportFun hK h0 p x, hpm1, hm, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        inner_mgradient_innerSupportFun_height hK w₂ x,
        inner_mgradient_innerSupportFun_height hK w₁ x]
      have hQ : K.innerSupportFun x.val * (K.gaussCurvature x)⁻¹ = coneVolumeDensity K x := by
        rw [coneVolumeDensity_def, div_eq_mul_inv]
      dsimp only [ℓ₁, ℓ₂]
      linear_combination
        (-p * ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ) * hQ + (-p * ⟪w₂, x.val⟫_ℝ * ⟪w₁, x.val⟫_ℝ) * hQ
    have hiT (a b : Euc n) : Integrable (fun x : Sph n ↦
        ⟪a, x.val⟫_ℝ * ⟪gradient K.innerSupportFun x.val, b⟫_ℝ * (K.gaussCurvature x)⁻¹ -
          ⟪a, x.val⟫_ℝ * ⟪b, x.val⟫_ℝ * coneVolumeDensity K x) σ :=
      (integrable_of_continuous_toSphere
        (((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).mul
          ((continuous_gradient_innerSupportFun_sphere hK).inner (𝕜 := ℝ) continuous_const)).mul
          ((continuous_gaussCurvature hK).inv₀ fun x ↦ hK.gaussCurvature_ne_zero x))).sub
        (integrable_of_continuous_toSphere
          (((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).mul
            (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal)).mul
            (continuous_coneVolumeDensity hK)))
    have hswap : (∫ x : Sph n, ⟪w₂, x.val⟫_ℝ * ⟪w₁, x.val⟫_ℝ * coneVolumeDensity K x ∂σ) =
        ∫ x : Sph n, ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ * coneVolumeDensity K x ∂σ :=
      integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
      integral_add (hiT w₁ w₂) (hiT w₂ w₁), hterm w₁ w₂, hterm w₂ w₁, real_inner_comm w₂ w₁, hswap]
    ring
  have heq := hway1.symm.trans hway2
  have hfac : ((n + 1 : ℕ) : ℝ) + p ≠ 0 := by
    intro h0'; exact hp (by linarith)
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul_zero : (((n + 1 : ℕ) : ℝ) + p) *
      ((∫ x : Sph n, ℓ₁ x * ℓ₂ x * coneVolumeDensity K x ∂σ) -
        (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ) = 0 := by
    have h2 : 2 * (((n + 1 : ℕ) : ℝ) + p) *
        ((∫ x : Sph n, ℓ₁ x * ℓ₂ x * coneVolumeDensity K x ∂σ) -
          (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ) = 0 := by
      have hcancel : ((n + 1 : ℕ) : ℝ) * (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) =
          coneVolumeTotal K := mul_div_cancel₀ _ hn1_ne
      linear_combination heq - (2 * ⟪w₁, w₂⟫_ℝ) * hcancel
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left hfac)

end Lemma42

/-! ### Section 3: Lemma 4.3 (`\label{some lemma}`, lines `533`--`575`) -/

section Lemma43

variable {n : ℕ}

/-- **Eq. `\eqref{s2:key-identity-I}`** (Section 4, lines `551`--`565`):
for `1 ≤ n`, if `K` is `C²_+` with `0 ∈ interior K`, $dV_K = h_K^p\, d\theta$, and
$p \ne -(n + 1)$, then for every $v \in \mathbb{R}^{n+1}$,
$$\int_{\mathbb{S}^n} h_K(x) \langle v, x \rangle\, dV_K(x)
  = \frac{p + 1}{n + 1 + p} \left(\int_{\mathbb{S}^n} dV_K\right) \langle c(K), v \rangle.$$ -/
theorem integral_innerSupportFun_mul_inner_coneVolume_eq_of_eq_rpow (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : p ≠ -((n + 1 : ℕ) : ℝ))
    (hdens : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      coneVolumeDensity K x = K.innerSupportFun x.val ^ p)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      ((p + 1) / (((n + 1 : ℕ) : ℝ) + p)) * coneVolumeTotal K *
        ⟪coneVolumeCentroid K, v⟫_ℝ := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let ℓ : Sph n → ℝ := fun y ↦ ⟪v, y.val⟫_ℝ
  let f : Sph n → ℝ := fun y ↦ K.innerSupportFun y.val ^ (p + 1)
  have hf_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f := contMDiff_rpow_innerSupportFun hK h0 (p + 1)
  have hℓ_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ℓ := (contMDiff_height_sphere v).of_le (by simp)
  -- Step 1: n ∫ h ⟨v, x⟩ dV = (p + 1) ∫ ⟨∇̄h, ∇̄ℓ⟩ dV
  have hibp_step :
      (n : ℝ) * (∫ x : Sph n, K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x ∂σ) =
        (p + 1) * (∫ x : Sph n, ⟪mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x,
          mgradient (𝓡 n) ℓ x⟫_ℝ * coneVolumeDensity K x ∂σ) := by
    have hibp := integral_mul_laplaceBeltrami_toSphere hf_c1 hℓ_c2
    have hneg := neg_eq_iff_eq_neg.mpr hibp
    have hlhs :
        -(∫ x : Sph n, f x * laplaceBeltrami (𝓡 n) ℓ x ∂σ) =
          (n : ℝ) *
            ∫ x : Sph n, K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x ∂σ := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hh_pos : 0 < K.innerSupportFun x.val := innerSupportFun_pos_of_zero_mem_interior h0 x
      dsimp only [f, ℓ]
      rw [PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere (d := n) v x,
        Real.rpow_add hh_pos, Real.rpow_one, ← hdens x]
      ring
    have hrhs :
        (∫ x : Sph n, ⟪mgradient (𝓡 n) f x, mgradient (𝓡 n) ℓ x⟫_ℝ ∂σ) =
          (p + 1) * ∫ x : Sph n, ⟪mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x,
            mgradient (𝓡 n) ℓ x⟫_ℝ * coneVolumeDensity K x ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [f]
      rw [mgradient_rpow_innerSupportFun hK h0 (p + 1) x, add_sub_cancel_right, ← hdens x,
        real_inner_smul_left]
      ring
    rw [← hlhs, ← hrhs, hneg]
  -- Step 2: ∫ ⟨Dh, v⟩ dV = ∫ h ⟨v, x⟩ dV + ∫ ⟨∇̄h, ∇̄ℓ⟩ dV = (coneVolumeTotal K) ⟨c(K), v⟩
  have hcent :
      (∫ x : Sph n, ⟪gradient K.innerSupportFun x.val, v⟫_ℝ * coneVolumeDensity K x ∂σ) =
        coneVolumeTotal K * ⟪coneVolumeCentroid K, v⟫_ℝ := by
    have hV_pos : 0 < coneVolumeTotal K := coneVolumeTotal_pos hK h0
    have hint_vec : Integrable (fun x : Sph n ↦
        coneVolumeDensity K x • gradient K.innerSupportFun x.val) σ :=
      integrable_of_continuous_toSphere
        ((continuous_coneVolumeDensity hK).smul (continuous_gradient_innerSupportFun_sphere hK))
    rw [coneVolumeCentroid_def, real_inner_smul_left, real_inner_comm]
    change _ = coneVolumeTotal K * ((coneVolumeTotal K)⁻¹ *
      (innerSL ℝ v) (∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ))
    rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul,
      ← (innerSL ℝ v).integral_comp_comm hint_vec]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    ring
  have hsplit :
      (∫ x : Sph n, ⟪gradient K.innerSupportFun x.val, v⟫_ℝ * coneVolumeDensity K x ∂σ) =
        (∫ x : Sph n, K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x ∂σ) +
          ∫ x : Sph n, ⟪mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x,
            mgradient (𝓡 n) ℓ x⟫_ℝ * coneVolumeDensity K x ∂σ := by
    have hi1 : Integrable (fun x : Sph n ↦
        K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x) σ :=
      integrable_of_continuous_toSphere
        ((((contMDiff_innerSupportFun_sphere hK).continuous).mul hℓ_c2.continuous).mul
          (continuous_coneVolumeDensity hK))
    have hi2 : Integrable (fun x : Sph n ↦
        ⟪mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x,
          mgradient (𝓡 n) ℓ x⟫_ℝ * coneVolumeDensity K x) σ :=
      integrable_of_continuous_toSphere
        ((continuous_inner_mgradient
          ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two) (hℓ_c2.of_le one_le_two)).mul
          (continuous_coneVolumeDensity hK))
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ℓ]
    rw [inner_mgradient_innerSupportFun_height hK v x]
    ring
  -- Combine Step 1 and Step 2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : ((n + 1 : ℕ) : ℝ) + p ≠ 0 := by intro h0'; exact hp (by linarith)
  have halg :
      (n : ℝ) * (((n + 1 : ℕ) : ℝ) + p) *
          (∫ x : Sph n, K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x ∂σ) =
        (n : ℝ) * (p + 1) * (coneVolumeTotal K * ⟪coneVolumeCentroid K, v⟫_ℝ) := by
    rw [← hcent, hsplit]
    push_cast
    linear_combination (n : ℝ) * hibp_step
  have hcancel :
      (((n + 1 : ℕ) : ℝ) + p) *
          (∫ x : Sph n, K.innerSupportFun x.val * ⟪v, x.val⟫_ℝ * coneVolumeDensity K x ∂σ) =
        (p + 1) * (coneVolumeTotal K * ⟪coneVolumeCentroid K, v⟫_ℝ) :=
    mul_left_cancel₀ hn_ne (by linarith)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hden_ne]
  linarith

/-- **Lemma 4.3** (`\label{some lemma}`, lines `533`--`575`):
for any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `0 ∈ interior K`,
$dV_K = h_K^p\, d\theta$, and $p \ne -(n + 1)$,
$$\int_{\mathbb{S}^n} \|\bar{\nabla} h\|^2\, dV_K =
  \int_{\mathbb{S}^n} \|\bar{\nabla} \tilde{h}\|^2\, dV_K +
  \frac{n (n + 1 - p) \|c(K)\|^2}{(n + 1)(n + 1 + p)} \int_{\mathbb{S}^n} dV_K.$$ -/
theorem integral_norm_sq_mgradient_eq_shifted_add
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : p ≠ -((n + 1 : ℕ) : ℝ))
    (hdens : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      coneVolumeDensity K x = K.innerSupportFun x.val ^ p) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
        ((n : ℝ) * (((n + 1 : ℕ) : ℝ) - p) * ‖coneVolumeCentroid K‖ ^ 2 /
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + p))) * coneVolumeTotal K := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm0 (L : ConvexBody (Euc 0)) (x : Sph 0) :
        mgradient (𝓡 0) (L.innerSupportFun ∘ Subtype.val) x = 0 := by
      have : Subsingleton (TangentSpace (𝓡 0) x) :=
        Module.finrank_zero_iff.mp
          ((TauCeti.sphereTangentEquiv x).toLinearEquiv.finrank_eq.trans
            (finrank_orth_span_sphere (Nat.le_add_left 1 0) x))
      exact Subsingleton.elim _ _
    simp [hm0]
  · let c : Euc n := coneVolumeCentroid K
    have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
    have hV_pos : 0 < coneVolumeTotal K := coneVolumeTotal_pos hK h0
    -- Pointwise identity: ‖∇̄h‖² - ‖∇̄h̃‖² = 2 ⟨Dh, c⟩ - ‖c‖² - 2 h ⟨c, x⟩ + ⟨c, x⟩²
    have hpt (x : Sph n) :
        ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 * coneVolumeDensity K x -
          ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x =
          (2 * (⟪gradient K.innerSupportFun x.val, c⟫_ℝ * coneVolumeDensity K x) -
            ‖c‖ ^ 2 * coneVolumeDensity K x) -
            (2 * (K.innerSupportFun x.val * ⟪c, x.val⟫_ℝ * coneVolumeDensity K x) -
              ⟪c, x.val⟫_ℝ * ⟪c, x.val⟫_ℝ * coneVolumeDensity K x) := by
      have h1 := norm_gradient_innerSupportFun_sq_eq hK x
      have h2 := norm_gradient_innerSupportFun_sq_eq hKtilde x
      have h3 : gradient (shiftedBody K).innerSupportFun x.val =
          gradient K.innerSupportFun x.val - c :=
        gradient_innerSupportFun_shiftedBody hK (sphere_val_ne_zeroU x)
      have h4 : (shiftedBody K).innerSupportFun x.val = K.innerSupportFun x.val - ⟪c, x.val⟫_ℝ :=
        innerSupportFun_shiftedBody K x.val
      rw [h3, h4, norm_sub_sq_real] at h2
      linear_combination (coneVolumeDensity K x) * (h2 - h1)
    have hi_h : Integrable (fun x : Sph n ↦
        ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 * coneVolumeDensity K x) σ :=
      integrable_of_continuous_toSphere
        ((continuous_norm_sq_mgradient_innerSupportFun hK).mul (continuous_coneVolumeDensity hK))
    have hi_ht : Integrable (fun x : Sph n ↦
        ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
          coneVolumeDensity K x) σ :=
      integrable_of_continuous_toSphere
        ((continuous_norm_sq_mgradient_innerSupportFun hKtilde).mul
          (continuous_coneVolumeDensity hK))
    have hi_g : Integrable (fun x : Sph n ↦
        2 * (⟪gradient K.innerSupportFun x.val, c⟫_ℝ * coneVolumeDensity K x)) σ :=
      (integrable_of_continuous_toSphere
        (((continuous_gradient_innerSupportFun_sphere hK).inner (𝕜 := ℝ) continuous_const).mul
          (continuous_coneVolumeDensity hK))).const_mul 2
    have hi_c : Integrable (fun x : Sph n ↦ ‖c‖ ^ 2 * coneVolumeDensity K x) σ :=
      (integrable_of_continuous_toSphere (continuous_coneVolumeDensity hK)).const_mul _
    have hi_hx : Integrable (fun x : Sph n ↦
        2 * (K.innerSupportFun x.val * ⟪c, x.val⟫_ℝ * coneVolumeDensity K x)) σ :=
      (integrable_of_continuous_toSphere
        ((((contMDiff_innerSupportFun_sphere hK).continuous).mul
          (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal)).mul
          (continuous_coneVolumeDensity hK))).const_mul 2
    have hi_xx : Integrable (fun x : Sph n ↦
        ⟪c, x.val⟫_ℝ * ⟪c, x.val⟫_ℝ * coneVolumeDensity K x) σ :=
      integrable_of_continuous_toSphere
        (((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).mul
          (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal)).mul
          (continuous_coneVolumeDensity hK))
    have hcent_c :
        (∫ x : Sph n, ⟪gradient K.innerSupportFun x.val, c⟫_ℝ * coneVolumeDensity K x ∂σ) =
          ‖c‖ ^ 2 * coneVolumeTotal K := by
      have hint_vec : Integrable (fun x : Sph n ↦
          coneVolumeDensity K x • gradient K.innerSupportFun x.val) σ :=
        integrable_of_continuous_toSphere
          ((continuous_coneVolumeDensity hK).smul (continuous_gradient_innerSupportFun_sphere hK))
      have hcv : ⟪c, c⟫_ℝ = ‖c‖ ^ 2 := real_inner_self_eq_norm_sq c
      rw [← hcv]
      conv_rhs => arg 1; arg 2; dsimp only [c]; rw [coneVolumeCentroid_def]
      rw [real_inner_smul_left, mul_comm _ (coneVolumeTotal K), ← mul_assoc,
        mul_inv_cancel₀ hV_pos.ne', one_mul, real_inner_comm]
      change _ = (innerSL ℝ c)
        (∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ)
      rw [← (innerSL ℝ c).integral_comp_comm hint_vec]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
      ring
    have hI := integral_innerSupportFun_mul_inner_coneVolume_eq_of_eq_rpow hn hK h0 hp hdens c
    rw [real_inner_self_eq_norm_sq] at hI
    have hII := integral_inner_mul_inner_coneVolume_eq_of_eq_rpow hK h0 hp hdens c c
    rw [real_inner_self_eq_norm_sq] at hII
    have hdiff :
        (∫ x : Sph n, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x ∂σ) -
          (∫ x : Sph n, ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x ∂σ) =
          (2 * (‖c‖ ^ 2 * coneVolumeTotal K) - ‖c‖ ^ 2 * coneVolumeTotal K) -
            (2 * (((p + 1) / (((n + 1 : ℕ) : ℝ) + p)) * coneVolumeTotal K * ‖c‖ ^ 2) -
              (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ‖c‖ ^ 2) := by
      have hi_gc : Integrable (fun x : Sph n ↦
          2 * (⟪gradient K.innerSupportFun x.val, c⟫_ℝ * coneVolumeDensity K x) -
            ‖c‖ ^ 2 * coneVolumeDensity K x) σ := hi_g.sub hi_c
      have hi_hxx : Integrable (fun x : Sph n ↦
          2 * (K.innerSupportFun x.val * ⟪c, x.val⟫_ℝ * coneVolumeDensity K x) -
            ⟪c, x.val⟫_ℝ * ⟪c, x.val⟫_ℝ * coneVolumeDensity K x) σ := hi_hx.sub hi_xx
      rw [← integral_sub hi_h hi_ht, integral_congr_ae (.of_forall hpt),
        integral_sub hi_gc hi_hxx,
        integral_sub hi_g hi_c, integral_sub hi_hx hi_xx,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hcent_c, ← coneVolumeTotal_def, hI, hII]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden_ne : ((n + 1 : ℕ) : ℝ) + p ≠ 0 := by intro h0'; exact hp (by linarith)
    have hrat :
        (2 * (‖c‖ ^ 2 * coneVolumeTotal K) - ‖c‖ ^ 2 * coneVolumeTotal K) -
            (2 * (((p + 1) / (((n + 1 : ℕ) : ℝ) + p)) * coneVolumeTotal K * ‖c‖ ^ 2) -
              (coneVolumeTotal K / ((n + 1 : ℕ) : ℝ)) * ‖c‖ ^ 2) =
          ((n : ℝ) * (((n + 1 : ℕ) : ℝ) - p) * ‖c‖ ^ 2 /
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + p))) * coneVolumeTotal K := by
      field_simp [hn1_ne, hden_ne]
      push_cast
      ring
    linarith

end Lemma43

/-! ### Section 4: `[IM23a, (4.4)]`, Theorem 4.1 (`p ∈ (-n - 1, 0]`), and Introduction Theorem -/

section Theorem41

variable {n : ℕ}

/-- **Eq. `(4.4)` of `[IM23a]`** (Section 4, line `580`, derived from Lemma 3.1):
if `K` is `C²_+` with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$,
`0 ∈ interior K`, $dV_K = h_K^p\, d\theta$, and $-(n + 1) < p$, then
$$\int_{\mathbb{S}^n} \|\bar{\nabla} h\|^2\, dV_K \le
  \frac{n \|c(K)\|^2}{n + 1 + p} \int_{\mathbb{S}^n} dV_K.$$ -/
theorem integral_norm_sq_mgradient_le_of_eq_rpow
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp : -((n + 1 : ℕ) : ℝ) < p)
    (hdens : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      coneVolumeDensity K x = K.innerSupportFun x.val ^ p) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      ((n : ℝ) * ‖coneVolumeCentroid K‖ ^ 2 / (((n + 1 : ℕ) : ℝ) + p)) * coneVolumeTotal K := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have h31 := mul_integral_norm_sq_gradient_coneVolume_le hK hK3 h0
  have hV_pos : 0 < coneVolumeTotal K := coneVolumeTotal_pos hK h0
  -- Split ∫ ‖Dh‖² dV = ∫ h² dV + ∫ ‖∇̄h‖² dV
  have hi_h2 : Integrable (fun x : Sph n ↦
      K.innerSupportFun x.val ^ 2 * coneVolumeDensity K x) σ :=
    integrable_of_continuous_toSphere
      (((contMDiff_innerSupportFun_sphere hK).continuous.pow 2).mul
        (continuous_coneVolumeDensity hK))
  have hi_grad : Integrable (fun x : Sph n ↦
      ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 * coneVolumeDensity K x) σ :=
    integrable_of_continuous_toSphere
      ((continuous_norm_sq_mgradient_innerSupportFun hK).mul (continuous_coneVolumeDensity hK))
  have hlhs_split :
      (∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x ∂σ) =
        (∫ x : Sph n, K.innerSupportFun x.val ^ 2 * coneVolumeDensity K x ∂σ) +
          ∫ x : Sph n, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x ∂σ := by
    rw [← integral_add hi_h2 hi_grad]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_gradient_innerSupportFun_sq_eq hK x]; ring
  -- Evaluate ∫ h (Δ̄h + n h) dV = -(p + 1) ∫ ‖∇̄h‖² dV + n ∫ h² dV
  have hcont_lap : Continuous (fun x : Sph n ↦
      laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) := by
    have heq : (fun x : Sph n ↦ laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) =
        fun x : Sph n ↦ (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * K.innerSupportFun x.val) - (n : ℝ) * K.innerSupportFun x.val :=
      funext fun _ ↦ by ring
    rw [heq]
    exact (continuous_laplaceBeltrami_add hK).sub
      (continuous_const.mul (contMDiff_innerSupportFun_sphere hK).continuous)
  have hrhs_split :
      (∫ x : Sph n, K.innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.val) * coneVolumeDensity K x ∂σ) =
        -(p + 1) * (∫ x : Sph n, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x ∂σ) +
          (n : ℝ) * (∫ x : Sph n, K.innerSupportFun x.val ^ 2 * coneVolumeDensity K x ∂σ) := by
    have hpt (x : Sph n) :
        K.innerSupportFun x.val *
            (laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.val) * coneVolumeDensity K x =
          K.innerSupportFun x.val ^ (p + 1) *
            laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
          (n : ℝ) * (K.innerSupportFun x.val ^ 2 * coneVolumeDensity K x) := by
      have hh_pos : 0 < K.innerSupportFun x.val := innerSupportFun_pos_of_zero_mem_interior h0 x
      rw [hdens x, Real.rpow_add hh_pos, Real.rpow_one]
      ring
    have hi_lap : Integrable (fun x : Sph n ↦
        K.innerSupportFun x.val ^ (p + 1) *
          laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) σ :=
      integrable_of_continuous_toSphere
        ((contMDiff_rpow_innerSupportFun hK h0 (p + 1)).continuous.mul hcont_lap)
    have hibp := integral_mul_laplaceBeltrami_toSphere
      (contMDiff_rpow_innerSupportFun hK h0 (p + 1)) (contMDiff_innerSupportFun_sphere hK)
    have hgrad_ibp :
        (∫ x : Sph n, ⟪mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.val ^ (p + 1)) x,
            mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x⟫_ℝ ∂σ) =
          (p + 1) * ∫ x : Sph n, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [mgradient_rpow_innerSupportFun hK h0 (p + 1) x, add_sub_cancel_right, ← hdens x,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [integral_congr_ae (.of_forall hpt), integral_add hi_lap (hi_h2.const_mul (n : ℝ)),
      integral_const_mul, hibp, hgrad_ibp]
    ring
  -- Express ‖∫ Dh dV‖² / V = ‖c(K)‖² V
  have hcent_norm :
      ‖∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ‖ ^ 2 /
          coneVolumeTotal K =
        ‖coneVolumeCentroid K‖ ^ 2 * coneVolumeTotal K := by
    rw [coneVolumeCentroid_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le),
      mul_pow, inv_pow]
    dsimp only [σ]
    field_simp [hV_pos.ne']
  rw [hlhs_split, hrhs_split, mul_div_assoc, hcent_norm] at h31
  have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) + p := by linarith
  have hmul_le :
      (((n + 1 : ℕ) : ℝ) + p) *
          (∫ x : Sph n, ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
            coneVolumeDensity K x ∂σ) ≤
        (n : ℝ) * ‖coneVolumeCentroid K‖ ^ 2 * coneVolumeTotal K := by
    push_cast at h31 ⊢
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]
  exact hmul_le

/-- **Theorem 4.1** (`\label{s2:main-thm}`, $C^3$-regularity form for $p \in (-n - 1, 0]$,
lines `485`--`487` and `577`--`588`):
for `1 ≤ n`, if `K` is `C²_+` with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$,
`0 ∈ interior K`, $-(n + 1) < p \le 0$, and $\mathcal{K}_K = h_K^{1 - p}$ on $\mathbb{S}^n$, then
$K$ is the unit ball $B$. -/
theorem eq_closedUnitBall_of_gaussCurvature_eq_rpow (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp_gt : -((n + 1 : ℕ) : ℝ) < p) (hp_le : p ≤ 0)
    (hcurv : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.val ^ (1 - p)) :
    K = closedUnitBall (EuclideanSpace ℝ (Fin (n + 1))) := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hdens (x : Sph n) : coneVolumeDensity K x = K.innerSupportFun x.val ^ p := by
    have hh_pos : 0 < K.innerSupportFun x.val := innerSupportFun_pos_of_zero_mem_interior h0 x
    rw [coneVolumeDensity_def, hcurv x]
    conv_lhs => arg 1; rw [← Real.rpow_one (K.innerSupportFun x.val)]
    rw [← Real.rpow_sub hh_pos]
    congr 1; ring
  have hp_ne : p ≠ -((n + 1 : ℕ) : ℝ) := hp_gt.ne'
  have hlem43 := integral_norm_sq_mgradient_eq_shifted_add hK h0 hp_ne hdens
  have him23 := integral_norm_sq_mgradient_le_of_eq_rpow hK hK3 h0 hp_gt hdens
  have hV_pos : 0 < coneVolumeTotal K := coneVolumeTotal_pos hK h0
  have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) + p := by linarith
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  -- Deduce ∫ ‖∇̄h̃‖² dV ≤ (n p ‖c‖² / ((n+1)(n+1+p))) V ≤ 0
  have hint_le_zero :
      (∫ x : Sph n, ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
        coneVolumeDensity K x ∂σ) ≤ 0 := by
    have hdiff_eq :
        ((n : ℝ) * ‖coneVolumeCentroid K‖ ^ 2 / (((n + 1 : ℕ) : ℝ) + p)) * coneVolumeTotal K -
            ((n : ℝ) * (((n + 1 : ℕ) : ℝ) - p) * ‖coneVolumeCentroid K‖ ^ 2 /
              (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + p))) * coneVolumeTotal K =
          ((n : ℝ) * p * ‖coneVolumeCentroid K‖ ^ 2 /
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + p))) * coneVolumeTotal K := by
      field_simp [hn1_pos.ne', hden_pos.ne']
      ring
    have hnp_le : ((n : ℝ) * p * ‖coneVolumeCentroid K‖ ^ 2 /
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + p))) * coneVolumeTotal K ≤ 0 := by
      have hnum_le : (n : ℝ) * p * ‖coneVolumeCentroid K‖ ^ 2 ≤ 0 := by
        have h1 : (n : ℝ) * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hp_le
        exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hnum_le (mul_pos hn1_pos hden_pos).le) hV_pos.le
    linarith
  have hKtilde : (shiftedBody K).IsC2Plus := isC2Plus_shiftedBody hK
  have hint_nn : 0 ≤ ∫ x : Sph n,
      ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
        coneVolumeDensity K x ∂σ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (coneVolumeDensity_pos hK h0 x).le
  have hint_zero :
      (∫ x : Sph n, ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 *
        coneVolumeDensity K x ∂σ) = 0 := le_antisymm hint_le_zero hint_nn
  -- Hence ∇̄h̃ ≡ 0 on S^n, so h̃ ≡ r and K = c(K) + B(0, r)
  have hmgrad_zero (x : Sph n) :
      mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x = 0 := by
    have hpt0 := eq_zero_of_integral_eq_zero_of_continuous_nonneg
      ((continuous_norm_sq_mgradient_innerSupportFun hKtilde).mul
        (continuous_coneVolumeDensity hK))
      (fun y ↦ mul_nonneg (sq_nonneg _) (coneVolumeDensity_pos hK h0 y).le)
      hint_zero x
    have hsq0 : ‖mgradient (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hpt0).resolve_right (coneVolumeDensity_pos hK h0 x).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  obtain ⟨r, hr_const⟩ := eq_const_of_mgradient_eq_zero_sphere hn
    ((contMDiff_innerSupportFun_sphere hKtilde).of_le one_le_two) hmgrad_zero
  have hsupp (x : Sph n) : K.innerSupportFun x.val = r + ⟪x.val, coneVolumeCentroid K⟫_ℝ := by
    have h := hr_const x
    change (shiftedBody K).innerSupportFun x.val = r at h
    rw [innerSupportFun_shiftedBody] at h
    rw [real_inner_comm]
    linarith
  obtain ⟨hr_pos, hK_ball⟩ := eq_vadd_closedBall_of_innerSupportFun_eq_add_inner h0 hsupp
  -- From K = c + B(0, r), K.gaussCurvature is identically (r^n)⁻¹
  have hcurv_ball (x : Sph n) : K.gaussCurvature x = (r ^ n)⁻¹ := by
    have hB2 : ContDiffOn ℝ 2
        (ConvexBody.closedBall (0 : Euc n) r hr_pos.le).innerSupportFun ({0}ᶜ : Set (Euc n)) :=
      (isC2Plus_iff.mp (IsC2Plus.closedBall 0 hr_pos)).1
    rw [hK_ball, gaussCurvature_vadd hB2 (coneVolumeCentroid K) x,
      ConvexBody.gaussCurvature_closedBall 0 hr_pos x, finrank_euclideanSpace_fin,
      Nat.add_sub_cancel]
  -- Since 1 - p > 0, h^{1 - p} = (r^n)⁻¹ forces h constant, hence c(K) = 0 and r = 1
  have h1mp_pos : 0 < 1 - p := by linarith
  have hc_zero : coneVolumeCentroid K = 0 := by
    by_contra hc_ne
    let u : Sph n := unitDirU hc_ne
    have hpos1 : 0 < K.innerSupportFun u.val := innerSupportFun_pos_of_zero_mem_interior h0 u
    have hpos2 : 0 < K.innerSupportFun (-u).val := innerSupportFun_pos_of_zero_mem_interior h0 (-u)
    have heq_pow : K.innerSupportFun u.val ^ (1 - p) = K.innerSupportFun (-u).val ^ (1 - p) := by
      rw [← hcurv u, ← hcurv (-u), hcurv_ball u, hcurv_ball (-u)]
    have heq_h : K.innerSupportFun u.val = K.innerSupportFun (-u).val := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ (1 - p)⁻¹) heq_pow
      rwa [← Real.rpow_mul hpos1.le, ← Real.rpow_mul hpos2.le,
        mul_inv_cancel₀ h1mp_pos.ne', Real.rpow_one, Real.rpow_one] at h1
    rw [hsupp u, hsupp (-u)] at heq_h
    change r + ⟪u.val, coneVolumeCentroid K⟫_ℝ = r + ⟪-u.val, coneVolumeCentroid K⟫_ℝ at heq_h
    rw [inner_neg_left] at heq_h
    have hin0 : ⟪u.val, coneVolumeCentroid K⟫_ℝ = 0 := by linarith
    have hnorm0 : ‖coneVolumeCentroid K‖ = 0 := by
      have h1 : ⟪u.val, coneVolumeCentroid K⟫_ℝ = ‖coneVolumeCentroid K‖ := by
        dsimp only [u, unitDirU]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_pos_iff.mpr hc_ne).ne', one_mul]
      linarith
    exact hc_ne (norm_eq_zero.mp hnorm0)
  have hr_one : r = 1 := by
    let x₀ : Sph n := northPoleU n
    have h1 := hcurv x₀
    rw [hcurv_ball x₀, hsupp x₀, hc_zero, inner_zero_right, add_zero] at h1
    have hpow : r ^ (((n : ℝ) + (1 - p))) = 1 := by
      rw [Real.rpow_add hr_pos, Real.rpow_natCast, ← h1, mul_inv_cancel₀ (pow_ne_zero n hr_pos.ne')]
    have hexp_pos : 0 < (n : ℝ) + (1 - p) := by positivity
    have h2 := congrArg (fun t : ℝ ↦ t ^ ((n : ℝ) + (1 - p))⁻¹) hpow
    rwa [← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hexp_pos.ne', Real.rpow_one,
      Real.one_rpow] at h2
  rw [hK_ball, hc_zero, zero_vadd]
  apply SetLike.coe_injective
  rw [coe_closedBall, coe_closedUnitBall, hr_one]

/-- **Theorem 4.1** (`\label{s2:main-thm}`, smooth strictly convex form for $p \in (-n - 1, 0]$,
lines `485`--`487` and `577`--`588`):
for `1 ≤ n`, if `K` is a smooth, strictly convex body in $\mathbb{R}^{n+1}$ with
`0 ∈ interior K` solving $\mathcal{K}_K = h_K^{1 - p}$ for some $p \in (-n - 1, 0]$, then
$K$ is the unit ball $B$. -/
theorem theorem_4_1_uniqueness (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {p : ℝ} (hp_gt : -((n + 1 : ℕ) : ℝ) < p) (hp_le : p ≤ 0)
    (hcurv : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.val ^ (1 - p)) :
    K = closedUnitBall (EuclideanSpace ℝ (Fin (n + 1))) :=
  eq_closedUnitBall_of_gaussCurvature_eq_rpow hn hK.isC2Plus (hK.contDiffOn_of_le (by simp))
    h0 hp_gt hp_le hcurv

/-- **Introduction uniqueness theorem** (Firey--Gage--Andrews--Choi--Daskalopoulos,
lines `251`--`254`, $p = 0$ specialization of Theorem 4.1):
for `1 ≤ n`, if `K` is a smooth, strictly convex body in $\mathbb{R}^{n+1}$ with
`0 ∈ interior K` and $\mathcal{K}_K = h_K$ (equivalently, constant cone-volume density
$h_K / \mathcal{K}_K \equiv 1$), then $K$ is the unit ball $B$. -/
theorem eq_closedUnitBall_of_gaussCurvature_eq_innerSupportFun (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hcurv : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.gaussCurvature x = K.innerSupportFun x.val) :
    K = closedUnitBall (EuclideanSpace ℝ (Fin (n + 1))) :=
  theorem_4_1_uniqueness hn hK h0 (p := 0) (neg_lt_zero.mpr (by positivity)) le_rfl fun x ↦ by
    rw [sub_zero, Real.rpow_one, hcurv x]

/-- Concrete witness: the unit ball `closedUnitBall` is smooth, strictly convex, contains the
origin in its interior, and satisfies $\mathcal{K}_B = h_B^{1 - p}$ for every $p \in \mathbb{R}$.
-/
theorem closedUnitBall_gaussCurvature_eq_rpow (n : ℕ) (p : ℝ) :
    let B := closedUnitBall (EuclideanSpace ℝ (Fin (n + 1)))
    B.IsSmoothStrictlyConvex ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        B.gaussCurvature x = B.innerSupportFun x.val ^ (1 - p) := by
  intro B
  have hB_eq : B = ConvexBody.closedBall (0 : Euc n) 1 zero_le_one :=
    SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm)
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [hB_eq]; exact IsSmoothStrictlyConvex.closedBall 0 zero_lt_one
  · rw [coe_closedUnitBall, interior_closedBall 0 one_ne_zero]; exact mem_ball_self zero_lt_one
  · rw [hB_eq, ConvexBody.gaussCurvature_closedBall_one, ← hB_eq, innerSupportFun_closedUnitBall,
      norm_eq_of_mem_sphere x, Real.one_rpow]

end Theorem41

end Papers.arxiv_2408_06172
