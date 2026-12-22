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

public import Papers.arxiv_2408_06172.Stability

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# $L^2$-to-Hausdorff Comparison, Uniform Diameter Bound, and Corollary 1.2

Formalizes Lemma 3.4 (`[Sch14, Lem. 7.6.4]`, `\eqref{s1:L2-to-Linfty}`, lines `423`--`429`),
Proposition 3.5 (`\label{s1:thm-upper-bound-support}`, lines `431`--`477`), and Corollary 1.2
(`\label{main cor}`, lines `282`--`283` and `479`--`481`) of Y. Hu and M. N. Ivaki,
*Stability of the cone-volume measure with near constant density* (`arXiv:2408.06172v2`,
*Int. Math. Res. Not. IMRN* **2025**, rnaf062).

## Main declarations

- **Lemma 3.4 (`[Sch14, Lem. 7.6.4]`)**: `Papers.arxiv_2408_06172.schneiderAlpha`,
  `Papers.arxiv_2408_06172.schneiderAlpha_pos`,
  `Papers.arxiv_2408_06172.schneider_l2Dist_sq_ge`.
- **Proposition 3.5 (`\label{s1:thm-upper-bound-support}`)**:
  `Papers.arxiv_2408_06172.exists_eps_upper_bound_innerSupportFun`.
- **Corollary 1.2 (`\label{main cor}`)**:
  `Papers.arxiv_2408_06172.CFL22UniquenessFromC0Bound`,
  `Papers.arxiv_2408_06172.corollary_1_2_log_minkowski_uniqueness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06172

open MeasureTheory Metric Module Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace Pointwise

open _root_.ConvexBody

/-! ### Private measure-theoretic helpers (axis-aligned boxes & spherical caps) -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private def northPoleD (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

private def sphereToNorthPoleD {n : ℕ} (w : Sph n) : Euc n ≃ₗᵢ[ℝ] Euc n :=
  if w.val = (northPoleD n).val then LinearIsometryEquiv.refl ℝ (Euc n)
  else (ℝ ∙ (w.val - (northPoleD n).val))ᗮ.reflection

private lemma sphereToNorthPoleD_apply {n : ℕ} (w : Sph n) :
    sphereToNorthPoleD w w.val = (northPoleD n).val := by
  unfold sphereToNorthPoleD
  split_ifs with h
  · simpa using h
  · set u : Euc n := w.val - (northPoleD n).val
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr h
    have hu_norm_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
    have hnw : ‖w.val‖ = 1 := norm_eq_of_mem_sphere w
    have hne : ‖(northPoleD n).val‖ = 1 := norm_eq_of_mem_sphere (northPoleD n)
    have hnorm_sq : ‖u‖ ^ 2 = 2 * (1 - ⟪w.val, (northPoleD n).val⟫_ℝ) := by
      dsimp only [u]; rw [norm_sub_sq_real, hnw, hne]; ring
    have hinner : ⟪u, w.val⟫_ℝ = 1 - ⟪w.val, (northPoleD n).val⟫_ℝ := by
      dsimp only [u]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hnw, real_inner_comm (northPoleD n).val w.val]
      ring
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hcoeff : (2 : ℝ) * (⟪u, w.val⟫_ℝ / ‖u‖ ^ 2) = 1 := by
      rw [hinner, hnorm_sq]
      have hsub_ne : 1 - ⟪w.val, (northPoleD n).val⟫_ℝ ≠ 0 := by
        intro hz; apply hu_norm_ne; rw [hnorm_sq, hz, mul_zero]
      field_simp [hsub_ne]
    dsimp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [two_smul, ← add_smul, ← two_mul, (rfl : w.val - (northPoleD n).val = u), hcoeff,
      one_smul]
    abel

private lemma volume_real_closedBall_one_pos (n : ℕ) :
    0 < (volume : Measure (Euc n)).real (closedBall (0 : Euc n) 1) := by
  refine ENNReal.toReal_pos ?_ (isCompact_closedBall (0 : Euc n) 1).measure_lt_top.ne
  exact (Measure.measure_pos_of_nonempty_interior volume
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact mem_ball_self zero_lt_one⟩).ne'

private def coordBox {n : ℕ} (a b : Fin (n + 1) → ℝ) : Set (Euc n) :=
  {y : Euc n | ∀ i : Fin (n + 1), a i ≤ y i ∧ y i ≤ b i}

private lemma volume_real_coordBox {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i ≤ b i) :
    (volume : Measure (Euc n)).real (coordBox a b) = ∏ i : Fin (n + 1), (b i - a i) := by
  have hpre : coordBox a b =
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm ⁻¹' Set.Icc a b := by
    ext y
    simp only [coordBox, mem_ofPred_eq, mem_preimage, Set.mem_Icc, Pi.le_def]
    constructor
    · intro h; exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩
    · intro h i; exact ⟨h.1 i, h.2 i⟩
  rw [Measure.real, hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))

private lemma volume_sector_eq_mul_uniformSphere {n : ℕ} {C : Set (Sph n)}
    (hC : MeasurableSet C) :
    let sector : Set (Euc n) :=
      {y : Euc n | ∃ hy : y ≠ 0, ‖y‖ ≤ 1 ∧
        (⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne'])⟩ : Sph n) ∈ C}
    (volume : Measure (Euc n)) sector =
      (volume : Measure (Euc n)) (closedBall (0 : Euc n) 1) * uniformSphereMeasure (Euc n) C := by
  intro sector
  set μ : Measure (Euc n) := volume
  set σ : Measure (Sph n) := μ.toSphere
  have hrad_meas : Measurable (fun y : Euc n ↦ ‖y‖⁻¹ • y) :=
    (continuous_norm.measurable.inv).smul measurable_id
  have hsector_eq : sector = ({0}ᶜ : Set (Euc n)) ∩ closedBall 0 1 ∩
      ((fun y : Euc n ↦ ‖y‖⁻¹ • y) ⁻¹' (Subtype.val '' C)) := by
    ext y
    simp only [sector, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
      mem_closedBall_zero_iff, mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨hy, hle, hmem⟩
      exact ⟨⟨hy, hle⟩, ‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne']), hmem, rfl⟩
    · rintro ⟨⟨hy, hle⟩, z, hz, hmem, hzeq⟩
      refine ⟨hy, hle, ?_⟩
      convert hmem using 1
      exact Subtype.ext hzeq.symm
  have hC_img_meas : MeasurableSet ((Subtype.val : Sph n → Euc n) '' C) :=
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurableSet_image.mpr hC
  have hsector_meas : MeasurableSet sector := by
    rw [hsector_eq]
    exact (((measurableSet_singleton _).compl).inter measurableSet_closedBall).inter
      (hrad_meas hC_img_meas)
  let I : ℝ≥0∞ := ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂volume
  have hpolar_sector : μ sector = I * σ C := by
    have h1 : μ sector = ∫⁻ x : Euc n, sector.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
      (lintegral_indicator_one hsector_meas).symm
    rw [h1, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (measurable_const.indicator hsector_meas)]
    have hinner (u : Sph n) :
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ (Euc n) - 1)) *
            sector.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • u.val) ∂volume) =
          C.indicator (fun _ ↦ I) u := by
      have hdim : Module.finrank ℝ (Euc n) - 1 = n := by
        rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
      rw [hdim]
      by_cases hu : u ∈ C
      · rw [indicator_of_mem hu]
        have hcongr : ∀ t ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ n) * sector.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • u.val) =
              (Ioc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (s ^ n)) t := by
          intro t ht
          have ht_pos : 0 < t := ht
          have hnorm : ‖t • u.val‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one]
          have hne : t • u.val ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hnorm; linarith
          by_cases ht1 : t ≤ 1
          · have hmem : t • u.val ∈ sector := by
              refine ⟨hne, by linarith [hnorm], ?_⟩
              convert hu using 1
              apply Subtype.ext
              simp only [hnorm, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
            rw [indicator_of_mem hmem, mul_one,
              indicator_of_mem (⟨ht_pos, ht1⟩ : t ∈ Ioc 0 1)]
          · have hnmem : t • u.val ∉ sector := by
              rintro ⟨_, hle, _⟩; exact ht1 (by linarith [hnorm])
            rw [indicator_of_notMem hnmem, mul_zero,
              indicator_of_notMem (fun (h : t ∈ Ioc 0 1) ↦ ht1 h.2)]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self]
      · rw [indicator_of_notMem hu]
        refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        have hnorm : ‖t • u.val‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one]
        have hnmem : t • u.val ∉ sector := by
          rintro ⟨_, _, hmem⟩
          apply hu
          convert hmem using 1
          apply Subtype.ext
          simp only [hnorm, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rw [indicator_of_notMem hnmem, mul_zero]
        rfl
    rw [lintegral_congr hinner, lintegral_indicator_const hC]
  have hpolar_ball : μ (Metric.closedBall (0 : Euc n) 1) = I * σ univ := by
    have h1 : μ (Metric.closedBall (0 : Euc n) 1) =
        ∫⁻ x : Euc n, (Metric.closedBall (0 : Euc n) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
      (lintegral_indicator_one measurableSet_closedBall).symm
    rw [h1, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (measurable_const.indicator measurableSet_closedBall)]
    have hinner (u : Sph n) :
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ (Euc n) - 1)) *
            (Metric.closedBall (0 : Euc n) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • u.val) ∂volume) =
          I := by
      have hdim : Module.finrank ℝ (Euc n) - 1 = n := by
        rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
      rw [hdim]
      have hcongr : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ n) *
              (Metric.closedBall (0 : Euc n) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • u.val) =
            (Ioc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (s ^ n)) t := by
        intro t ht
        have ht_pos : 0 < t := ht
        have hnorm : ‖t • u.val‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one]
        by_cases ht1 : t ≤ 1
        · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (by linarith [hnorm])),
            mul_one, indicator_of_mem (⟨ht_pos, ht1⟩ : t ∈ Ioc 0 1)]
        · rw [indicator_of_notMem (by simp [hnorm, ht1]),
            mul_zero, indicator_of_notMem (fun (h : t ∈ Ioc 0 1) ↦ ht1 h.2)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
    rw [lintegral_congr hinner, lintegral_const]
  have hσ0 : σ univ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : σ univ ≠ ⊤ := measure_ne_top _ _
  rw [hpolar_sector, hpolar_ball, uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul]
  calc I * σ C = I * ((σ univ * (σ univ)⁻¹) * σ C) := by
        rw [ENNReal.mul_inv_cancel hσ0 hσtop, one_mul]
    _ = I * σ univ * ((σ univ)⁻¹ * σ C) := by ring

private lemma uniformSphereMeasure_cap_ge {n : ℕ} (hn : 1 ≤ n) (u₀ : Sph n)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2) :
    (4 * (3 * Real.sqrt (n : ℝ)) ^ n *
        (volume : Measure (Euc n)).real (closedBall (0 : Euc n) 1))⁻¹ * r ^ n ≤
      (uniformSphereMeasure (Euc n) {u : Sph n | ‖u.val - u₀.val‖ ≤ r}).toReal := by
  let Cu : Set (Sph n) := {u : Sph n | ‖u.val - u₀.val‖ ≤ r}
  let C0 : Set (Sph n) := {u : Sph n | ‖u.val - (northPoleD n).val‖ ≤ r}
  have hC0_meas : MeasurableSet C0 :=
    (isClosed_le ((continuous_subtypeVal.sub continuous_const).norm) continuous_const).measurableSet
  -- Reduce to northPoleD via orthogonal invariance
  have hμ_eq : uniformSphereMeasure (Euc n) Cu = uniformSphereMeasure (Euc n) C0 := by
    let L := sphereToNorthPoleD u₀
    let φ : Sph n → Sph n := Subtype.map L fun z hz ↦ by simpa using hz
    have hpre : φ ⁻¹' C0 = Cu := by
      ext u
      simp only [mem_preimage, C0, Cu, mem_ofPred_eq, φ, Subtype.map_coe]
      rw [← sphereToNorthPoleD_apply u₀, ← map_sub, L.norm_map]
    have hmeas_φ : AEMeasurable φ (uniformSphereMeasure (Euc n)) :=
      (L.continuous.measurable.subtype_map _).aemeasurable
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hmeas_φ hC0_meas, L.map_uniformSphereMeasure]
  rw [hμ_eq]
  -- Fit an axis-aligned box inside the unit sector over C0
  let s : ℝ := r / (6 * Real.sqrt (n : ℝ))
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs_pos : 0 < s := div_pos hr_pos (by positivity)
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 1 / 2 else -s
  let b : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 3 / 4 else s
  have hab : ∀ i, a i ≤ b i := fun i ↦ by
    dsimp only [a, b]; split_ifs <;> linarith
  let sector : Set (Euc n) :=
    {y : Euc n | ∃ hy : y ≠ 0, ‖y‖ ≤ 1 ∧
      (⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne'])⟩ : Sph n) ∈ C0}
  have hbox_sub : coordBox a b ⊆ sector := by
    intro y hy
    have hy0_lo : (1 / 2 : ℝ) ≤ y 0 := by simpa [a] using (hy 0).1
    have hy0_hi : y 0 ≤ 3 / 4 := by simpa [b] using (hy 0).2
    let e0 : Euc n := (northPoleD n).val
    let yp : Euc n := y - y 0 • e0
    have he0_apply (i : Fin (n + 1)) : e0 i = if i = 0 then 1 else 0 := by
      dsimp only [e0, northPoleD]
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
    have hyp_coord (i : Fin (n + 1)) : yp i = if i = 0 then 0 else y i := by
      simp only [yp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0_apply]
      split_ifs with hi
      · subst hi; ring
      · ring
    have hyp_norm_sq : ‖yp‖ ^ 2 ≤ (r / 6) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin (n + 1), ‖yp i‖ ^ 2 ≤
          ∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else s ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hyp_coord i]
        split_ifs with hi
        · simp
        · rw [Real.norm_eq_abs, sq_abs]
          have hlo : -s ≤ y i := by simpa [a, hi] using (hy i).1
          have hhi : y i ≤ s := by simpa [b, hi] using (hy i).2
          nlinarith
      have hcard : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else s ^ 2) = (n : ℝ) * s ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hns : (n : ℝ) * s ^ 2 = (r / 6) ^ 2 := by
        dsimp only [s]
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
      linarith
    have hyp_norm : ‖yp‖ ≤ r / 6 := by
      have h1 : Real.sqrt (‖yp‖ ^ 2) ≤ Real.sqrt ((r / 6) ^ 2) := Real.sqrt_le_sqrt hyp_norm_sq
      rwa [Real.sqrt_sq (norm_nonneg yp), Real.sqrt_sq (by linarith)] at h1
    have hy_decomp : y = y 0 • e0 + yp := by simp [yp]
    have hy_orth : ⟪y 0 • e0, yp⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, PiLp.smul_apply, smul_eq_mul, he0_apply, hyp_coord]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs <;> ring
    have hy_norm_sq : ‖y‖ ^ 2 = y 0 ^ 2 + ‖yp‖ ^ 2 := by
      conv_lhs => rw [hy_decomp]
      rw [norm_add_sq_real, hy_orth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere (northPoleD n), mul_one, sq_abs]
    have hy_norm_ge : (1 / 2 : ℝ) ≤ ‖y‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖yp‖]
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg y)] at h1
    have hy_ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hy_norm_le : ‖y‖ ≤ 1 := by
      have hsq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by nlinarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq zero_le_one] at h1
    have hy_norm_le_add : ‖y‖ ≤ y 0 + ‖yp‖ := by
      calc ‖y‖ = ‖y 0 • e0 + yp‖ := by rw [← hy_decomp]
        _ ≤ ‖y 0 • e0‖ + ‖yp‖ := norm_add_le _ _
        _ = y 0 + ‖yp‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith),
            norm_eq_of_mem_sphere (northPoleD n), mul_one]
    have hy0_le_norm : y 0 ≤ ‖y‖ := by
      have hsq : y 0 ^ 2 ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg ‖yp‖]
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq (norm_nonneg y)] at h1
    refine ⟨hy_ne, hy_norm_le, ?_⟩
    change ‖‖y‖⁻¹ • y - e0‖ ≤ r
    have hsplit : ‖y‖⁻¹ • y - e0 = (‖y‖⁻¹ * y 0 - 1) • e0 + ‖y‖⁻¹ • yp := by
      conv_lhs => arg 1; arg 2; rw [hy_decomp]
      rw [smul_add, smul_smul, sub_smul, one_smul]; abel
    have hny_pos : 0 < ‖y‖ := by linarith
    have h1 : ‖‖y‖⁻¹ • y - e0‖ ≤ |‖y‖⁻¹ * y 0 - 1| + ‖y‖⁻¹ * ‖yp‖ := by
      rw [hsplit]
      calc ‖(‖y‖⁻¹ * y 0 - 1) • e0 + ‖y‖⁻¹ • yp‖
          ≤ ‖(‖y‖⁻¹ * y 0 - 1) • e0‖ + ‖‖y‖⁻¹ • yp‖ := norm_add_le _ _
        _ = |‖y‖⁻¹ * y 0 - 1| + ‖y‖⁻¹ * ‖yp‖ := by
          rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (northPoleD n), mul_one,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny_pos.le)]
    have h2 : |‖y‖⁻¹ * y 0 - 1| = (‖y‖ - y 0) / ‖y‖ := by
      have hle1 : ‖y‖⁻¹ * y 0 ≤ 1 := by
        rw [inv_mul_le_iff₀ hny_pos, mul_one]; exact hy0_le_norm
      rw [abs_of_nonpos (by linarith)]
      field_simp [hny_pos.ne']
      ring
    have h3 : (‖y‖ - y 0) / ‖y‖ + ‖y‖⁻¹ * ‖yp‖ ≤ 4 * ‖yp‖ := by
      rw [inv_mul_eq_div, ← add_div]
      calc (‖y‖ - y 0 + ‖yp‖) / ‖y‖ ≤ (2 * ‖yp‖) / (1 / 2) := by
            have hnum : ‖y‖ - y 0 + ‖yp‖ ≤ 2 * ‖yp‖ := by linarith
            calc (‖y‖ - y 0 + ‖yp‖) / ‖y‖ ≤ (2 * ‖yp‖) / ‖y‖ :=
                  div_le_div_of_nonneg_right hnum hny_pos.le
              _ ≤ (2 * ‖yp‖) / (1 / 2) :=
                  div_le_div_of_nonneg_left (by linarith [norm_nonneg yp]) (by norm_num) hy_norm_ge
        _ = 4 * ‖yp‖ := by ring
    linarith
  have hvol_le : (volume : Measure (Euc n)).real (coordBox a b) ≤
      (volume : Measure (Euc n)).real (closedBall (0 : Euc n) 1) *
        (uniformSphereMeasure (Euc n) C0).toReal := by
    have hmeas_le : (volume : Measure (Euc n)) (coordBox a b) ≤
        (volume : Measure (Euc n)) (closedBall (0 : Euc n) 1) *
          uniformSphereMeasure (Euc n) C0 := by
      rw [← volume_sector_eq_mul_uniformSphere hC0_meas]
      exact measure_mono hbox_sub
    have htop : (volume : Measure (Euc n)) (closedBall (0 : Euc n) 1) *
        uniformSphereMeasure (Euc n) C0 ≠ ⊤ :=
      ENNReal.mul_ne_top (isCompact_closedBall (0 : Euc n) 1).measure_lt_top.ne
        (measure_ne_top _ _)
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono htop hmeas_le
  have hbox_val : (volume : Measure (Euc n)).real (coordBox a b) =
      (1 / 4 : ℝ) * (2 * s) ^ n := by
    rw [volume_real_coordBox hab, Fin.prod_univ_succ]
    simp only [a, b, ↓reduceIte, Fin.succ_ne_zero, sub_neg_eq_add, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have h2s : (2 * s) ^ n = ((3 * Real.sqrt (n : ℝ)) ^ n)⁻¹ * r ^ n := by
    dsimp only [s]
    have h2 : 2 * (r / (6 * Real.sqrt (n : ℝ))) = r / (3 * Real.sqrt (n : ℝ)) := by ring
    rw [h2, div_pow, div_eq_inv_mul]
  rw [hbox_val, h2s] at hvol_le
  have hB_pos := volume_real_closedBall_one_pos n
  have hdiv := div_le_div_of_nonneg_right hvol_le hB_pos.le
  rw [mul_div_cancel_left₀ _ hB_pos.ne'] at hdiv
  refine le_trans ?_ hdiv
  have hden_ne : (3 * Real.sqrt (n : ℝ)) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  apply le_of_eq
  field_simp [hB_pos.ne', hden_ne]

end Helpers

/-! ### Section 1: Lemma 3.4 (`[Sch14, Lem. 7.6.4]`, Eq. `(3.17)`) -/

section Lemma34

variable {n : ℕ}

/-- Explicit dimensional constant $\alpha_n > 0$ for Schneider's $L^2$-to-Hausdorff inequality
`[Sch14, Lem. 7.6.4]` (`\eqref{s1:L2-to-Linfty}`). -/
def schneiderAlpha (n : ℕ) : ℝ :=
  (16 * (6 * Real.sqrt (n : ℝ)) ^ n *
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
      (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹

/-- Definitional unfolding of `schneiderAlpha`. -/
theorem schneiderAlpha_def (n : ℕ) :
    schneiderAlpha n =
      (16 * (6 * Real.sqrt (n : ℝ)) ^ n *
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
          (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ := (rfl)

/-- Strict positivity $0 < \alpha_n$ for every $n \ge 1$. -/
theorem schneiderAlpha_pos (hn : 1 ≤ n) : 0 < schneiderAlpha n := by
  rw [schneiderAlpha_def]
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hB := volume_real_closedBall_one_pos n
  positivity

/-- **Lemma 3.4** (`[Sch14, Lem. 7.6.4]`, `\eqref{s1:L2-to-Linfty}`, lines `423`--`429`):
for `1 ≤ n` and any two convex bodies $K_1, K_2 \subset \mathbb{R}^{n+1}$,
$$\alpha_n \operatorname{diam}(K_1 \cup K_2)^{-n} \delta_H(K_1, K_2)^{n + 2} \le
  \delta_2(K_1, K_2)^2.$$ -/
theorem schneider_l2Dist_sq_ge (hn : 1 ≤ n)
    (K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    schneiderAlpha n *
        (Metric.diam ((K₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∪
          (K₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))) ^ n)⁻¹ *
        hausdorffSupportDist K₁ K₂ ^ (n + 2) ≤
      l2Dist K₁ K₂ ^ 2 := by
  let D : ℝ := Metric.diam ((K₁ : Set (Euc n)) ∪ (K₂ : Set (Euc n)))
  let f : Sph n → ℝ := fun u ↦ K₁.innerSupportFun u.val - K₂.innerSupportFun u.val
  let δ : ℝ := hausdorffSupportDist K₁ K₂
  have : Nonempty (Sph n) := ⟨northPoleD n⟩
  have hf_cont : Continuous f := by
    have hcont (L : ConvexBody (Euc n)) : Continuous (fun u : Sph n ↦ L.innerSupportFun u.val) := by
      obtain ⟨R, hR⟩ := L.isCompact.isBounded.subset_closedBall (0 : Euc n)
      let R' : NNReal := ⟨max R 0, le_max_right R 0⟩
      have hlip : LipschitzWith R' L.innerSupportFun := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [Real.dist_eq, dist_eq_norm, abs_le]
        have hside (a b : Euc n) :
            L.innerSupportFun a - L.innerSupportFun b ≤ (R' : ℝ) * ‖a - b‖ := by
          obtain ⟨y, hy, hya⟩ := L.exists_mem_inner_eq_innerSupportFun a
          have hyb := L.inner_le_innerSupportFun b hy
          have hny : ‖y‖ ≤ (R' : ℝ) := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
          calc L.innerSupportFun a - L.innerSupportFun b ≤ ⟪y, a - b⟫_ℝ := by
                rw [← hya, inner_sub_right]; linarith
            _ ≤ ‖y‖ * ‖a - b‖ := real_inner_le_norm y (a - b)
            _ ≤ (R' : ℝ) * ‖a - b‖ := mul_le_mul_of_nonneg_right hny (norm_nonneg _)
        exact ⟨by have := hside v u; rw [norm_sub_rev] at this; linarith, hside u v⟩
      exact hlip.continuous.comp continuous_subtypeVal
    exact (hcont K₁).sub (hcont K₂)
  have hU_bdd : Bornology.IsBounded ((K₁ : Set (Euc n)) ∪ (K₂ : Set (Euc n))) :=
    K₁.isCompact.isBounded.union K₂.isCompact.isBounded
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]; rw [hausdorffSupportDist_def]
    exact le_csSup_of_le (isCompact_range hf_cont.abs).bddAbove ⟨northPoleD n, rfl⟩ (abs_nonneg _)
  have hl2_nn : 0 ≤ sphereAvg
      (fun x ↦ (K₁.innerSupportFun x.val - K₂.innerSupportFun x.val) ^ 2) := by
    rw [sphereAvg_def]
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_one_toSphere_pos n).le
  by_cases hδ0 : δ = 0
  · change schneiderAlpha n * (D ^ n)⁻¹ * δ ^ (n + 2) ≤ l2Dist K₁ K₂ ^ 2
    rw [hδ0, zero_pow (by omega), mul_zero]
    exact sq_nonneg _
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
  -- Attainment of max |f| on S^n
  have hmax_mem : δ ∈ Set.range (fun u : Sph n ↦ |f u|) := by
    dsimp only [δ]; rw [hausdorffSupportDist_def]
    exact (isCompact_range hf_cont.abs).sSup_mem (Set.range_nonempty _)
  obtain ⟨u₀, hu₀⟩ := hmax_mem
  -- Bound |f(u)| ≤ D and D-Lipschitzness of f
  have hf_le_D (u : Sph n) : |f u| ≤ D := by
    obtain ⟨y₁, hy₁, h1⟩ := K₁.exists_mem_inner_eq_innerSupportFun u.val
    obtain ⟨y₂, hy₂, h2⟩ := K₂.exists_mem_inner_eq_innerSupportFun u.val
    rw [abs_le]; constructor
    · have hle : K₂.innerSupportFun u.val - K₁.innerSupportFun u.val ≤ ⟪y₂ - y₁, u.val⟫_ℝ := by
        rw [← h2, inner_sub_left]; linarith [K₁.inner_le_innerSupportFun u.val hy₁]
      have hcs := real_inner_le_norm (y₂ - y₁) u.val
      rw [norm_eq_of_mem_sphere u, mul_one, ← dist_eq_norm] at hcs
      have hd : dist y₂ y₁ ≤ D := Metric.dist_le_diam_of_mem hU_bdd (Or.inr hy₂) (Or.inl hy₁)
      linarith
    · have hle : K₁.innerSupportFun u.val - K₂.innerSupportFun u.val ≤ ⟪y₁ - y₂, u.val⟫_ℝ := by
        rw [← h1, inner_sub_left]; linarith [K₂.inner_le_innerSupportFun u.val hy₂]
      have hcs := real_inner_le_norm (y₁ - y₂) u.val
      rw [norm_eq_of_mem_sphere u, mul_one, ← dist_eq_norm] at hcs
      have hd : dist y₁ y₂ ≤ D := Metric.dist_le_diam_of_mem hU_bdd (Or.inl hy₁) (Or.inr hy₂)
      linarith
  have hδ_le_D : δ ≤ D := by rw [← hu₀]; exact hf_le_D u₀
  have hD_pos : 0 < D := hδ_pos.trans_le hδ_le_D
  have hf_lip (u v : Sph n) : |f u - f v| ≤ D * ‖u.val - v.val‖ := by
    have hside (a b : Sph n) : f a - f b ≤ D * ‖a.val - b.val‖ := by
      obtain ⟨y₁, hy₁, h1⟩ := K₁.exists_mem_inner_eq_innerSupportFun a.val
      obtain ⟨y₂, hy₂, h2⟩ := K₂.exists_mem_inner_eq_innerSupportFun b.val
      have hle : f a - f b ≤ ⟪y₁ - y₂, a.val - b.val⟫_ℝ := by
        dsimp only [f]
        have h1b := K₁.inner_le_innerSupportFun b.val hy₁
        have h2a := K₂.inner_le_innerSupportFun a.val hy₂
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        linarith
      have hcs := real_inner_le_norm (y₁ - y₂) (a.val - b.val)
      rw [← dist_eq_norm] at hcs
      have hd : dist y₁ y₂ ≤ D := Metric.dist_le_diam_of_mem hU_bdd (Or.inl hy₁) (Or.inr hy₂)
      exact hle.trans (hcs.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    rw [abs_le]
    exact ⟨by have := hside v u; rw [norm_sub_rev] at this; linarith, hside u v⟩
  -- Integrate f² over spherical cap of radius r = δ / (2 D)
  let r : ℝ := δ / (2 * D)
  have hr_pos : 0 < r := div_pos hδ_pos (by linarith)
  have hr_le : r ≤ 1 / 2 := by
    dsimp only [r]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let C : Set (Sph n) := {u : Sph n | ‖u.val - u₀.val‖ ≤ r}
  have hC_meas : MeasurableSet C :=
    (isClosed_le ((continuous_subtypeVal.sub continuous_const).norm) continuous_const).measurableSet
  set μ : Measure (Sph n) := uniformSphereMeasure (Euc n)
  have hl2_eq : l2Dist K₁ K₂ ^ 2 = ∫ u : Sph n, f u ^ 2 ∂μ := by
    dsimp only [μ]
    rw [l2Dist_def, Real.sq_sqrt hl2_nn, sphereAvg_def, uniformSphereMeasure_def,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, integral_const, smul_eq_mul,
      mul_one, Measure.real, div_eq_inv_mul]
  have hint_f2 : Integrable (fun u : Sph n ↦ f u ^ 2) μ :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow_cap : (δ / 2) ^ 2 * (μ C).toReal ≤ ∫ u : Sph n, f u ^ 2 ∂μ := by
    have h1 : (∫ _u in C, (δ / 2) ^ 2 ∂μ) ≤ ∫ u in C, f u ^ 2 ∂μ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn
        hint_f2.integrableOn hC_meas fun u hu ↦ ?_
      have hlip := hf_lip u u₀
      have hdiff : |f u₀| - |f u| ≤ |f u - f u₀| := by
        rw [abs_sub_comm (f u) (f u₀)]; exact abs_sub_abs_le_abs_sub (f u₀) (f u)
      have hDr : D * ‖u.val - u₀.val‖ ≤ δ / 2 := by
        calc D * ‖u.val - u₀.val‖ ≤ D * r := mul_le_mul_of_nonneg_left hu hD_pos.le
          _ = δ / 2 := by dsimp only [r]; field_simp [hD_pos.ne']
      have hfu_ge : δ / 2 ≤ |f u| := by linarith [hu₀]
      have hsq := pow_le_pow_left₀ (by linarith) hfu_ge 2
      rwa [sq_abs] at hsq
    have h2 : (∫ u in C, f u ^ 2 ∂μ) ≤ ∫ u : Sph n, f u ^ 2 ∂μ :=
      setIntegral_le_integral hint_f2 (.of_forall fun _ ↦ sq_nonneg _)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
    linarith
  have hcap := uniformSphereMeasure_cap_ge hn u₀ hr_pos hr_le
  rw [hl2_eq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hcap (sq_nonneg (δ / 2))).trans hlow_cap)
  have hB_pos := volume_real_closedBall_one_pos n
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hr_pow : r ^ n = (2 ^ n)⁻¹ * (D ^ n)⁻¹ * δ ^ n := by
    dsimp only [r]; rw [div_pow, mul_pow]; field_simp [hD_pos.ne']
  have h6_pow : (6 * Real.sqrt (n : ℝ)) ^ n = 2 ^ n * (3 * Real.sqrt (n : ℝ)) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have h3_ne : (3 * Real.sqrt (n : ℝ)) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  apply le_of_eq
  rw [schneiderAlpha_def, h6_pow, hr_pow, pow_add δ n 2]
  dsimp only [D]
  field_simp [hB_pos.ne', h3_ne, h2_ne, hD_pos.ne']
  ring

end Lemma34

/-! ### Section 2: Proposition 3.5 (`\label{s1:thm-upper-bound-support}`) & Corollary 1.2 -/

section Proposition35

variable {n : ℕ}

private lemma norm_le_of_ball_subset_and_volume_le {n : ℕ} (hn : 1 ≤ n)
    {L : ConvexBody (Euc n)} {r V : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : Euc n) r ⊆ (L : Set (Euc n)))
    (hvol : (volume : Measure (Euc n)).real (L : Set (Euc n)) ≤ V)
    {y : Euc n} (hy : y ∈ L) :
    ‖y‖ ≤ 2 * (Real.sqrt (n : ℝ) / r) ^ n * V := by
  have hV_nn : 0 ≤ V := measureReal_nonneg.trans hvol
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]; positivity
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let u : Sph n := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hny_pos.ne'])⟩
  let T : Euc n ≃ₗᵢ[ℝ] Euc n := sphereToNorthPoleD u
  -- Rotate L so that T y = ‖y‖ • e₀
  let s : ℝ := r / (2 * Real.sqrt (n : ℝ))
  have hs_pos : 0 < s := div_pos hr (by positivity)
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 0 else -s
  let b : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then ‖y‖ / 2 else s
  have hab : ∀ i, a i ≤ b i := fun i ↦ by dsimp only [a, b]; split_ifs <;> linarith
  have hbox_sub : coordBox a b ⊆ T '' (L : Set (Euc n)) := by
    intro z hz
    have hz0_lo : 0 ≤ z 0 := by simpa [a] using (hz 0).1
    have hz0_hi : z 0 ≤ ‖y‖ / 2 := by simpa [b] using (hz 0).2
    let e0 : Euc n := (northPoleD n).val
    let zp : Euc n := z - z 0 • e0
    have he0_apply (i : Fin (n + 1)) : e0 i = if i = 0 then 1 else 0 := by
      dsimp only [e0, northPoleD]
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
    have hzp_coord (i : Fin (n + 1)) : zp i = if i = 0 then 0 else z i := by
      simp only [zp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0_apply]
      split_ifs with hi
      · subst hi; ring
      · ring
    have hzp_norm_sq : ‖zp‖ ^ 2 ≤ (r / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin (n + 1), ‖zp i‖ ^ 2 ≤
          ∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else s ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hzp_coord i]
        split_ifs with hi
        · simp
        · rw [Real.norm_eq_abs, sq_abs]
          have hlo : -s ≤ z i := by simpa [a, hi] using (hz i).1
          have hhi : z i ≤ s := by simpa [b, hi] using (hz i).2
          nlinarith
      have hcard : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else s ^ 2) = (n : ℝ) * s ^ 2 := by
        rw [Fin.sum_univ_succ]; simp [Finset.sum_const, nsmul_eq_mul]
      have hns : (n : ℝ) * s ^ 2 = (r / 2) ^ 2 := by
        dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
      linarith
    have hzp_norm : ‖zp‖ ≤ r / 2 := by
      have h1 := Real.sqrt_le_sqrt hzp_norm_sq
      rwa [Real.sqrt_sq (norm_nonneg zp), Real.sqrt_sq (by linarith)] at h1
    -- Express z as a convex combination of T y = ‖y‖ • e0, 2 • zp ∈ B(0, r), and 0 ∈ B(0, r)
    have hTy : T y = ‖y‖ • e0 := by
      have hy_eq : y = ‖y‖ • u.val := by
        simp [u, smul_smul, mul_inv_cancel₀ hny_pos.ne']
      conv_lhs => rw [hy_eq]
      rw [map_smul]; exact congrArg (‖y‖ • ·) (sphereToNorthPoleD_apply u)
    have hmem_Ty : ‖y‖ • e0 ∈ T '' (L : Set (Euc n)) := ⟨y, hy, hTy⟩
    have hmem_2zp : (2 : ℝ) • zp ∈ T '' (L : Set (Euc n)) := by
      refine ⟨T.symm ((2 : ℝ) • zp), hball ?_, T.apply_symm_apply _⟩
      rw [mem_closedBall_zero_iff, T.symm.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hmem_0 : (0 : Euc n) ∈ T '' (L : Set (Euc n)) :=
      ⟨0, hball (mem_closedBall_self hr.le), map_zero T⟩
    have hconv : Convex ℝ (T '' (L : Set (Euc n))) := L.convex.linear_image T.toLinearMap
    let t : ℝ := z 0 / ‖y‖
    have ht0 : 0 ≤ t := div_nonneg hz0_lo hny_pos.le
    have ht_half : t ≤ 1 / 2 := by
      dsimp only [t]; rw [div_le_iff₀ hny_pos]; linarith
    have hcomb1 : (2 * t) • (‖y‖ • e0) + (1 - 2 * t) • (0 : Euc n) ∈ T '' (L : Set (Euc n)) :=
      hconv hmem_Ty hmem_0 (by linarith) (by linarith) (by ring)
    have hcomb2 : (1 / 2 : ℝ) • ((2 * t) • (‖y‖ • e0) + (1 - 2 * t) • (0 : Euc n)) +
        (1 / 2 : ℝ) • ((2 : ℝ) • zp) ∈ T '' (L : Set (Euc n)) :=
      hconv hcomb1 hmem_2zp (by norm_num) (by norm_num) (by norm_num)
    have hz_eq : (1 / 2 : ℝ) • ((2 * t) • (‖y‖ • e0) + (1 - 2 * t) • (0 : Euc n)) +
        (1 / 2 : ℝ) • ((2 : ℝ) • zp) = z := by
      rw [smul_zero, add_zero, smul_smul, smul_smul, smul_smul]
      have hc1 : (1 / 2 : ℝ) * (2 * t) * ‖y‖ = z 0 := by
        dsimp only [t]; field_simp [hny_pos.ne']
      rw [hc1, (by norm_num : (1 / 2 : ℝ) * 2 = 1), one_smul]
      simp [zp]
    rwa [hz_eq] at hcomb2
  have hvol_T : (volume : Measure (Euc n)) (T '' (L : Set (Euc n))) =
      (volume : Measure (Euc n)) (L : Set (Euc n)) := by
    have hpre : T '' (L : Set (Euc n)) = T.symm ⁻¹' (L : Set (Euc n)) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, T.symm_apply_apply]; exact hy,
        fun hx ↦ ⟨T.symm x, hx, T.apply_symm_apply x⟩⟩
    rw [hpre]
    exact T.symm.measurePreserving.measure_preimage L.isClosed.measurableSet.nullMeasurableSet
  have hvol_box_le : (volume : Measure (Euc n)).real (coordBox a b) ≤ V := by
    have hle1 : (volume : Measure (Euc n)).real (coordBox a b) ≤
        (volume : Measure (Euc n)).real (L : Set (Euc n)) := by
      rw [Measure.real, Measure.real, ← hvol_T]
      refine ENNReal.toReal_mono ?_ (measure_mono hbox_sub)
      rw [hvol_T]; exact L.isCompact.measure_lt_top.ne
    exact hle1.trans hvol
  have hbox_val : (volume : Measure (Euc n)).real (coordBox a b) =
      (‖y‖ / 2) * (r / Real.sqrt (n : ℝ)) ^ n := by
    rw [volume_real_coordBox hab, Fin.prod_univ_succ]
    simp only [a, b, ↓reduceIte, Fin.succ_ne_zero, sub_zero, sub_neg_eq_add, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    have h2s : s + s = r / Real.sqrt (n : ℝ) := by dsimp only [s]; ring
    rw [h2s]
  rw [hbox_val] at hvol_box_le
  have hmul := mul_le_mul_of_nonneg_left hvol_box_le
    (by positivity : 0 ≤ 2 * (Real.sqrt (n : ℝ) / r) ^ n)
  refine le_trans (le_of_eq ?_) hmul
  rw [div_pow, div_pow]
  have hr_ne : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  have hsn_ne : Real.sqrt (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hsn_pos.ne'
  field_simp [hr_ne, hsn_ne]

private lemma normalizedBody_diam_le {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    Metric.diam ((normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n))) ≤
      2 * (1 + (capConst n)⁻¹) := by
  have hc1_pos : 0 < capConst n := capConst_pos n
  have hKbar_le (x : Sph n) : (normalizedBody K).innerSupportFun x.val ≤ (capConst n)⁻¹ := by
    rw [innerSupportFun_normalizedBody hK h0 x.val]
    have h := shifted_innerSupportFun_le_div_capConst_meanWidthHalf hK h0 x
    have hμ_pos := meanWidthHalf_pos hK h0
    rw [div_le_iff₀ hμ_pos, inv_mul_eq_div]
    exact h
  have hKbar_sub_ball :
      (normalizedBody K : Set (Euc n)) ⊆ Metric.closedBall 0 (capConst n)⁻¹ := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    let u : Sph n := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne'])⟩
    have h1 := (normalizedBody K).inner_le_innerSupportFun u.val hy
    have hin : ⟪y, u.val⟫_ℝ = ‖y‖ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne', one_mul]
    rw [hin] at h1
    exact h1.trans (hKbar_le u)
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
  have hnorm_le (p : Euc n)
      (hp : p ∈ (normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n))) :
      ‖p‖ ≤ 1 + (capConst n)⁻¹ := by
    rcases hp with hp | hp
    · have := mem_closedBall_zero_iff.mp (hKbar_sub_ball hp); linarith
    · rw [coe_closedUnitBall, mem_closedBall_zero_iff] at hp; linarith [inv_pos.mpr hc1_pos]
  calc dist a b ≤ ‖a‖ + ‖b‖ := by rw [dist_eq_norm]; exact norm_sub_le a b
    _ ≤ (1 + (capConst n)⁻¹) + (1 + (capConst n)⁻¹) := add_le_add (hnorm_le a ha) (hnorm_le b hb)
    _ = 2 * (1 + (capConst n)⁻¹) := by ring

private lemma normalizedBody_pinch_of_density_pinch {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < min (1 / 2 : ℝ)
      ((4 * (((schneiderAlpha n)⁻¹ * (2 * (1 + (capConst n)⁻¹)) ^ n *
        (4 * stabilityConst n ^ 2)) ^ (1 / ((n + 2 : ℕ) : ℝ))))⁻¹ ^ (n + 2)))
    (hpinch : ∀ x : Sph n, 1 - ε ≤ coneVolumeDensity K x ∧ coneVolumeDensity K x ≤ 1 + ε)
    (x : Sph n) :
    3 / 4 ≤ (normalizedBody K).innerSupportFun x.val ∧
      (normalizedBody K).innerSupportFun x.val ≤ 5 / 4 := by
  have : Nonempty (Sph n) := ⟨northPoleD n⟩
  have hc1_pos : 0 < capConst n := capConst_pos n
  have hα_pos : 0 < schneiderAlpha n := schneiderAlpha_pos hn
  have hγ_pos : 0 < stabilityConst n := stabilityConst_pos n
  let D₀ : ℝ := 2 * (1 + (capConst n)⁻¹)
  have hD₀_pos : 0 < D₀ := by positivity
  let c₂ : ℝ :=
    ((schneiderAlpha n)⁻¹ * D₀ ^ n * (4 * stabilityConst n ^ 2)) ^ (1 / ((n + 2 : ℕ) : ℝ))
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) _
  let ε₀ : ℝ := min (1 / 2 : ℝ) ((4 * c₂)⁻¹ ^ (n + 2))
  have hε_half : ε < 1 / 2 := hε_lt.trans_le (min_le_left _ _)
  have hdiam_le : Metric.diam
      ((normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n))) ≤ D₀ :=
    normalizedBody_diam_le hK.isC2Plus h0
  have hspread_le : coneVolumeRatioSpread K ≤ 4 * ε₀ := by
    rw [coneVolumeRatioSpread_def]
    have hS_ne : (Set.range (coneVolumeDensity K)).Nonempty := Set.range_nonempty _
    have hsup : sSup (Set.range (coneVolumeDensity K)) ≤ 1 + ε :=
      csSup_le hS_ne (by rintro _ ⟨u, rfl⟩; exact (hpinch u).2)
    have hinf : 1 - ε ≤ sInf (Set.range (coneVolumeDensity K)) :=
      le_csInf hS_ne (by rintro _ ⟨u, rfl⟩; exact (hpinch u).1)
    have hinf_pos : 0 < sInf (Set.range (coneVolumeDensity K)) := by linarith
    have hdiv : sSup (Set.range (coneVolumeDensity K)) / sInf (Set.range (coneVolumeDensity K)) ≤
        (1 + ε) / (1 - ε) := by
      calc sSup (Set.range (coneVolumeDensity K)) / sInf (Set.range (coneVolumeDensity K))
          ≤ (1 + ε) / sInf (Set.range (coneVolumeDensity K)) :=
            div_le_div_of_nonneg_right hsup hinf_pos.le
        _ ≤ (1 + ε) / (1 - ε) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) hinf
    have h1 : (1 + ε) / (1 - ε) - 1 = 2 * ε / (1 - ε) := by
      have hne : 1 - ε ≠ 0 := by linarith
      field_simp [hne]; ring
    have h2 : 2 * ε / (1 - ε) ≤ 4 * ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]; nlinarith
    linarith
  have hl2_sq_le : l2Dist (normalizedBody K) (closedUnitBall (Euc n)) ^ 2 ≤
      4 * stabilityConst n ^ 2 * ε₀ := by
    have hthm := l2Dist_normalizedBody_unitBall_le hn hK h0
    have hl2_nn : 0 ≤ l2Dist (normalizedBody K) (closedUnitBall (Euc n)) := by
      rw [l2Dist_def]; exact Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hl2_nn hthm 2
    have hspread_nn : 0 ≤ coneVolumeRatioSpread K := by
      rw [coneVolumeRatioSpread_def]
      have hS_ne : (Set.range (coneVolumeDensity K)).Nonempty := Set.range_nonempty _
      have hS_comp : IsCompact (Set.range (coneVolumeDensity K)) :=
        isCompact_range (continuous_coneVolumeDensity hK.isC2Plus)
      obtain ⟨xm, hxm⟩ := hS_comp.sInf_mem hS_ne
      have hm_pos : 0 < sInf (Set.range (coneVolumeDensity K)) := by
        rw [← hxm]; exact coneVolumeDensity_pos hK.isC2Plus h0 xm
      have hle : sInf (Set.range (coneVolumeDensity K)) ≤
          sSup (Set.range (coneVolumeDensity K)) :=
        (csInf_le hS_comp.bddBelow ⟨northPoleD n, rfl⟩).trans
          (le_csSup hS_comp.bddAbove ⟨northPoleD n, rfl⟩)
      linarith [(one_le_div hm_pos).mpr hle]
    rw [mul_pow, Real.sq_sqrt hspread_nn] at hsq
    calc l2Dist (normalizedBody K) (closedUnitBall (Euc n)) ^ 2
        ≤ stabilityConst n ^ 2 * coneVolumeRatioSpread K := hsq
      _ ≤ stabilityConst n ^ 2 * (4 * ε₀) :=
          mul_le_mul_of_nonneg_left hspread_le (sq_nonneg _)
      _ = 4 * stabilityConst n ^ 2 * ε₀ := by ring
  have hf_cont : Continuous (fun u : Sph n ↦
      |(normalizedBody K).innerSupportFun u.val -
        (closedUnitBall (Euc n)).innerSupportFun u.val|) :=
    (((contMDiff_innerSupportFun_sphere (isC2Plus_shiftedBody hK.isC2Plus)).continuous.div_const
      (meanWidthHalf K)).congr
        (fun u ↦ (innerSupportFun_normalizedBody hK.isC2Plus h0 u.val).symm)
      |>.sub (continuous_const.congr fun u ↦ by
        rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u])).abs
  have hδH_le : hausdorffSupportDist (normalizedBody K) (closedUnitBall (Euc n)) ≤ 1 / 4 := by
    let δH : ℝ := hausdorffSupportDist (normalizedBody K) (closedUnitBall (Euc n))
    have hsch := schneider_l2Dist_sq_ge hn (normalizedBody K) (closedUnitBall (Euc n))
    have hdiam_pos : 0 < Metric.diam
        ((normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n))) := by
      have hmem1 : (northPoleD n).val ∈
          (normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n)) :=
        Or.inr (by rw [coe_closedUnitBall, mem_closedBall_zero_iff,
          norm_eq_of_mem_sphere (northPoleD n)])
      have hmem2 : (-(northPoleD n).val) ∈
          (normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n)) :=
        Or.inr (by rw [coe_closedUnitBall, mem_closedBall_zero_iff, norm_neg,
          norm_eq_of_mem_sphere (northPoleD n)])
      have hU_bdd : Bornology.IsBounded
          ((normalizedBody K : Set (Euc n)) ∪ (closedUnitBall (Euc n) : Set (Euc n))) :=
        (normalizedBody K).isCompact.isBounded.union (closedUnitBall (Euc n)).isCompact.isBounded
      have hd := Metric.dist_le_diam_of_mem hU_bdd hmem1 hmem2
      have hdist : dist (northPoleD n).val (-(northPoleD n).val) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
          Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere (northPoleD n), mul_one]
      linarith
    have hpow_le : δH ^ (n + 2) ≤ (1 / 4 : ℝ) ^ (n + 2) := by
      have h1 : δH ^ (n + 2) ≤
          (schneiderAlpha n)⁻¹ *
            Metric.diam ((normalizedBody K : Set (Euc n)) ∪
              (closedUnitBall (Euc n) : Set (Euc n))) ^ n *
            l2Dist (normalizedBody K) (closedUnitBall (Euc n)) ^ 2 := by
        have hfac_pos : 0 < schneiderAlpha n *
            (Metric.diam ((normalizedBody K : Set (Euc n)) ∪
              (closedUnitBall (Euc n) : Set (Euc n))) ^ n)⁻¹ :=
          mul_pos hα_pos (inv_pos.mpr (pow_pos hdiam_pos n))
        have hmul := mul_le_mul_of_nonneg_left hsch (inv_nonneg.mpr hfac_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hmul
        refine hmul.trans_eq ?_
        have hd_ne : Metric.diam ((normalizedBody K : Set (Euc n)) ∪
            (closedUnitBall (Euc n) : Set (Euc n))) ^ n ≠ 0 := pow_ne_zero n hdiam_pos.ne'
        field_simp [hα_pos.ne', hd_ne]
      have h2 : (schneiderAlpha n)⁻¹ *
            Metric.diam ((normalizedBody K : Set (Euc n)) ∪
              (closedUnitBall (Euc n) : Set (Euc n))) ^ n *
            l2Dist (normalizedBody K) (closedUnitBall (Euc n)) ^ 2 ≤
          (schneiderAlpha n)⁻¹ * D₀ ^ n * (4 * stabilityConst n ^ 2 * ε₀) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiam_pos.le hdiam_le n)
            (inv_nonneg.mpr hα_pos.le))
          hl2_sq_le (sq_nonneg _) (by positivity)
      have h3 : (schneiderAlpha n)⁻¹ * D₀ ^ n * (4 * stabilityConst n ^ 2 * ε₀) =
          c₂ ^ (n + 2) * ε₀ := by
        dsimp only [c₂]
        rw [← Real.rpow_natCast _ (n + 2), ← Real.rpow_mul (by positivity),
          one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
        ring
      have h4 : c₂ ^ (n + 2) * ε₀ ≤ (1 / 4 : ℝ) ^ (n + 2) := by
        calc c₂ ^ (n + 2) * ε₀
            ≤ c₂ ^ (n + 2) * ((4 * c₂)⁻¹ ^ (n + 2)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hc₂_pos.le _)
          _ = (c₂ * (4 * c₂)⁻¹) ^ (n + 2) := (mul_pow _ _ _).symm
          _ = (1 / 4 : ℝ) ^ (n + 2) := by congr 1; field_simp [hc₂_pos.ne']
      exact (h1.trans h2).trans (by rw [h3]; exact h4)
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 1 / 4) (by omega : n + 2 ≠ 0)
    linarith
  have hle : |(normalizedBody K).innerSupportFun x.val - 1| ≤ 1 / 4 := by
    have h1 : |(normalizedBody K).innerSupportFun x.val -
          (closedUnitBall (Euc n)).innerSupportFun x.val| ≤
        hausdorffSupportDist (normalizedBody K) (closedUnitBall (Euc n)) := by
      rw [hausdorffSupportDist_def]
      exact le_csSup (isCompact_range hf_cont).bddAbove ⟨x, rfl⟩
    rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere x] at h1
    exact h1.trans hδH_le
  rw [abs_le] at hle
  exact ⟨by linarith, by linarith⟩

private lemma volume_and_inball_of_pinch {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {ε : ℝ} (hε_half : ε < 1 / 2)
    (hpinch : ∀ x : Sph n, 1 - ε ≤ coneVolumeDensity K x ∧ coneVolumeDensity K x ≤ 1 + ε)
    (hKbar_pinch : ∀ x : Sph n,
      3 / 4 ≤ (normalizedBody K).innerSupportFun x.val ∧
        (normalizedBody K).innerSupportFun x.val ≤ 5 / 4) :
    (volume : Measure (Euc n)).real (shiftedBody K : Set (Euc n)) ≤
        2 * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) ∧
      Metric.closedBall (0 : Euc n) (((1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) / 3) ⊆
        (shiftedBody K : Set (Euc n)) := by
  have : Nonempty (Sph n) := ⟨northPoleD n⟩
  have hB_pos : 0 < (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) :=
    volume_real_closedBall_one_pos n
  let c₃ : ℝ := (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  have hc₃_pos : 0 < c₃ := Real.rpow_pos_of_pos (by norm_num) _
  have hV_ball : (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) =
      (∫ _x : Sph n, (1 : ℝ) ∂(volume : Measure (Euc n)).toSphere) / ((n + 1 : ℕ) : ℝ) := by
    have h0B : (0 : Euc n) ∈ interior ((closedUnitBall (Euc n)) : Set (Euc n)) := by
      rw [coe_closedUnitBall, interior_closedBall 0 one_ne_zero]
      exact mem_ball_self zero_lt_one
    have hvb := volume_real_eq_div_coneVolumeTotal (isC2Plus_closedUnitBall (n + 1)) h0B
    rw [coe_closedUnitBall] at hvb
    rw [hvb, coneVolumeTotal_def]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hB_eq : closedUnitBall (Euc n) = ConvexBody.closedBall (0 : Euc n) 1 zero_le_one :=
      SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm)
    rw [coneVolumeDensity_def, innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere x,
      hB_eq, ConvexBody.gaussCurvature_closedBall_one, div_one]
  have hV_K_ge : (1 - ε) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) ≤
      (volume : Measure (Euc n)).real (K : Set (Euc n)) := by
    rw [volume_real_eq_div_coneVolumeTotal hK h0, hV_ball, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [coneVolumeTotal_def, ← integral_const_mul]
    refine integral_mono (integrable_const _)
      (integrable_of_continuous_toSphere (continuous_coneVolumeDensity hK)) fun x ↦ ?_
    simpa only [mul_one] using (hpinch x).1
  have hV_K_le : (volume : Measure (Euc n)).real (K : Set (Euc n)) ≤
      (1 + ε) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) := by
    rw [volume_real_eq_div_coneVolumeTotal hK h0, hV_ball, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [coneVolumeTotal_def, ← integral_const_mul]
    refine integral_mono
      (integrable_of_continuous_toSphere (continuous_coneVolumeDensity hK))
      (integrable_const _) fun x ↦ ?_
    simpa only [mul_one] using (hpinch x).2
  have hKtilde_vol : (volume : Measure (Euc n)).real (shiftedBody K : Set (Euc n)) =
      (volume : Measure (Euc n)).real (K : Set (Euc n)) := by
    rw [shiftedBody_def, coe_vadd, Measure.real, Measure.real, measure_vadd]
  refine ⟨by rw [hKtilde_vol]; exact hV_K_le.trans (mul_le_mul_of_nonneg_right (by linarith)
    hB_pos.le), ?_⟩
  have hS_tilde_ne : (Set.range fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val).Nonempty :=
    Set.range_nonempty _
  have hS_tilde_comp : IsCompact
      (Set.range fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val) :=
    isCompact_range (contMDiff_innerSupportFun_sphere (isC2Plus_shiftedBody hK)).continuous
  let Mtilde : ℝ := sSup (Set.range fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val)
  have hMtilde_ge (x : Sph n) : (shiftedBody K).innerSupportFun x.val ≤ Mtilde :=
    le_csSup hS_tilde_comp.bddAbove ⟨x, rfl⟩
  have hMtilde_pos : 0 < Mtilde := by
    have h := hKbar_pinch (northPoleD n)
    rw [innerSupportFun_normalizedBody hK h0] at h
    have h1 : (3 / 4 : ℝ) * meanWidthHalf K ≤
        (shiftedBody K).innerSupportFun (northPoleD n).val :=
      (le_div_iff₀ (meanWidthHalf_pos hK h0)).mp h.1
    have hμ_pos := meanWidthHalf_pos hK h0
    exact (by linarith : 0 < (shiftedBody K).innerSupportFun (northPoleD n).val).trans_le
      (hMtilde_ge (northPoleD n))
  have hKtilde_sub : (shiftedBody K : Set (Euc n)) ⊆ Metric.closedBall 0 Mtilde := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; exact hMtilde_pos.le
    let u : Sph n := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne'])⟩
    have h1 := (shiftedBody K).inner_le_innerSupportFun u.val hy
    have hin : ⟪y, u.val⟫_ℝ = ‖y‖ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne', one_mul]
    rw [hin] at h1
    exact h1.trans (hMtilde_ge u)
  have hvol_Mtilde : (volume : Measure (Euc n)).real (shiftedBody K : Set (Euc n)) ≤
      Mtilde ^ (n + 1) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) := by
    have hball_eq : Metric.closedBall (0 : Euc n) Mtilde =
        Mtilde • Metric.closedBall (0 : Euc n) 1 := by
      ext z; simp only [mem_smul_set, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hz
        refine ⟨Mtilde⁻¹ • z, ?_, by rw [smul_smul, mul_inv_cancel₀ hMtilde_pos.ne', one_smul]⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMtilde_pos.le),
          inv_mul_le_iff₀ hMtilde_pos, mul_one]; exact hz
      · rintro ⟨w, hw, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hMtilde_pos.le]
        exact mul_le_of_le_one_right hMtilde_pos.le hw
    have hvol_smul : (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) Mtilde) =
        Mtilde ^ (n + 1) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) := by
      rw [hball_eq, Measure.real, Measure.real, Measure.addHaar_smul, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (pow_pos hMtilde_pos _)]
    rw [← hvol_smul]
    exact measureReal_mono hKtilde_sub (isCompact_closedBall 0 Mtilde).measure_lt_top.ne
  have hMtilde_ge_c3 : c₃ ≤ Mtilde := by
    have hpow : (1 / 2 : ℝ) ≤ Mtilde ^ (n + 1) := by
      have h1 : (1 / 2 : ℝ) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) ≤
          Mtilde ^ (n + 1) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) :=
        calc (1 / 2 : ℝ) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1)
            ≤ (1 - ε) * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) :=
              mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
          _ ≤ (volume : Measure (Euc n)).real (K : Set (Euc n)) := hV_K_ge
          _ = (volume : Measure (Euc n)).real (shiftedBody K : Set (Euc n)) := hKtilde_vol.symm
          _ ≤ Mtilde ^ (n + 1) *
              (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) := hvol_Mtilde
      exact le_of_mul_le_mul_right h1 hB_pos
    have hrp := Real.rpow_le_rpow (by norm_num) hpow
      (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
    rw [← Real.rpow_natCast Mtilde (n + 1), ← Real.rpow_mul hMtilde_pos.le,
      mul_one_div_cancel (by positivity), Real.rpow_one] at hrp
    exact hrp
  have hmin_ge (x : Sph n) : c₃ / 3 ≤ (shiftedBody K).innerSupportFun x.val := by
    have hμ_pos := meanWidthHalf_pos hK h0
    have h1 : (3 / 4 : ℝ) * meanWidthHalf K ≤ (shiftedBody K).innerSupportFun x.val := by
      have hx := (hKbar_pinch x).1
      rw [innerSupportFun_normalizedBody hK h0] at hx
      exact (le_div_iff₀ hμ_pos).mp hx
    have hM_le : Mtilde ≤ (5 / 4 : ℝ) * meanWidthHalf K := by
      refine csSup_le hS_tilde_ne ?_
      rintro _ ⟨u, rfl⟩
      have hu := (hKbar_pinch u).2
      rw [innerSupportFun_normalizedBody hK h0] at hu
      exact (div_le_iff₀ hμ_pos).mp hu
    linarith
  have hsub_le : ConvexBody.closedBall (0 : Euc n) (c₃ / 3) (by positivity) ≤ shiftedBody K := by
    rw [ConvexBody.le_iff_forall_supportFun_le]
    intro f
    let z : Euc n := (InnerProductSpace.toDual ℝ (Euc n)).symm f
    have hf_eq : f = InnerProductSpace.toDual ℝ (Euc n) z :=
      (LinearIsometryEquiv.apply_symm_apply _ _).symm
    rw [hf_eq, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
    by_cases hz : z = 0
    · simp [hz, ConvexBody.innerSupportFun_zero]
    have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : Sph n := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnz_pos.ne'])⟩
    have hz_eq : z = ‖z‖ • u.val := by simp [u, smul_smul, mul_inv_cancel₀ hnz_pos.ne']
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hz_eq]
    rw [(ConvexBody.closedBall (0 : Euc n) (c₃ / 3)
          (by positivity)).innerSupportFun_smul_of_nonneg _ hnz_pos.le,
      (shiftedBody K).innerSupportFun_smul_of_nonneg _ hnz_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hnz_pos.le
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall]
    simp only [map_zero, zero_add, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u, mul_one]
    exact hmin_ge u
  calc Metric.closedBall (0 : Euc n) (c₃ / 3)
      = (ConvexBody.closedBall (0 : Euc n) (c₃ / 3) (by positivity) : Set (Euc n)) :=
        (coe_closedBall (0 : Euc n) (c₃ / 3) (by positivity)).symm
    _ ⊆ (shiftedBody K : Set (Euc n)) := SetLike.coe_subset_coe.mpr hsub_le

/-- **Proposition 3.5** (`\label{s1:thm-upper-bound-support}`, lines `431`--`477`):
for `1 ≤ n`, there exist $\varepsilon_0 > 0$ and $C > 0$ depending only on $n$ such that if
$K \subset \mathbb{R}^{n+1}$ is a smooth, strictly convex body with $0 \in \mathrm{int}(K)$ and
$$1 - \varepsilon \le \frac{h_K}{\mathcal{K}_K} \le 1 + \varepsilon$$
for some $\varepsilon \in (0, \varepsilon_0)$, then $h_K(x) \le C$ for every
$x \in \mathbb{S}^n$. -/
theorem exists_eps_upper_bound_innerSupportFun (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))),
        K.IsSmoothStrictlyConvex →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          1 - ε ≤ coneVolumeDensity K x ∧ coneVolumeDensity K x ≤ 1 + ε) →
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.val ≤ C := by
  have hc1_pos : 0 < capConst n := capConst_pos n
  have hα_pos : 0 < schneiderAlpha n := schneiderAlpha_pos hn
  have hγ_pos : 0 < stabilityConst n := stabilityConst_pos n
  have hB_pos : 0 < (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1) :=
    volume_real_closedBall_one_pos n
  let D₀ : ℝ := 2 * (1 + (capConst n)⁻¹)
  have hD₀_pos : 0 < D₀ := by positivity
  let c₂ : ℝ :=
    ((schneiderAlpha n)⁻¹ * D₀ ^ n * (4 * stabilityConst n ^ 2)) ^ (1 / ((n + 2 : ℕ) : ℝ))
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) _
  let ε₀ : ℝ := min (1 / 2 : ℝ) ((4 * c₂)⁻¹ ^ (n + 2))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (pow_pos (inv_pos.mpr (by positivity)) _)
  let c₃ : ℝ := (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  have hc₃_pos : 0 < c₃ := Real.rpow_pos_of_pos (by norm_num) _
  let R₀ : ℝ := 2 * (Real.sqrt (n : ℝ) / (c₃ / 3)) ^ n *
    (2 * (volume : Measure (Euc n)).real (Metric.closedBall (0 : Euc n) 1))
  have hR₀_pos : 0 < R₀ := by
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  refine ⟨ε₀, hε₀_pos, 2 * R₀, by linarith, fun K hK h0 ε hε_pos hε_lt hpinch ↦ ?_⟩
  have hKbar_pinch : ∀ x : Sph n,
      3 / 4 ≤ (normalizedBody K).innerSupportFun x.val ∧
        (normalizedBody K).innerSupportFun x.val ≤ 5 / 4 :=
    fun x ↦ normalizedBody_pinch_of_density_pinch hn hK h0 hε_pos hε_lt hpinch x
  obtain ⟨hvol_2B, hball_in_Ktilde⟩ :=
    volume_and_inball_of_pinch hK.isC2Plus h0 (hε_lt.trans_le (min_le_left _ _)) hpinch hKbar_pinch
  have hKtilde_norm (y : Euc n) (hy : y ∈ shiftedBody K) : ‖y‖ ≤ R₀ :=
    norm_le_of_ball_subset_and_volume_le hn (by positivity) hball_in_Ktilde hvol_2B hy
  have h0_mem_K : (0 : Euc n) ∈ (K : Set (Euc n)) := interior_subset h0
  have hc_norm : ‖coneVolumeCentroid K‖ ≤ R₀ := by
    have hmem : -coneVolumeCentroid K ∈ shiftedBody K := by
      rw [shiftedBody_def, ← SetLike.mem_coe, coe_vadd]
      exact ⟨0, h0_mem_K, by simp⟩
    simpa only [norm_neg] using hKtilde_norm (-coneVolumeCentroid K) hmem
  intro x
  rw [ConvexBody.innerSupportFun_le_iff]
  intro z hz
  have hz_tilde : z - coneVolumeCentroid K ∈ shiftedBody K := by
    rw [shiftedBody_def, ← SetLike.mem_coe, coe_vadd]
    exact ⟨z, hz, by simp [sub_eq_neg_add]⟩
  have hz_norm : ‖z‖ ≤ 2 * R₀ := by
    have h1 := hKtilde_norm (z - coneVolumeCentroid K) hz_tilde
    calc ‖z‖ = ‖(z - coneVolumeCentroid K) + coneVolumeCentroid K‖ := by abel_nf
      _ ≤ ‖z - coneVolumeCentroid K‖ + ‖coneVolumeCentroid K‖ := norm_add_le _ _
      _ ≤ R₀ + R₀ := add_le_add h1 hc_norm
      _ = 2 * R₀ := by ring
  calc ⟪z, x.val⟫_ℝ ≤ ‖z‖ * ‖x.val‖ := real_inner_le_norm z x.val
    _ = ‖z‖ := by rw [norm_eq_of_mem_sphere x, mul_one]
    _ ≤ 2 * R₀ := hz_norm

/-- Abstract interface capturing the cited `[CFL22]` Monge--Ampère continuity/Schauder uniqueness
step (`Corollary 1.2`, lines `282`--`283` and `479`--`481`): given a uniform $C^0$ upper bound
$h_K \le C$ for all smooth, strictly convex bodies with $0 \in \mathrm{int}(K)$ solving
$h_K / \mathcal{K}_K = f$ when $\sup_{\mathbb{S}^n} |f - 1| < \varepsilon_1$, there exists a
threshold $\varepsilon_0 \in (0, \varepsilon_1]$ (depending on $n, \alpha, \varepsilon_1, C$) such
that $\|f - 1\|_{C^\alpha} \le \varepsilon < \varepsilon_0$ implies uniqueness of positive smooth,
strictly convex solutions to $h_K / \mathcal{K}_K = f$. -/
def CFL22UniquenessFromC0Bound (n : ℕ) (α : ℝ)
    (holderNorm : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) → ℝ) : Prop :=
  0 < α → α < 1 →
  ∀ (ε₁ C : ℝ), 0 < ε₁ → 0 < C →
    (∀ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))),
      K.IsSmoothStrictlyConvex →
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        1 - ε ≤ coneVolumeDensity K x ∧ coneVolumeDensity K x ≤ 1 + ε) →
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.innerSupportFun x.val ≤ C) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        holderNorm (fun x ↦ f x - 1) ≤ ε →
        ∀ (K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))),
          K₁.IsSmoothStrictlyConvex →
          (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            interior (K₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
          (∀ x, coneVolumeDensity K₁ x = f x) →
          K₂.IsSmoothStrictlyConvex →
          (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            interior (K₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
          (∀ x, coneVolumeDensity K₂ x = f x) →
          K₁ = K₂

/-- **Corollary 1.2** (`\label{main cor}`, citing `[CFL22, BS23]`, lines `282`--`283` and
`479`--`481`): for `2 ≤ n` and $\alpha \in (0, 1)$, combining Proposition 3.5
(`exists_eps_upper_bound_innerSupportFun`) with the cited `[CFL22]` Schauder/uniqueness bridge
yields $\varepsilon_0 > 0$ such that any $f$ with $\|f - 1\|_{C^\alpha} \le \varepsilon <
\varepsilon_0$ admits at most one positive smooth, strictly convex solution to
$h / \mathcal{K} = f$. -/
theorem corollary_1_2_log_minkowski_uniqueness (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (holderNorm : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) → ℝ)
    (hCFL : CFL22UniquenessFromC0Bound n α holderNorm) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        holderNorm (fun x ↦ f x - 1) ≤ ε →
        ∀ (K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))),
          K₁.IsSmoothStrictlyConvex →
          (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            interior (K₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
          (∀ x, coneVolumeDensity K₁ x = f x) →
          K₂.IsSmoothStrictlyConvex →
          (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            interior (K₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
          (∀ x, coneVolumeDensity K₂ x = f x) →
          K₁ = K₂ := by
  obtain ⟨ε₁, hε₁, C, hC, hbound⟩ := exists_eps_upper_bound_innerSupportFun (by omega : 1 ≤ n)
  exact hCFL hα0 hα1 ε₁ C hε₁ hC hbound

end Proposition35

end Papers.arxiv_2408_06172
