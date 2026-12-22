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

public import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import PaperLib.Geometry.Convex.MixedVolume.NewtonTensor
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Geometry.Convex.MixedVolume.SmoothBilinear
import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import PaperLib.Geometry.Riemannian.SphereMoments
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# Background Geometry, Cone-Volume Definitions, and Lemma 3.1

Formalizes Section 2 (`Background`, lines `287`--`318`), the core body/metric definitions from
Section 1 (`\eqref{s1:translated-rescaled-body}`, lines `266`--`269`), and Lemma 3.1
(`\eqref{s1:key-ineq}`, lines `320`--`326`, citing `[IM23a, Lem. 3.2]`) of
Y. Hu and M. N. Ivaki, *Stability of the cone-volume measure with near constant density*
(`arXiv:2408.06172v2`, *Int. Math. Res. Not. IMRN* **2025**, rnaf062).

## Main declarations

- **Paper definitions**: `Papers.arxiv_2408_06172.coneVolumeDensity`,
  `Papers.arxiv_2408_06172.coneVolumeTotal`, `Papers.arxiv_2408_06172.coneVolumeCentroid`,
  `Papers.arxiv_2408_06172.shiftedBody`, `Papers.arxiv_2408_06172.sphereAvg`,
  `Papers.arxiv_2408_06172.meanWidthHalf`, `Papers.arxiv_2408_06172.normalizedBody`,
  `Papers.arxiv_2408_06172.l2Dist`, `Papers.arxiv_2408_06172.hausdorffSupportDist`.
- **Spherical calculus & `.toSphere` integration by parts**:
  `Papers.arxiv_2408_06172.gradient_innerSupportFun_eq_add_mgradient`,
  `Papers.arxiv_2408_06172.norm_gradient_innerSupportFun_sq_eq`,
  `Papers.arxiv_2408_06172.principalRadiiSymm_one_eq_laplaceBeltrami_add`,
  `Papers.arxiv_2408_06172.integral_mul_laplaceBeltrami_toSphere`,
  `Papers.arxiv_2408_06172.integral_mul_laplaceBeltrami_toSphere_symm`,
  `Papers.arxiv_2408_06172.volume_real_eq_div_coneVolumeTotal`.
- **Shifted & normalized body properties**:
  `Papers.arxiv_2408_06172.innerSupportFun_shiftedBody`,
  `Papers.arxiv_2408_06172.gradient_innerSupportFun_shiftedBody`,
  `Papers.arxiv_2408_06172.laplaceBeltrami_add_shiftedBody_eq`,
  `Papers.arxiv_2408_06172.inner_coneVolumeCentroid_le_innerSupportFun`,
  `Papers.arxiv_2408_06172.innerSupportFun_shiftedBody_nonneg`,
  `Papers.arxiv_2408_06172.meanWidthHalf_shiftedBody_eq`,
  `Papers.arxiv_2408_06172.innerSupportFun_normalizedBody`.
- **Lemma 3.1 (`\eqref{s1:key-ineq}`)**:
  `Papers.arxiv_2408_06172.mul_integral_norm_sq_gradient_coneVolume_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06172

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private ambient and spherical helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private def northPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

private lemma finrank_orth_sphere_succ (n : ℕ) (x : Sph n) :
    Module.finrank ℝ (ℝ ∙ (x : Euc n))ᗮ = n :=
  finrank_orth_span_sphere (Nat.le_add_left 1 n) x

private lemma contMDiff_comp_coe_sphere_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {f : Euc n → F}
    (hf : ContDiffOn ℝ m f ({0}ᶜ : Set (Euc n))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) m (fun x : Sph n ↦ f x.val) := fun x ↦
  (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (sphere_val_ne_zero x))).contMDiffAt.comp x (contMDiff_coe_sphere x)

private lemma contDiffOn_gradient_of_contDiffOn {n : ℕ} {m : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) h ({0}ᶜ : Set (Euc n))) :
    ContDiffOn ℝ m (gradient h) ({0}ᶜ : Set (Euc n)) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hz ↦ ((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      (m := m) le_rfl).contDiffWithinAt)

private lemma differentiableAt_gradient_of_contDiffOn {n : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n))) {z : Euc n} (hz : z ≠ 0) :
    DifferentiableAt ℝ (gradient h) z :=
  ((contDiffOn_gradient_of_contDiffOn (m := 1) hh).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt one_ne_zero

private lemma continuousOn_fderiv_gradient {n : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n))) :
    ContinuousOn (fun z : Euc n ↦ fderiv ℝ (gradient h) z) ({0}ᶜ : Set (Euc n)) :=
  (contDiffOn_gradient_of_contDiffOn (m := 1) hh).continuousOn_fderiv_of_isOpen
    isClosed_singleton.isOpen_compl le_rfl

private lemma starProjection_orth_span_sphere {n : ℕ} (x : Sph n) (v : Euc n) :
    (ℝ ∙ x.val)ᗮ.starProjection v = v - ⟪x.val, v⟫_ℝ • x.val := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
      mul_one, sub_self]
  · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.val)

private lemma contDiff_elemSymm_clm (n k : ℕ) :
    ContDiff ℝ ∞ (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) := by
  have hdet : ContDiff ℝ ∞ (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.det M.toLinearMap) := by
    let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    rw [show (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.det M.toLinearMap) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign σ • ∏ i : Fin (n + 1),
          (innerSL ℝ (EuclideanSpace.single (σ i) (1 : ℝ)))
            (M (EuclideanSpace.single i (1 : ℝ))) from funext fun M ↦ by
          rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
          simp [LinearMap.toMatrix_apply, b, EuclideanSpace.inner_single_left]]
    refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ ?_
    have hfin : ∀ s : Finset (Fin (n + 1)), ContDiff ℝ ∞ (fun M : Euc n →L[ℝ] Euc n ↦
        ∏ i ∈ s, (innerSL ℝ (EuclideanSpace.single (σ i) (1 : ℝ)))
          (M (EuclideanSpace.single i (1 : ℝ)))) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Euc n →L[ℝ] Euc n ↦ (1 : ℝ))
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((innerSL ℝ _).contDiff.comp
          (ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.single a (1 : ℝ))).contDiff).mul ih
    exact hfin Finset.univ
  by_cases hk : k ≤ Module.finrank ℝ (Euc n)
  · have hrew : (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) =
        fun M ↦ (((Module.finrank ℝ (Euc n)).choose k : ℝ) *
          (1 / ((Module.finrank ℝ (Euc n)).factorial : ℝ))) *
          ∑ I : Finset (Fin (Module.finrank ℝ (Euc n))),
            (-1 : ℝ) ^ (Module.finrank ℝ (Euc n) - I.card) *
              LinearMap.det ((∑ i ∈ I, if i.val < k then M
                else ContinuousLinearMap.id ℝ (Euc n)).toLinearMap) := by
      funext M
      rw [LinearMap.elemSymm_of_le hk, LinearMap.mixedDiscriminant_def, mul_assoc]; congr 2
      refine Finset.sum_congr rfl fun I _ ↦ congrArg (_ * LinearMap.det ·) ?_
      rw [ContinuousLinearMap.toLinearMap_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hrew]
    refine contDiff_const.mul (ContDiff.sum fun I _ ↦ contDiff_const.mul (hdet.comp ?_))
    exact ContDiff.sum fun i _ ↦ by split_ifs; exacts [contDiff_id, contDiff_const]
  · rw [show (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) = fun _ ↦ 0 from
      funext fun M ↦ LinearMap.elemSymm_of_gt (Nat.lt_of_not_ge hk) M.toLinearMap]
    exact contDiff_const

private lemma elemSymm_eq_elemSymm_orth_of_map_self_eq_zero {n : ℕ} (x : Sph n)
    {L : Euc n →L[ℝ] Euc n} (hL_sym : ∀ u v, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ) (hLx : L x.val = 0)
    (k : ℕ) : LinearMap.elemSymm k
        ((((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto.comp L).comp (ℝ ∙ x.val)ᗮ.subtypeL).toLinearMap) =
      LinearMap.elemSymm k L.toLinearMap := by
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.val)ᗮ
  let T : W →ₗ[ℝ] W := ((W.orthogonalProjectionOnto.comp L).comp W.subtypeL).toLinearMap
  have hLW (w : W) : L w.val ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hL_sym, hLx, inner_zero_left]
  have hT_coe (w : W) : (T w : Euc n) = L w.val := W.starProjection_eq_self_iff.mpr (hLW w)
  have hT_sym : T.IsSymmetric := fun v w ↦ by
    change ⟪(T v : Euc n), (w : Euc n)⟫_ℝ = ⟪(v : Euc n), (T w : Euc n)⟫_ℝ
    rw [hT_coe, hT_coe, hL_sym]
  have hdimW : Module.finrank ℝ W = n := finrank_orth_sphere_succ n x
  let b : OrthonormalBasis (Fin n) ℝ W := hT_sym.eigenvectorBasis hdimW
  let lam : Fin n → ℝ := hT_sym.eigenvalues hdimW
  let vec : Fin (n + 1) → Euc n := Fin.cons x.val (fun i ↦ (b i : Euc n))
  have hon : Orthonormal ℝ vec := by
    refine ⟨fun j ↦ Fin.cases (norm_eq_of_mem_sphere x)
      (fun i ↦ by simpa only [vec, Fin.cons_succ, Submodule.norm_coe] using b.orthonormal.1 i) j,
      fun i j hij ↦ ?_⟩
    refine Fin.cases (Fin.cases (fun h : (0 : Fin (n + 1)) ≠ 0 ↦ (h rfl).elim)
        (fun r _ ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b r).property) j)
      (fun r ↦ Fin.cases (fun _ ↦ by
          dsimp only [vec, Fin.cons_zero, Fin.cons_succ]; rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b r).property)
        (fun s hrs ↦ b.orthonormal.2 fun h ↦ hrs (congrArg Fin.succ h)) j) i hij
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (Euc n) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : OrthonormalBasis (Fin (n + 1)) ℝ (Euc n) :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hB_coe (j : Fin (n + 1)) : B j = vec j := by
    simp [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  let μ : Fin (n + 1) → ℝ := Fin.cons 0 lam
  have hLB (j : Fin (n + 1)) : L.toLinearMap (B j) = μ j • B j := by
    rw [hB_coe]; refine Fin.cases (by simp [vec, μ, hLx]) (fun i ↦ ?_) j
    dsimp only [vec, μ, Fin.cons_succ]; change L (b i : Euc n) = lam i • (b i : Euc n)
    rw [← hT_coe]
    simpa only [b, lam, Submodule.coe_smul, RCLike.ofReal_real_eq_id, id_eq] using
      congrArg Subtype.val (hT_sym.apply_eigenvectorBasis hdimW i)
  rw [LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis b
      (fun i ↦ hT_sym.apply_eigenvectorBasis hdimW i) k,
    LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis B hLB k]
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map emb) := by
    ext j; exact Fin.cases (by simp) (fun i ↦ by simp [emb]) j
  have hnotmem : (0 : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin n)).map emb := by simp [emb]
  cases k with
  | zero => simp
  | succ k' =>
    rw [huniv, Finset.powersetCard_succ_insert hnotmem, Finset.sum_union]
    · have hzero :
          ∑ J ∈ ((Finset.univ.map emb).powersetCard k').image (insert 0), ∏ j ∈ J, μ j = 0 := by
        refine Finset.sum_eq_zero fun J hJ ↦ ?_
        rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
        rw [Finset.prod_insert (fun h ↦ hnotmem ((Finset.mem_powersetCard.mp hI).1 h))]; simp [μ]
      rw [hzero, add_zero, Finset.powersetCard_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      change (∏ i ∈ I, lam i) = ∏ j ∈ I.map emb, μ j; rw [Finset.prod_map]; rfl
    · rw [Finset.disjoint_left]; rintro J hJ₁ hJ₂
      rcases Finset.mem_image.mp hJ₂ with ⟨I, _, rfl⟩
      exact hnotmem ((Finset.mem_powersetCard.mp hJ₁).1 (Finset.mem_insert_self 0 I))

private lemma elemSymm_tangentialHessian_eq_fderiv_gradient {n : ℕ} {K : ConvexBody (Euc n)}
    (hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n))) (k : ℕ) (x : Sph n) :
    LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.val) =
      LinearMap.elemSymm k (fderiv ℝ (gradient K.innerSupportFun) x.val).toLinearMap := by
  rw [tangentialHessian_def]
  exact elemSymm_eq_elemSymm_orth_of_map_self_eq_zero x
    (inner_fderiv_gradient_symm hK2 (sphere_val_ne_zero x))
    (fderiv_gradient_self hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
      (sphere_val_ne_zero x)) k

private lemma sum_inner_basisFun_sq {n : ℕ} (u : Euc n) :
    ∑ ℓ : Fin (n + 1), ⟪u, EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  calc ∑ ℓ : Fin (n + 1), ⟪u, e ℓ⟫_ℝ ^ 2
      = ∑ ℓ : Fin (n + 1), ⟪e ℓ, u⟫_ℝ * ⟪e ℓ, u⟫_ℝ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm, sq]
    _ = ⟪∑ ℓ : Fin (n + 1), ⟪e ℓ, u⟫_ℝ • e ℓ, u⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    _ = ‖u‖ ^ 2 := by rw [e.sum_repr' u, real_inner_self_eq_norm_sq]

private lemma sum_orthogonalProjection_trace_of_isSymmetric {n : ℕ} (x : Sph n)
    {M : (ℝ ∙ x.val)ᗮ →ₗ[ℝ] (ℝ ∙ x.val)ᗮ} (hM : M.IsSymmetric) :
    ∑ ℓ : Fin (n + 1),
        ⟪M ((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ)),
          (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ)⟫_ℝ =
      LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ M := by
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.val)ᗮ
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let b := hM.eigenvectorBasis (rfl : finrank ℝ W = finrank ℝ W)
  let μ := hM.eigenvalues (rfl : finrank ℝ W = finrank ℝ W)
  have hproj_inner (w : W) (z : Euc n) : ⟪w, W.orthogonalProjectionOnto z⟫_ℝ = ⟪w.val, z⟫_ℝ := by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_orth_span_sphere, inner_sub_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property, mul_zero, sub_zero]
  have hquad (p : W) : ⟪M p, p⟫_ℝ = ∑ i, μ i * ⟪b i, p⟫_ℝ ^ 2 := by
    have hMp : M p = ∑ i, ⟪b i, p⟫_ℝ • M (b i) := by
      conv_lhs => rw [← b.sum_repr' p, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul M _ _
    rw [hMp, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_smul_left]
    dsimp only [RCLike.ofReal_real_eq_id, id_eq, μ]; ring
  change ∑ ℓ : Fin (n + 1),
      ⟪M (W.orthogonalProjectionOnto (e ℓ)), W.orthogonalProjectionOnto (e ℓ)⟫_ℝ =
    LinearMap.trace ℝ W M
  simp_rw [hquad, hproj_inner]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ ℓ : Fin (n + 1), μ i * ⟪(b i).val, e ℓ⟫_ℝ ^ 2
      = ∑ i, μ i * (∑ ℓ : Fin (n + 1), ⟪(b i).val, e ℓ⟫_ℝ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i, μ i := Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_inner_basisFun_sq, Submodule.norm_coe, b.orthonormal.1 i, one_pow, mul_one]
    _ = LinearMap.trace ℝ W M := by
        rw [LinearMap.trace_eq_sum_inner M b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM.apply_eigenvectorBasis rfl i, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i]
        dsimp only [RCLike.ofReal_real_eq_id, id_eq, μ]; ring

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hi, hsum⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · exact (ha_int.add hi).congr (.of_forall fun x ↦ by simp [Finset.sum_insert ha])
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int hi, hsum]

end Helpers

/-! ### Section 1: Paper definitions (Section 1 & Section 2) -/

section Definitions

variable {n : ℕ}

/-- The `k`-th elementary symmetric function $\sigma_k$ of the principal radii of curvature of `K`
at $x \in \mathbb{S}^n$. -/
def principalRadiiSymm (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.val)

/-- The density $h_K / \mathcal{K}_K$ of the unnormalized cone-volume measure $dV_K = (h_K /
\mathcal{K}_K)\, d\theta$ with respect to the spherical Lebesgue measure $\theta$. -/
def coneVolumeDensity (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  K.innerSupportFun x.val / K.gaussCurvature x

/-- The total mass $\int_{\mathbb{S}^n} dV_K = \int_{\mathbb{S}^n} (h_K / \mathcal{K}_K)\, d\theta$
(equal to $(n + 1) \operatorname{vol}(K)$ for $C^2_+$ bodies with $0 \in \mathrm{int}(K)$). -/
def coneVolumeTotal (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, coneVolumeDensity K x
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

/-- The cone-volume centroid $c(K) = \frac{\int_{\mathbb{S}^n} Dh_K\, dV_K}{\int_{\mathbb{S}^n}
dV_K}$ from Eq. `(1.2)` (`\eqref{s1:translated-rescaled-body}`). -/
def coneVolumeCentroid (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (coneVolumeTotal K)⁻¹ •
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      coneVolumeDensity K x • gradient K.innerSupportFun x.val
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

/-- The shifted convex body $\tilde{K} := K - c(K)$. -/
def shiftedBody (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) :=
  (-coneVolumeCentroid K) +ᵥ K

/-- The normalized spherical average $\fint_{\mathbb{S}^n} \varphi\, d\theta :=
\frac{1}{\int_{\mathbb{S}^n} d\theta} \int_{\mathbb{S}^n} \varphi\, d\theta$. -/
def sphereAvg (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) : ℝ :=
  (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, φ x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) /
    ∫ _x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

/-- Half the mean width $\fint_{\mathbb{S}^n} h_K\, d\theta$. -/
def meanWidthHalf (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  sphereAvg (fun x ↦ K.innerSupportFun x.val)

/-- The translated and rescaled body $\bar{K} := \frac{K - c(K)}{\fint h_K\, d\theta}$ from
Eq. `(1.2)` (`\eqref{s1:translated-rescaled-body}`). -/
def normalizedBody (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) :=
  (meanWidthHalf K)⁻¹ • shiftedBody K

/-- The $L^2$-distance $\delta_2(L_1, L_2) := \bigl(\fint_{\mathbb{S}^n} |h_{L_1} - h_{L_2}|^2\,
d\theta\bigr)^{1/2}$ between two convex bodies (Section 2, Eq. `(2.1)`). -/
def l2Dist (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  Real.sqrt (sphereAvg (fun x ↦ (L₁.innerSupportFun x.val - L₂.innerSupportFun x.val) ^ 2))

/-- The Hausdorff distance $\delta_H(L_1, L_2) := \sup_{x \in \mathbb{S}^n} |h_{L_1}(x) -
h_{L_2}(x)|$ between two convex bodies (Section 2, Eq. `(2.2)`). -/
def hausdorffSupportDist (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  sSup (Set.range fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
    |L₁.innerSupportFun x.val - L₂.innerSupportFun x.val|)

/-- Definitional unfolding of `principalRadiiSymm`. -/
theorem principalRadiiSymm_def (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k K x =
      LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.val) := (rfl)

/-- Definitional unfolding of `coneVolumeDensity`. -/
theorem coneVolumeDensity_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    coneVolumeDensity K x = K.innerSupportFun x.val / K.gaussCurvature x := (rfl)

/-- Definitional unfolding of `coneVolumeTotal`. -/
theorem coneVolumeTotal_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    coneVolumeTotal K = ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      coneVolumeDensity K x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := (rfl)

/-- Definitional unfolding of `coneVolumeCentroid`. -/
theorem coneVolumeCentroid_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    coneVolumeCentroid K = (coneVolumeTotal K)⁻¹ •
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        coneVolumeDensity K x • gradient K.innerSupportFun x.val
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := (rfl)

/-- Definitional unfolding of `shiftedBody`. -/
theorem shiftedBody_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    shiftedBody K = (-coneVolumeCentroid K) +ᵥ K := (rfl)

/-- Definitional unfolding of `sphereAvg`. -/
theorem sphereAvg_def (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    sphereAvg φ = (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, φ x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) /
      ∫ _x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := (rfl)

/-- Definitional unfolding of `meanWidthHalf`. -/
theorem meanWidthHalf_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    meanWidthHalf K = sphereAvg (fun x ↦ K.innerSupportFun x.val) := (rfl)

/-- Definitional unfolding of `normalizedBody`. -/
theorem normalizedBody_def (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    normalizedBody K = (meanWidthHalf K)⁻¹ • shiftedBody K := (rfl)

/-- Definitional unfolding of `l2Dist`. -/
theorem l2Dist_def (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    l2Dist L₁ L₂ = Real.sqrt
      (sphereAvg (fun x ↦ (L₁.innerSupportFun x.val - L₂.innerSupportFun x.val) ^ 2)) := (rfl)

/-- Definitional unfolding of `hausdorffSupportDist`. -/
theorem hausdorffSupportDist_def (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    hausdorffSupportDist L₁ L₂ = sSup (Set.range fun x :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      |L₁.innerSupportFun x.val - L₂.innerSupportFun x.val|) := (rfl)

end Definitions

/-! ### Section 2: Principal radii, Gauss curvature, and spherical calculus -/

section SphericalCalculus

variable {n : ℕ}

/-- Zeroth elementary symmetric function $\sigma_0 = 1$. -/
@[simp, grind =]
theorem principalRadiiSymm_zero (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm 0 K x = 1 := LinearMap.elemSymm_zero _

/-- First elementary symmetric function $\sigma_1 = \mathrm{tr}(A[h])$. -/
theorem principalRadiiSymm_one (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm 1 K x =
      LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ (tangentialHessian K.innerSupportFun x.val) :=
  LinearMap.elemSymm_one _

/-- Top elementary symmetric function $\sigma_n = \det(A[h])$. -/
theorem principalRadiiSymm_top (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm n K x = LinearMap.det (tangentialHessian K.innerSupportFun x.val) := by
  rw [principalRadiiSymm_def, ← LinearMap.elemSymm_finrank]
  exact congrArg (LinearMap.elemSymm · _) (finrank_orth_sphere_succ n x).symm

/-- Vanishing of $\sigma_k$ for $k > n$. -/
@[simp, grind =]
theorem principalRadiiSymm_of_gt {k : ℕ} (hk : n < k)
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm k K x = 0 := by
  rw [principalRadiiSymm_def]
  exact LinearMap.elemSymm_of_gt ((finrank_orth_sphere_succ n x).trans_lt hk) _

/-- Reciprocal relation $\mathcal{K}(x)^{-1} = \sigma_n(x)$. -/
@[simp, grind =]
theorem inv_gaussCurvature_eq_principalRadiiSymm_top
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (K.gaussCurvature x)⁻¹ = principalRadiiSymm n K x := by
  rw [ConvexBody.gaussCurvature_def, inv_inv, principalRadiiSymm_top]

/-- Expressing `coneVolumeDensity` as $h \sigma_n$. -/
theorem coneVolumeDensity_eq_mul_principalRadiiSymm_top
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    coneVolumeDensity K x = K.innerSupportFun x.val * principalRadiiSymm n K x := by
  rw [coneVolumeDensity_def, div_eq_mul_inv, inv_gaussCurvature_eq_principalRadiiSymm_top]

/-- Positivity of the total spherical Lebesgue mass $\int_{\mathbb{S}^n} 1\, d\theta > 0$. -/
theorem integral_one_toSphere_pos (n : ℕ) :
    0 < ∫ _x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

/-- Any continuous function on $\mathbb{S}^n$ is integrable with respect to `volume.toSphere`. -/
theorem integrable_of_continuous_toSphere {F : Type*} [NormedAddCommGroup F]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Any everywhere-positive continuous function on $\mathbb{S}^n$ has strictly positive integral
against `volume.toSphere`. -/
theorem integral_pos_of_continuous_pos_toSphere
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hw_cont : Continuous w)
    (hw_pos : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, 0 < w x) :
    0 < ∫ x, w x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have : Nonempty (Sph n) := ⟨northPole n⟩
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw_cont.continuousOn
  have hle : ∫ _x : Sph n, w x₀ ∂(volume : Measure (Euc n)).toSphere ≤
      ∫ x, w x ∂(volume : Measure (Euc n)).toSphere :=
    integral_mono (integrable_const (w x₀)) (integrable_of_continuous_toSphere hw_cont)
      fun x ↦ hx₀_min (mem_univ x)
  have hpos : 0 < ∫ _x : Sph n, w x₀ ∂(volume : Measure (Euc n)).toSphere := by
    have h1 := integral_one_toSphere_pos n
    rw [integral_const, smul_eq_mul, mul_one] at h1
    rw [integral_const, smul_eq_mul]
    exact mul_pos h1 (hw_pos x₀)
  exact hpos.trans_le hle

/-- Proportionality between `volume.toSphere` and `TauCeti.riemannianVolume` on $\mathbb{S}^n$. -/
theorem toSphere_volume_eq_smul_riemannianVolume (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ /
        TauCeti.riemannianTotalVolume (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) •
        TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hσ0 : (volume : Measure (Euc n)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : (volume : Measure (Euc n)).toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hVpos : 0 < TauCeti.riemannianTotalVolume (𝓡 n) (Sph n) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := n)
  have hto : (volume : Measure (Euc n)).toSphere = ((volume : Measure (Euc n)).toSphere univ) •
      TauCeti.Probability.uniformSphereMeasure (Euc n) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, ENNReal.mul_inv_cancel hσ0 hσtop,
      one_smul]
  rw [PaperLib.Geometry.Riemannian.riemannianVolume_sphere_eq_smul_uniformSphereMeasure,
    smul_smul, ← ENNReal.ofReal_mul (div_nonneg measureReal_nonneg hVpos.le),
    div_mul_cancel₀ _ hVpos.ne', Measure.real, ENNReal.ofReal_toReal hσtop, ← hto]

/-- Integral proportionality between `volume.toSphere` and `TauCeti.riemannianVolume`. -/
theorem integral_toSphere_eq_smul_integral_riemannianVolume {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F) :
    ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ /
          TauCeti.riemannianTotalVolume (𝓡 n)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) •
        ∫ x, f x ∂TauCeti.riemannianVolume (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hVpos : 0 < TauCeti.riemannianTotalVolume (𝓡 n) (Sph n) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := n)
  conv_lhs => rw [toSphere_volume_eq_smul_riemannianVolume]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hVpos.le)]

/-- Green's first identity on $\mathbb{S}^n$ against `volume.toSphere`. -/
theorem integral_mul_laplaceBeltrami_toSphere
    {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    ∫ x, f x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      -∫ x, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, TauCeti.Manifold.mgradient (𝓡 n) g x⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_laplaceBeltrami hf (HasCompactSupport.of_compactSpace f) hg,
    smul_neg]

/-- Green's second identity on $\mathbb{S}^n$ against `volume.toSphere`. -/
theorem integral_mul_laplaceBeltrami_toSphere_symm
    {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    ∫ x, f x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ∫ x, TauCeti.Manifold.laplaceBeltrami (𝓡 n) f x * g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hf
      (HasCompactSupport.of_compactSpace f) hg]

/-- Integration by parts for divergence on $\mathbb{S}^n$ against `volume.toSphere`. -/
theorem integral_mul_divergence_toSphere
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    {X : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hX : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% X)) :
    ∫ x, f x * TauCeti.Manifold.divergence (𝓡 n) X x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      -∫ x, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, X x⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_divergence hf (HasCompactSupport.of_compactSpace f) hX, smul_neg]
  congr 2
  exact integral_congr_ae (.of_forall fun x ↦ (TauCeti.Manifold.inner_mgradient (X x)).symm)

/-- Extrinsic orthogonal-projection formula for the Riemannian gradient on $\mathbb{S}^n$. -/
theorem sphereTangentEquiv_mgradient_comp_coe
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hF : DifferentiableAt ℝ F x.val) :
    TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (F ∘ Subtype.val) x) =
      (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (gradient F x.val) := by
  let g_perp : (ℝ ∙ x.val)ᗮ := (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (gradient F x.val)
  have heq : TauCeti.Manifold.mgradient (𝓡 n) (F ∘ Subtype.val) x =
      (TauCeti.sphereTangentEquiv x).symm g_perp := by
    refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
    have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) Subtype.val x :=
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    have hu : (TauCeti.sphereTangentEquiv x v : Euc n) =
        mvfderiv (𝓡 n) ((↑) : Sph n → Euc n) x v := by
      rw [TauCeti.coe_sphereTangentEquiv_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply]
    rw [← (TauCeti.sphereTangentEquiv x).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ x.val)ᗮ.starProjection_eq_self_iff.mpr (TauCeti.sphereTangentEquiv x v).property,
      hu, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hF hι v]
  rw [heq, LinearIsometryEquiv.apply_symm_apply]

/-- Linear height function `x ↦ ⟪v, x.val⟫_ℝ` is smooth on $\mathbb{S}^n$. -/
theorem contMDiff_height_sphere (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ ⟪v, x.val⟫_ℝ) :=
  (innerSL ℝ v).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))

/-- Eigenfunction identity $\bar{\Delta} \langle v, x \rangle + n \langle v, x \rangle = 0$ on
$\mathbb{S}^n$. -/
theorem laplaceBeltrami_inner_add_eq_zero (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ ⟪v, y.val⟫_ℝ) x +
      (n : ℝ) * ⟪v, x.val⟫_ℝ = 0 := by
  rw [PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere (d := n) v x]
  ring

/-- Extrinsic formula for the spherical gradient of `x ↦ ⟪v, x.val⟫_ℝ`:
$d\iota_x(\bar{\nabla}\langle v, \cdot\rangle(x)) = v - \langle x, v\rangle x$. -/
theorem coe_sphereTangentEquiv_mgradient_inner (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ ⟪v, y.val⟫_ℝ) x) :
        EuclideanSpace ℝ (Fin (n + 1))) = v - ⟪x.val, v⟫_ℝ • x.val := by
  have hg : HasGradientAt (fun z : Euc n ↦ ⟪v, z⟫_ℝ) v x.val := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ v).hasFDerivAt
  change (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
      ((fun z : Euc n ↦ ⟪v, z⟫_ℝ) ∘ Subtype.val) x) : Euc n) = _
  rw [sphereTangentEquiv_mgradient_comp_coe hg.differentiableAt, hg.gradient,
    Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere]

/-- Every linear function has zero integral over $\mathbb{S}^n$:
$\int_{\mathbb{S}^n} \langle v, x \rangle\, d\theta(x) = 0$. -/
theorem integral_inner_toSphere_eq_zero (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ⟪v, x.val⟫_ℝ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  change ∫ x : Sph n, (innerSL ℝ v) x.val ∂(volume : Measure (Euc n)).toSphere = 0
  rw [(innerSL ℝ v).integral_comp_comm
    (integrable_of_continuous_toSphere continuous_subtypeVal),
    Measure.integral_coe_toSphere, map_zero]

/-- Orthogonality of $\mathbb{S}^n$ coordinate moments:
$\int_{\mathbb{S}^n} \langle w_1, x\rangle \langle w_2, x\rangle\, d\theta(x) =
\frac{1}{n + 1} \langle w_1, w_2 \rangle \int_{\mathbb{S}^n} d\theta$. -/
theorem integral_inner_mul_inner_toSphere (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ *
        ∫ _x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  set σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hσ0 : σ univ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : σ univ ≠ ⊤ := measure_ne_top _ _
  have hto : σ = (σ univ) • TauCeti.Probability.uniformSphereMeasure (Euc n) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, ENNReal.mul_inv_cancel hσ0 hσtop,
      one_smul]
  have h1 : (∫ _x : Sph n, (1 : ℝ) ∂σ) = σ.real univ := by
    rw [integral_const, smul_eq_mul, mul_one]
  rw [h1]
  conv_lhs => rw [hto, integral_smul_measure]
  rw [smul_eq_mul, ← Measure.real]
  have hbasis_off (i j : Fin (n + 1)) (hij : i ≠ j) :
      ∫ x : Sph n, x.val i * x.val j ∂TauCeti.Probability.uniformSphereMeasure (Euc n) = 0 := by
    let L := PaperLib.Geometry.Riemannian.coordReflectionLinearIsometryEquiv (d := n) i
    have heq := L.integral_comp_uniformSphereMeasure (fun y : Euc n ↦ y i * y j)
    have hneg : (fun x : Sph n ↦ L x.val i * L x.val j) = fun x : Sph n ↦ -(x.val i * x.val j) := by
      funext x
      simp [L, PaperLib.Geometry.Riemannian.coordReflectionLinearIsometryEquiv_apply, hij.symm]
    change (∫ x : Sph n, L x.val i * L x.val j
        ∂TauCeti.Probability.uniformSphereMeasure (Euc n)) = _ at heq
    rw [hneg, integral_neg] at heq
    linarith
  have hbasis_diag (i : Fin (n + 1)) :
      ∫ x : Sph n, x.val i * x.val i ∂TauCeti.Probability.uniformSphereMeasure (Euc n) =
        1 / ((n + 1 : ℕ) : ℝ) := by
    have hsq := PaperLib.Geometry.Riemannian.integral_coord_sq_uniformSphereMeasure (d := n) i
    push_cast
    simpa only [sq] using hsq
  have hexp (x : Sph n) :
      ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (w₁ i * w₂ j) * (x.val i * x.val j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij (i j : Fin (n + 1)) :
      Integrable (fun x : Sph n ↦ (w₁ i * w₂ j) * (x.val i * x.val j))
        (TauCeti.Probability.uniformSphereMeasure (Euc n)) := by
    have hcont : Continuous (fun x : Sph n ↦ (w₁ i * w₂ j) * (x.val i * x.val j)) :=
      continuous_const.mul
        (((EuclideanSpace.proj i).continuous.comp continuous_subtypeVal).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_i (i : Fin (n + 1)) :
      Integrable (fun x : Sph n ↦ ∑ j : Fin (n + 1), (w₁ i * w₂ j) * (x.val i * x.val j))
        (TauCeti.Probability.uniformSphereMeasure (Euc n)) :=
    (integral_finset_sum_real _ Finset.univ fun j _ ↦ hint_ij i j).1
  have huni :
      (∫ x : Sph n, ⟪w₁, x.val⟫_ℝ * ⟪w₂, x.val⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure (Euc n)) =
        (1 / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ := by
    rw [integral_congr_ae (.of_forall hexp),
      (integral_finset_sum_real _ Finset.univ fun i _ ↦ hint_i i).2]
    calc ∑ i : Fin (n + 1), ∫ x : Sph n, ∑ j : Fin (n + 1), (w₁ i * w₂ j) * (x.val i * x.val j)
            ∂TauCeti.Probability.uniformSphereMeasure (Euc n)
        = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (w₁ i * w₂ j) *
            ∫ x : Sph n, x.val i * x.val j ∂TauCeti.Probability.uniformSphereMeasure (Euc n) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(integral_finset_sum_real _ Finset.univ fun j _ ↦ hint_ij i j).2]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin (n + 1), (w₁ i * w₂ i) * (1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [hbasis_diag]
          · intro j _ hji; rw [hbasis_off i j hji.symm, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      _ = (1 / ((n + 1 : ℕ) : ℝ)) * ⟪w₁, w₂⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [huni]; ring

section BodyProperties

variable {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- On a `C²_+` convex body, $\sigma_k > 0$ for every $k \le n$. -/
theorem principalRadiiSymm_pos (hK : K.IsC2Plus) {k : ℕ} (hk : k ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 < principalRadiiSymm k K x := by
  rw [principalRadiiSymm_def]
  exact (tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1
    (sphere_val_ne_zero x)).elemSymm_pos_of_pos
      (fun v hv ↦ by rw [real_inner_comm]; exact hK.tangentialHessian_pos x hv)
      (hk.trans_eq (finrank_orth_sphere_succ n x).symm)

/-- Continuity of $\sigma_k$ on $\mathbb{S}^n$ for any `C²_+` convex body. -/
theorem continuous_principalRadiiSymm (hK : K.IsC2Plus) (k : ℕ) :
    Continuous (principalRadiiSymm k K) := by
  have hK2 := (isC2Plus_iff.mp hK).1
  rw [show principalRadiiSymm k K =
      (fun M : Euc n →L[ℝ] Euc n ↦ LinearMap.elemSymm k M.toLinearMap) ∘
        (fun x : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) x.val) from
    funext fun x ↦ elemSymm_tangentialHessian_eq_fderiv_gradient hK2 k x]
  exact (contDiff_elemSymm_clm n k).continuous.comp
    ((continuousOn_fderiv_gradient hK2).comp_continuous continuous_subtypeVal sphere_val_ne_zero)

/-- `C¹` manifold smoothness of $\sigma_k$ on $\mathbb{S}^n$ when `h` is `C³` away from `0`. -/
theorem contMDiff_principalRadiiSymm
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (principalRadiiSymm k K) := by
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := hK3.of_le (by norm_num)
  have hgrad_c2 := contDiffOn_gradient_of_contDiffOn (m := 2) hK3
  have hfderiv_c1 : ContDiffOn ℝ 1 (fun z : Euc n ↦ fderiv ℝ (gradient K.innerSupportFun) z)
      ({0}ᶜ : Set (Euc n)) := fun _ hz ↦
    ((hgrad_c2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      (m := 1) le_rfl).contDiffWithinAt
  rw [show principalRadiiSymm k K = fun x : Sph n ↦
    LinearMap.elemSymm k (fderiv ℝ (gradient K.innerSupportFun) x.val).toLinearMap from
    funext fun x ↦ elemSymm_tangentialHessian_eq_fderiv_gradient hK2 k x]
  exact ((contDiff_elemSymm_clm n k).of_le (by simp)).contMDiff.comp
    (contMDiff_comp_coe_sphere_of_contDiffOn hfderiv_c1)

/-- Continuity of `ConvexBody.gaussCurvature` on $\mathbb{S}^n$. -/
theorem continuous_gaussCurvature (hK : K.IsC2Plus) : Continuous K.gaussCurvature := by
  rw [show K.gaussCurvature = fun x ↦ (principalRadiiSymm n K x)⁻¹ from
    funext fun x ↦ by rw [ConvexBody.gaussCurvature_def, principalRadiiSymm_top]]
  exact (continuous_principalRadiiSymm hK n).inv₀ fun x ↦
    (principalRadiiSymm_pos hK le_rfl x).ne'

/-- `C¹` smoothness of `ConvexBody.gaussCurvature` on $\mathbb{S}^n$. -/
theorem contMDiff_gaussCurvature (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 K.gaussCurvature := by
  have hm := contMDiff_principalRadiiSymm hK3 n
  rw [show K.gaussCurvature = fun x ↦ (principalRadiiSymm n K x)⁻¹ from
    funext fun x ↦ by rw [ConvexBody.gaussCurvature_def, principalRadiiSymm_top]]
  exact fun x ↦ (contDiffAt_inv ℝ (principalRadiiSymm_pos hK le_rfl x).ne').contMDiffAt.comp x
    (hm x)

/-- Translation invariance of `ConvexBody.gaussCurvature`. -/
theorem gaussCurvature_vadd
    (hK : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (v +ᵥ K).gaussCurvature x = K.gaussCurvature x := by
  rw [ConvexBody.gaussCurvature_def, ConvexBody.gaussCurvature_def,
    tangentialHessian_vadd hK v (sphere_val_ne_zero x)]

/-- If `0 ∈ interior K`, then `0 < K.innerSupportFun x.val` on $\mathbb{S}^n$. -/
theorem innerSupportFun_pos_of_zero_mem_interior
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : 0 < K.innerSupportFun x.val :=
  (K.zero_mem_interior_iff_forall_sphere_pos.mp h0) x

/-- For a `C²_+` convex body, the restricted support function on $\mathbb{S}^n$ is `C²`. -/
theorem contMDiff_innerSupportFun_sphere (hK : K.IsC2Plus) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2
      (K.innerSupportFun ∘
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _)) :=
  contMDiff_comp_coe_sphere_of_contDiffOn (isC2Plus_iff.mp hK).1

/-- Continuity of `gradient K.innerSupportFun` restricted to $\mathbb{S}^n$. -/
theorem continuous_gradient_innerSupportFun_sphere (hK : K.IsC2Plus) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      gradient K.innerSupportFun x.val) :=
  (contDiffOn_gradient_of_contDiffOn (m := 1) (isC2Plus_iff.mp hK).1).continuousOn.comp_continuous
    continuous_subtypeVal sphere_val_ne_zero

/-- Positivity of `coneVolumeDensity` on a `C²_+` convex body with `0 ∈ interior K`. -/
theorem coneVolumeDensity_pos (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 < coneVolumeDensity K x :=
  div_pos (innerSupportFun_pos_of_zero_mem_interior h0 x) (hK.gaussCurvature_pos x)

/-- Continuity of `coneVolumeDensity` on $\mathbb{S}^n$. -/
theorem continuous_coneVolumeDensity (hK : K.IsC2Plus) : Continuous (coneVolumeDensity K) :=
  (contMDiff_innerSupportFun_sphere hK).continuous.div (continuous_gaussCurvature hK)
    (fun x ↦ hK.gaussCurvature_ne_zero x)

/-- Positivity of `coneVolumeTotal`. -/
theorem coneVolumeTotal_pos (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    0 < coneVolumeTotal K :=
  integral_pos_of_continuous_pos_toSphere (continuous_coneVolumeDensity hK)
    (coneVolumeDensity_pos hK h0)

/-- Volume formula $\operatorname{vol}(K) = \frac{1}{n + 1} \int_{\mathbb{S}^n} dV_K$. -/
theorem volume_real_eq_div_coneVolumeTotal (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      coneVolumeTotal K / ((n + 1 : ℕ) : ℝ) := by
  rw [hK.volume_real_eq_integral_det_tangentialHessian (Nat.le_add_left 1 n) h0,
    coneVolumeTotal_def, one_div, inv_mul_eq_div]
  congr 1
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  rw [coneVolumeDensity_eq_mul_principalRadiiSymm_top, principalRadiiSymm_top]

/-- Inverse Gauss map decomposition $Dh(x) = h(x)\, x + d\iota_x(\bar{\nabla} h(x))$. -/
theorem gradient_innerSupportFun_eq_add_mgradient (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    gradient K.innerSupportFun x.val = K.innerSupportFun x.val • x.val +
      (TauCeti.sphereTangentEquiv x
        (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) :
        EuclideanSpace ℝ (Fin (n + 1))) := by
  have hK2 := (isC2Plus_iff.mp hK).1
  have hdiff : DifferentiableAt ℝ K.innerSupportFun x.val :=
    (hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (sphere_val_ne_zero x))).differentiableAt (by norm_num)
  have hin : ⟪x.val, gradient K.innerSupportFun x.val⟫_ℝ = K.innerSupportFun x.val := by
    rw [real_inner_comm]; exact inner_gradient_self_eq hK2
      (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x)
  rw [sphereTangentEquiv_mgradient_comp_coe hdiff, Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_orth_span_sphere, hin, add_sub_cancel]

/-- Pythagorean identity $\|Dh(x)\|^2 = h(x)^2 + \|\bar{\nabla} h(x)\|^2$. -/
theorem norm_gradient_innerSupportFun_sq_eq (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖gradient K.innerSupportFun x.val‖ ^ 2 = K.innerSupportFun x.val ^ 2 +
      ‖TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 := by
  let w := TauCeti.sphereTangentEquiv x
    (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)
  have horth : ⟪K.innerSupportFun x.val • x.val, (w : Euc n)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property,
      mul_zero]
  rw [gradient_innerSupportFun_eq_add_mgradient hK x, norm_add_sq_real, horth, mul_zero, add_zero,
    norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs, sq_abs, Submodule.norm_coe,
    LinearIsometryEquiv.norm_map]

/-- Intrinsic spherical Hessian identity $\bar{\nabla}^2 h + h \bar{g} = A[h]$. -/
theorem hessian_innerSupportFun_add_mul_inner_eq (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v₁ v₂ : TangentSpace (𝓡 n) x) :
    TauCeti.Manifold.hessian (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x v₁ v₂ +
        K.innerSupportFun x.val * ⟪v₁, v₂⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv x v₁,
        tangentialHessian K.innerSupportFun x.val (TauCeti.sphereTangentEquiv x v₂)⟫_ℝ := by
  have hK2 := (isC2Plus_iff.mp hK).1
  have hcont2 : ContDiffAt ℝ 2 K.innerSupportFun x.val :=
    hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (sphere_val_ne_zero x))
  have heuler : ⟪gradient K.innerSupportFun x.val, x.val⟫_ℝ = K.innerSupportFun x.val :=
    inner_gradient_self_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
      (sphere_val_ne_zero x)
  let e := (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearEquiv
  have hgrad_fd : fderiv ℝ (gradient K.innerSupportFun) x.val =
      e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ K.innerSupportFun) x.val) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp x.val
      ((hcont2.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hfd2 (a b : Euc n) : fderiv ℝ (fderiv ℝ K.innerSupportFun) x.val a b =
      ⟪fderiv ℝ (gradient K.innerSupportFun) x.val a, b⟫_ℝ := by
    rw [hgrad_fd, ContinuousLinearMap.comp_apply]
    exact (congrArg (fun φ : StrongDual ℝ (Euc n) ↦ φ b) (e.apply_symm_apply _)).symm
  let u₁ := TauCeti.sphereTangentEquiv x v₁; let u₂ := TauCeti.sphereTangentEquiv x v₂
  have hu_eq (v : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) ((↑) : Sph n → Euc n) x v = (TauCeti.sphereTangentEquiv x v : Euc n) := by
    rw [TauCeti.coe_sphereTangentEquiv_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]
  have hrhs : ⟪u₁, tangentialHessian K.innerSupportFun x.val u₂⟫_ℝ =
      ⟪fderiv ℝ (gradient K.innerSupportFun) x.val u₁.val, u₂.val⟫_ℝ := by
    rw [real_inner_comm, inner_tangentialHessian_eq,
      inner_fderiv_gradient_symm hK2 (sphere_val_ne_zero x), real_inner_comm]
  rw [TauCeti.hessian_comp_coe_sphere hcont2, heuler, hu_eq v₁, hu_eq v₂,
    iteratedFDeriv_two_apply, hfd2, hrhs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u₁, u₂]
  ring

/-- Trace / Laplace--Beltrami identity $\sigma_1 = \bar{\Delta} h + n h$. -/
theorem principalRadiiSymm_one_eq_laplaceBeltrami_add (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    principalRadiiSymm 1 K x =
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
        (n : ℝ) * K.innerSupportFun x.val := by
  have hdim_T : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    (TauCeti.sphereTangentEquiv x).toLinearEquiv.finrank_eq.trans (finrank_orth_sphere_succ n x)
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr hdim_T)
  let b' : OrthonormalBasis (Fin n) ℝ (ℝ ∙ x.val)ᗮ := b.map (TauCeti.sphereTangentEquiv x)
  rw [principalRadiiSymm_one,
    LinearMap.trace_eq_sum_inner (tangentialHessian K.innerSupportFun x.val) b',
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) _ x b]
  have hsum : ∑ i : Fin n, ⟪b' i, tangentialHessian K.innerSupportFun x.val (b' i)⟫_ℝ =
      ∑ i : Fin n, (TauCeti.Manifold.hessian (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x (b i) (b i) +
        K.innerSupportFun x.val) := Finset.sum_congr rfl fun i _ ↦ by
    simpa [b', real_inner_self_eq_norm_sq, b.orthonormal.1 i] using
      (hessian_innerSupportFun_add_mul_inner_eq hK x (b i) (b i)).symm
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Positivity of $\bar{\Delta} h + n h > 0$ for `1 ≤ n` on a `C²_+` convex body. -/
theorem laplaceBeltrami_add_pos (hn : 1 ≤ n) (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 < TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
      (n : ℝ) * K.innerSupportFun x.val := by
  rw [← principalRadiiSymm_one_eq_laplaceBeltrami_add hK x]
  exact principalRadiiSymm_pos hK hn x

/-- Continuity of $\bar{\Delta} h + n h$ on $\mathbb{S}^n$. -/
theorem continuous_laplaceBeltrami_add (hK : K.IsC2Plus) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
        (n : ℝ) * K.innerSupportFun x.val) :=
  (continuous_principalRadiiSymm hK 1).congr (principalRadiiSymm_one_eq_laplaceBeltrami_add hK)

/-- Continuity of `‖mgradient (h ∘ Subtype.val)‖ ^ 2` on $\mathbb{S}^n$. -/
theorem continuous_norm_sq_mgradient_innerSupportFun (hK : K.IsC2Plus) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ‖TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2) := by
  have heq : (fun x : Sph n ↦
        ‖TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2) =
      fun x : Sph n ↦ ‖gradient K.innerSupportFun x.val‖ ^ 2 - K.innerSupportFun x.val ^ 2 :=
    funext fun x ↦ by linarith [norm_gradient_innerSupportFun_sq_eq hK x]
  rw [heq]
  exact ((continuous_gradient_innerSupportFun_sphere hK).norm.pow 2).sub
    ((contMDiff_innerSupportFun_sphere hK).continuous.pow 2)

/-- Spherical gradient of `x ↦ ⟪gradient K.innerSupportFun x.val, v⟫_ℝ`. -/
theorem sphereTangentEquiv_mgradient_inner_gradient_eq (hK : K.IsC2Plus)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ⟪gradient K.innerSupportFun y.val, v⟫_ℝ) x) =
      tangentialHessian K.innerSupportFun x.val ((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto v) := by
  have hK2 := (isC2Plus_iff.mp hK).1; have hx_ne := sphere_val_ne_zero x
  have hg_diff := differentiableAt_gradient_of_contDiffOn hK2 hx_ne
  let F : Euc n → ℝ := fun z ↦ ⟪gradient K.innerSupportFun z, v⟫_ℝ
  have hF_grad : HasGradientAt F (fderiv ℝ (gradient K.innerSupportFun) x.val v) x.val := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hd := (innerSL ℝ v).hasFDerivAt.comp x.val hg_diff.hasFDerivAt
    rw [show F = fun z : Euc n ↦ ⟪v, gradient K.innerSupportFun z⟫_ℝ from
      funext fun z ↦ real_inner_comm v (gradient K.innerSupportFun z)]
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    exact (inner_fderiv_gradient_symm hK2 hx_ne v w).symm
  have hv_decomp : v =
      ((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto v : Euc n) + ⟪x.val, v⟫_ℝ • x.val := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere,
      sub_add_cancel]
  change TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (F ∘ Subtype.val) x) = _
  rw [sphereTangentEquiv_mgradient_comp_coe hF_grad.differentiableAt, hF_grad.gradient,
    tangentialHessian_apply]; congr 1; conv_lhs => rw [hv_decomp]
  rw [map_add, map_smul,
    fderiv_gradient_self hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) hx_ne,
    smul_zero, add_zero]

/-- If `h` is `C³` on $\mathbb{R}^{n+1} \setminus \{0\}$, then
`x ↦ ⟪gradient K.innerSupportFun x.val, v⟫_ℝ` is `C²` on $\mathbb{S}^n$. -/
theorem contMDiff_two_inner_gradient_innerSupportFun
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ⟪gradient K.innerSupportFun x.val, v⟫_ℝ) :=
  contMDiff_comp_coe_sphere_of_contDiffOn
    (((InnerProductSpace.toDual ℝ (Euc n) v).contDiff.comp_contDiffOn
      (contDiffOn_gradient_of_contDiffOn (m := 2) hK3)).congr fun _ _ ↦ real_inner_comm v _)

end BodyProperties

end SphericalCalculus

/-! ### Section 3: Ball characterizations and shifted/normalized body properties -/

section BallAndShiftedBody

variable {n : ℕ}

/-- On $\mathbb{S}^n$ (`1 ≤ n`), any `C¹` function with vanishing Riemannian gradient is
constant. -/
theorem eq_const_of_mgradient_eq_zero_sphere (hn : 1 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hgrad : ∀ x, TauCeti.Manifold.mgradient (𝓡 n) f x = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  have hrank : 1 < Module.rank ℝ (Euc n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n + 1)
  have : PreconnectedSpace (Sph n) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  refine ⟨f (northPole n), fun x ↦ (hf.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (TauCeti.Manifold.mgradient_eq_zero_iff.mp (hgrad z)))
    x (northPole n)⟩

/-- Shifted-ball characterization from support function $h(x) = c + \langle x, v \rangle$. -/
theorem eq_vadd_closedBall_of_innerSupportFun_eq_add_inner
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {c : ℝ} {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hsupp : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.val = c + ⟪x.val, v⟫_ℝ) :
    ∃ hc : 0 < c,
      K = v +ᵥ ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) c hc.le := by
  let x₀ := northPole n
  have hp1 := innerSupportFun_pos_of_zero_mem_interior h0 x₀
  have hp2 := innerSupportFun_pos_of_zero_mem_interior h0 (-x₀)
  rw [hsupp x₀] at hp1; rw [hsupp (-x₀)] at hp2
  change 0 < c + ⟪-x₀.val, v⟫_ℝ at hp2; rw [inner_neg_left] at hp2
  have hc : 0 < c := by linarith
  refine ⟨hc, ?_⟩
  rw [eq_iff_innerSupportFun_eq]; ext z
  by_cases hz : z = 0
  · subst hz; simp [innerSupportFun_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    conv_lhs => rw [← norm_smul_unitDir hz]
    rw [K.innerSupportFun_smul_of_nonneg _ hz_pos.le, hsupp (unitDir hz), innerSupportFun_vadd,
      innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
    simp only [map_zero, zero_add, LinearIsometryEquiv.norm_map]
    have hinner : ‖z‖ * ⟪(unitDir hz : Euc n), v⟫_ℝ = ⟪v, z⟫_ℝ := by
      rw [real_inner_comm, ← real_inner_smul_right, norm_smul_unitDir hz]
    linarith

/-- Origin-centered ball characterization from constant support function $h \equiv r$. -/
theorem eq_closedBall_of_innerSupportFun_eq_const
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) {r : ℝ}
    (hsupp : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.val = r) :
    ∃ hr : 0 < r,
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le := by
  obtain ⟨hr, hK_eq⟩ := eq_vadd_closedBall_of_innerSupportFun_eq_add_inner h0
    (c := r) (v := 0) (fun x ↦ by simp [hsupp x])
  rw [zero_vadd] at hK_eq; exact ⟨hr, hK_eq⟩

section ShiftedBodyProps

variable {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Support function of $\tilde{K} = K - c(K)$: $\tilde{h}(x) = h(x) - \langle c(K), x \rangle$. -/
theorem innerSupportFun_shiftedBody (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (shiftedBody K).innerSupportFun z = K.innerSupportFun z - ⟪coneVolumeCentroid K, z⟫_ℝ := by
  rw [shiftedBody_def, innerSupportFun_vadd, inner_neg_left]; ring

/-- Ambient gradient of $\tilde{h}$: $D\tilde{h}(z) = Dh(z) - c(K)$ for $z \ne 0$. -/
theorem gradient_innerSupportFun_shiftedBody (hK : K.IsC2Plus)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    gradient (shiftedBody K).innerSupportFun z =
      gradient K.innerSupportFun z - coneVolumeCentroid K := by
  have hdiff : DifferentiableAt ℝ K.innerSupportFun z :=
    ((isC2Plus_iff.mp hK).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt (by norm_num)
  have hgrad_lin : HasGradientAt (fun y : Euc n ↦ ⟪coneVolumeCentroid K, y⟫_ℝ)
      (coneVolumeCentroid K) z := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ (coneVolumeCentroid K)).hasFDerivAt
  have heq : (shiftedBody K).innerSupportFun =
      fun y : Euc n ↦ K.innerSupportFun y - ⟪coneVolumeCentroid K, y⟫_ℝ :=
    funext (innerSupportFun_shiftedBody K)
  rw [heq]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by
    rw [map_sub]
    exact hdiff.hasGradientAt.hasFDerivAt.sub hgrad_lin.hasFDerivAt)).gradient

/-- `shiftedBody K` inherits `IsC2Plus`. -/
theorem isC2Plus_shiftedBody (hK : K.IsC2Plus) : (shiftedBody K).IsC2Plus := by
  rw [shiftedBody_def]; exact hK.vadd (-coneVolumeCentroid K)

/-- `shiftedBody K` inherits `IsSmoothStrictlyConvex`. -/
theorem isSmoothStrictlyConvex_shiftedBody (hK : K.IsSmoothStrictlyConvex) :
    (shiftedBody K).IsSmoothStrictlyConvex := by
  rw [shiftedBody_def]; exact hK.vadd (-coneVolumeCentroid K)

/-- Invariance of $\bar{\Delta} + n$ under translation by $-c(K)$ (Eq. `(3.4)`):
$\bar{\Delta}\tilde{h} + n\tilde{h} = \bar{\Delta} h + n h$. -/
theorem laplaceBeltrami_add_shiftedBody_eq (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) ((shiftedBody K).innerSupportFun ∘ Subtype.val) x +
        (n : ℝ) * (shiftedBody K).innerSupportFun x.val =
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
        (n : ℝ) * K.innerSupportFun x.val := by
  rw [← principalRadiiSymm_one_eq_laplaceBeltrami_add (isC2Plus_shiftedBody hK) x,
    ← principalRadiiSymm_one_eq_laplaceBeltrami_add hK x,
    principalRadiiSymm_def, principalRadiiSymm_def, shiftedBody_def,
    tangentialHessian_vadd (isC2Plus_iff.mp hK).1 (-coneVolumeCentroid K) (sphere_val_ne_zero x)]

/-- Support bound $\langle c(K), v \rangle \le h_K(v)$ for all $v \in \mathbb{S}^n$
(Section 3, Eq. `(3.10)`). -/
theorem inner_coneVolumeCentroid_le_innerSupportFun (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ⟪coneVolumeCentroid K, v.val⟫_ℝ ≤ K.innerSupportFun v.val := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hV_pos : 0 < coneVolumeTotal K := coneVolumeTotal_pos hK h0
  have hint_vec : Integrable (fun x : Sph n ↦
      coneVolumeDensity K x • gradient K.innerSupportFun x.val) σ :=
    integrable_of_continuous_toSphere
      ((continuous_coneVolumeDensity hK).smul (continuous_gradient_innerSupportFun_sphere hK))
  have hint_sc : Integrable (fun x : Sph n ↦
      coneVolumeDensity K x * K.innerSupportFun v.val) σ :=
    integrable_of_continuous_toSphere ((continuous_coneVolumeDensity hK).mul continuous_const)
  rw [coneVolumeCentroid_def, real_inner_smul_left]
  rw [real_inner_comm]
  change (coneVolumeTotal K)⁻¹ * (innerSL ℝ v.val)
      (∫ x : Sph n, coneVolumeDensity K x • gradient K.innerSupportFun x.val ∂σ) ≤
    K.innerSupportFun v.val
  rw [← (innerSL ℝ v.val).integral_comp_comm hint_vec]
  have hle : (∫ x : Sph n, (innerSL ℝ v.val) (coneVolumeDensity K x •
        gradient K.innerSupportFun x.val) ∂σ) ≤
      ∫ x : Sph n, coneVolumeDensity K x * K.innerSupportFun v.val ∂σ := by
    refine integral_mono ((innerSL ℝ v.val).integrable_comp hint_vec) hint_sc fun x ↦ ?_
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    have hmem : gradient K.innerSupportFun x.val ∈ (K : Set (Euc n)) :=
      frontier_subset_iff_isClosed.mpr K.isClosed (hK.gradient_innerSupportFun_mem_frontier x)
    exact mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun v.val hmem)
      (coneVolumeDensity_pos hK h0 x).le
  rw [integral_mul_const] at hle
  calc (coneVolumeTotal K)⁻¹ *
          (∫ x : Sph n, (innerSL ℝ v.val) (coneVolumeDensity K x •
            gradient K.innerSupportFun x.val) ∂σ)
      ≤ (coneVolumeTotal K)⁻¹ * (coneVolumeTotal K * K.innerSupportFun v.val) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hV_pos.le)
    _ = K.innerSupportFun v.val := by rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]

/-- Nonnegativity of the shifted support function $\tilde{h}(v) \ge 0$ for all $v \in \mathbb{S}^n$
(Section 3, line `384`). -/
theorem innerSupportFun_shiftedBody_nonneg (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 ≤ (shiftedBody K).innerSupportFun v.val := by
  rw [innerSupportFun_shiftedBody]
  linarith [inner_coneVolumeCentroid_le_innerSupportFun hK h0 v]

/-- Positivity of `meanWidthHalf K` when `0 ∈ interior K`. -/
theorem meanWidthHalf_pos (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    0 < meanWidthHalf K :=
  div_pos (integral_pos_of_continuous_pos_toSphere
    (contMDiff_innerSupportFun_sphere hK).continuous
    (innerSupportFun_pos_of_zero_mem_interior h0)) (integral_one_toSphere_pos n)

/-- Translation invariance of the spherical mean width:
$\fint_{\mathbb{S}^n} \tilde{h}\, d\theta = \fint_{\mathbb{S}^n} h\, d\theta$. -/
theorem meanWidthHalf_shiftedBody_eq (hK : K.IsC2Plus) :
    meanWidthHalf (shiftedBody K) = meanWidthHalf K := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  rw [meanWidthHalf_def, meanWidthHalf_def, sphereAvg_def, sphereAvg_def]
  congr 1
  rw [show (fun x : Sph n ↦ (shiftedBody K).innerSupportFun x.val) =
      fun x : Sph n ↦ K.innerSupportFun x.val - ⟪coneVolumeCentroid K, x.val⟫_ℝ from
    funext fun x ↦ innerSupportFun_shiftedBody K x.val,
    integral_sub (f := fun x : Sph n ↦ K.innerSupportFun x.val)
      (integrable_of_continuous_toSphere (contMDiff_innerSupportFun_sphere hK).continuous)
      (integrable_of_continuous_toSphere (continuous_const.inner continuous_subtypeVal)),
    integral_inner_toSphere_eq_zero, sub_zero]

/-- Support function of the normalized body $\bar{K} = \frac{K - c(K)}{\fint h\, d\theta}$:
$h_{\bar{K}}(x) = \tilde{h}(x) / \fint h\, d\theta$. -/
theorem innerSupportFun_normalizedBody (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (normalizedBody K).innerSupportFun z =
      (shiftedBody K).innerSupportFun z / meanWidthHalf K := by
  rw [normalizedBody_def,
    ConvexBody.innerSupportFun_smul (inv_nonneg.mpr (meanWidthHalf_pos hK h0).le),
    inv_mul_eq_div]

end ShiftedBodyProps

end BallAndShiftedBody

/-! ### Section 4: Lemma 3.1 (`\eqref{s1:key-ineq}`, `[IM23a, Lem. 3.2]`) -/

section Lemma31

private def ambientNewton {n : ℕ} (K : ConvexBody (Euc n)) : ℕ → Sph n → Euc n → Euc n
  | 0, _, _ => 0
  | k + 1, x, z =>
      principalRadiiSymm k K x • z -
        fderiv ℝ (gradient K.innerSupportFun) x.val (ambientNewton K k x z)

private lemma coe_newtonTensor_tangentialHessian_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (x : Sph n) (u : (ℝ ∙ x.val)ᗮ) :
    ((LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.val) u :
        (ℝ ∙ x.val)ᗮ) : Euc n) =
      ambientNewton K k x u.val := by
  induction k with
  | zero => simp [ambientNewton]
  | succ k ih =>
    rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_smul,
      coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x), ih,
      ← principalRadiiSymm_def]
    rfl

private lemma continuous_fderiv_gradient_sphere {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) : Continuous (fun x : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) x.val) :=
  (continuousOn_fderiv_gradient (isC2Plus_iff.mp hK).1).comp_continuous continuous_subtypeVal
    sphere_val_ne_zero

private lemma continuous_ambientNewton {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (k : ℕ)
    {z : Sph n → Euc n} (hz : Continuous z) :
    Continuous (fun x : Sph n ↦ ambientNewton K k x (z x)) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ((continuous_principalRadiiSymm hK k).smul hz).sub
      ((continuous_fderiv_gradient_sphere hK).clm_apply ih)

private lemma continuous_newtonTensor_mgradient_inner_gradient {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (v : Euc n) :
    Continuous (fun x : Sph n ↦ K.innerSupportFun x.val ^ 2 *
      ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.val)
          (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, v⟫_ℝ) x)),
        TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, v⟫_ℝ) x)⟫_ℝ) := by
  let z (x : Sph n) : Euc n :=
    fderiv ℝ (gradient K.innerSupportFun) x.val (v - ⟪x.val, v⟫_ℝ • x.val)
  have hz_cont : Continuous z :=
    (continuous_fderiv_gradient_sphere hK).clm_apply
      (continuous_const.sub ((continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const).smul
        continuous_subtypeVal))
  refine (((contMDiff_innerSupportFun_sphere hK).continuous.pow 2).mul
    ((continuous_ambientNewton hK k hz_cont).inner (𝕜 := ℝ) hz_cont)).congr fun x ↦ ?_
  change K.innerSupportFun x.val ^ 2 * ⟪ambientNewton K k x (z x), z x⟫_ℝ = _
  congr 1; symm
  rw [Submodule.coe_inner, coe_newtonTensor_tangentialHessian_eq hK,
    sphereTangentEquiv_mgradient_inner_gradient_eq hK v x,
    coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
      (fun w _ hc ↦ K.innerSupportFun_smul_of_nonneg w hc) (sphere_val_ne_zero x),
    Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere]

private lemma sum_newtonTensor_mgradient_inner_gradient_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (x : Sph n) :
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    ∑ ℓ : Fin (n + 1),
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.val)
            (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, e ℓ⟫_ℝ) x)),
          TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, e ℓ⟫_ℝ) x)⟫_ℝ =
      principalRadiiSymm 1 K x * principalRadiiSymm k K x -
        ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x := by
  intro e
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.val)ᗮ
  let T : W →ₗ[ℝ] W := tangentialHessian K.innerSupportFun x.val
  let S_k : W →ₗ[ℝ] W := LinearMap.newtonTensor k T
  have hT : T.IsSymmetric :=
    tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero x)
  have hSk : S_k.IsSymmetric := hT.newtonTensor k
  let M : W →ₗ[ℝ] W := T ∘ₗ (S_k ∘ₗ T)
  have hM_sym : M.IsSymmetric := fun u v ↦ by
    change ⟪T (S_k (T u)), v⟫_ℝ = ⟪u, T (S_k (T v))⟫_ℝ
    rw [hT (S_k (T u)) v, hSk (T u) (T v), hT u (S_k (T v))]
  have hrew :
      (∑ ℓ : Fin (n + 1),
          ⟪S_k (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, e ℓ⟫_ℝ) x)),
            TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, e ℓ⟫_ℝ) x)⟫_ℝ) =
        ∑ ℓ : Fin (n + 1),
          ⟪M (W.orthogonalProjectionOnto (e ℓ)), W.orthogonalProjectionOnto (e ℓ)⟫_ℝ :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [sphereTangentEquiv_mgradient_inner_gradient_eq hK (e ℓ) x]
      exact (hT (S_k (T (W.orthogonalProjectionOnto (e ℓ))))
        (W.orthogonalProjectionOnto (e ℓ))).symm
  have hM_eq : M = T ∘ₗ T ∘ₗ S_k := LinearMap.ext fun u ↦
    congrArg T (DFunLike.congr_fun (LinearMap.commute_newtonTensor k T).symm u)
  change (∑ ℓ : Fin (n + 1),
      ⟪S_k (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, e ℓ⟫_ℝ) x)),
        TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.val, e ℓ⟫_ℝ) x)⟫_ℝ) = _
  rw [hrew, sum_orthogonalProjection_trace_of_isSymmetric x hM_sym, hM_eq,
    hT.trace_sq_comp_newtonTensor k, ← principalRadiiSymm_def, ← principalRadiiSymm_def,
    ← principalRadiiSymm_def]

/-- **Lemma 3.1** (`\eqref{s1:key-ineq}`, citing `[IM23a, Lem. 3.2]`):
for any `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`,
$$n \int_{\mathbb{S}^n} \|Dh\|^2\, dV \le
  \int_{\mathbb{S}^n} h (\bar{\Delta} h + n h)\, dV +
  n \frac{\|\int_{\mathbb{S}^n} Dh\, dV\|^2}{\int_{\mathbb{S}^n} dV}.$$ -/
theorem mul_integral_norm_sq_gradient_coneVolume_le {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (n : ℝ) * (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖gradient K.innerSupportFun x.val‖ ^ 2 * coneVolumeDensity K x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.val *
            (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.val) * coneVolumeDensity K x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) +
        (n : ℝ) * ‖∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            coneVolumeDensity K x • gradient K.innerSupportFun x.val
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere‖ ^ 2 /
          coneVolumeTotal K := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero :
        (∫ x : Sph 0, K.innerSupportFun x.val *
            (TauCeti.Manifold.laplaceBeltrami (𝓡 0) (K.innerSupportFun ∘ Subtype.val) x +
              ((0 : ℕ) : ℝ) * K.innerSupportFun x.val) * coneVolumeDensity K x ∂σ) = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hlap := principalRadiiSymm_one_eq_laplaceBeltrami_add hK x
      rw [principalRadiiSymm_of_gt Nat.zero_lt_one] at hlap
      rw [← hlap, mul_zero, zero_mul]
    rw [hzero, Nat.cast_zero, zero_mul, zero_mul, zero_div, add_zero]
  · let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    let g (ℓ : Fin (n + 1)) (x : Sph n) : ℝ := ⟪gradient K.innerSupportFun x.val, e ℓ⟫_ℝ
    let w (x : Sph n) : ℝ := coneVolumeDensity K x
    let V : ℝ := coneVolumeTotal K
    let C : Euc n := ∫ x : Sph n, w x • gradient K.innerSupportFun x.val ∂σ
    have hV_pos : 0 < V := coneVolumeTotal_pos hK h0
    have hcoord (ℓ : Fin (n + 1)) :
        V * ((n : ℝ) * (∫ x : Sph n, g ℓ x ^ 2 * w x ∂σ) -
          ∫ x : Sph n, K.innerSupportFun x.val ^ 2 *
            ⟪LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val)
                (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)),
              TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)⟫_ℝ ∂σ) ≤
          (n : ℝ) * (∫ x : Sph n, g ℓ x * w x ∂σ) ^ 2 := by
      have hwp := ConvexBody.weighted_poincare_sub_le hn hn le_rfl hK
        (contMDiff_two_inner_gradient_innerSupportFun hK3 (e ℓ))
      have hw_eq (x : Sph n) :
          K.innerSupportFun x.val *
            LinearMap.elemSymm n (tangentialHessian K.innerSupportFun x.val) = w x := by
        rw [← principalRadiiSymm_def, ← coneVolumeDensity_eq_mul_principalRadiiSymm_top]
      simpa only [V, coneVolumeTotal_def, w, hw_eq, mul_assoc] using hwp
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      fun (ℓ : Fin (n + 1)) _ ↦ hcoord ℓ
    have hint_w : Integrable (fun x : Sph n ↦ w x • gradient K.innerSupportFun x.val) σ :=
      integrable_of_continuous_toSphere
        ((continuous_coneVolumeDensity hK).smul (continuous_gradient_innerSupportFun_sphere hK))
    have hsum_rhs :
        ∑ ℓ : Fin (n + 1), (n : ℝ) * (∫ x : Sph n, g ℓ x * w x ∂σ) ^ 2 = (n : ℝ) * ‖C‖ ^ 2 := by
      rw [← Finset.mul_sum]; congr 1
      calc ∑ ℓ : Fin (n + 1), (∫ x : Sph n, g ℓ x * w x ∂σ) ^ 2
          = ∑ ℓ : Fin (n + 1), ⟪C, e ℓ⟫_ℝ ^ 2 := Finset.sum_congr rfl fun ℓ _ ↦ by
              congr 1
              rw [real_inner_comm]
              refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
                ((innerSL ℝ (e ℓ)).integral_comp_comm hint_w)
              change g ℓ x * w x = ⟪e ℓ, w x • gradient K.innerSupportFun x.val⟫_ℝ
              dsimp only [g]
              rw [real_inner_smul_right, real_inner_comm]; ring
        _ = ‖C‖ ^ 2 := sum_inner_basisFun_sq C
    have hsum_sq :
        ∑ ℓ : Fin (n + 1), (∫ x : Sph n, g ℓ x ^ 2 * w x ∂σ) =
          ∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 * w x ∂σ := by
      have hint_sq (ℓ : Fin (n + 1)) : Integrable (fun x : Sph n ↦ g ℓ x ^ 2 * w x) σ :=
        integrable_of_continuous_toSphere
          ((((continuous_gradient_innerSupportFun_sphere hK).inner
              (𝕜 := ℝ) continuous_const).pow 2).mul
            (continuous_coneVolumeDensity hK))
      rw [← (integral_finset_sum_real σ Finset.univ fun ℓ _ ↦ hint_sq ℓ).2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Finset.sum_mul, sum_inner_basisFun_sq]
    have hsum_grad :
        ∑ ℓ : Fin (n + 1), (∫ x : Sph n, K.innerSupportFun x.val ^ 2 *
            ⟪LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val)
                (TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)),
              TauCeti.sphereTangentEquiv x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)⟫_ℝ ∂σ) =
          ∫ x : Sph n, K.innerSupportFun x.val *
            (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.val) * w x ∂σ := by
      rw [← (integral_finset_sum_real σ Finset.univ fun ℓ _ ↦
        integrable_of_continuous_toSphere
          (continuous_newtonTensor_mgradient_inner_gradient hK n (e ℓ))).2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, sum_newtonTensor_mgradient_inner_gradient_eq hK n x,
        principalRadiiSymm_of_gt (Nat.lt_succ_self n), mul_zero, sub_zero,
        principalRadiiSymm_one_eq_laplaceBeltrami_add hK x,
        show w x = K.innerSupportFun x.val * principalRadiiSymm n K x from
          coneVolumeDensity_eq_mul_principalRadiiSymm_top K x]
      ring
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_sq, hsum_grad,
      hsum_rhs] at hsum
    have hdiv :
        (n : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.val‖ ^ 2 * w x ∂σ) -
          (∫ x : Sph n, K.innerSupportFun x.val *
            (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x +
              (n : ℝ) * K.innerSupportFun x.val) * w x ∂σ) ≤
          (n : ℝ) * ‖C‖ ^ 2 / V := by
      rw [le_div_iff₀ hV_pos, mul_comm]; exact hsum
    linarith

end Lemma31

end Papers.arxiv_2408_06172
