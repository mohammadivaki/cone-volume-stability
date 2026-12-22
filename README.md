# Stability of the Cone-Volume Measure With Near Constant Density (Lean 4)

A Lean 4 formalization (following the Google DeepMind [`formal-papers`](https://github.com/google-deepmind/formal-papers) style and `PaperLib` conventions) of:

> **Yingxiang Hu, Mohammad N. Ivaki**,
> *Stability of the cone-volume measure with near constant density*,
> *International Mathematics Research Notices (IMRN)* **2025**, Issue 6, 1–9,
> DOI [`10.1093/imrn/rnaf062`](https://doi.org/10.1093/imrn/rnaf062),
> preprint [`arXiv:2408.06172v2`](https://arxiv.org/abs/2408.06172).

---

## Verification Status

| Metric | Value |
| :--- | :--- |
| **Toolchain** | `leanprover/lean4:v4.37.0` |
| **Dependencies** | [`PaperLib`](https://github.com/google-deepmind/formal-papers) (`v4.37.0`), [`TauCeti`](https://github.com/TauCetiProject/TauCeti) (`v4.37.0`), `Mathlib` (`v4.37.0`) |
| **Source text** | `arXiv:2408.06172v2` (mathematically identical to *IMRN* 2025(6), 1–9) |
| **Lines of Lean 4** | 5,196 (4 `module`-system library files) |
| **Declarations audited** | 363 (`lake exe axioms --root Papers`, 0 duplicate declarations, 0 megatheorems) |
| **`sorry` / `admit` count** | **0** (`warn.sorry = true`, `warningAsError = true`) |
| **Custom `axiom` count** | **0** |
| **Axioms used** | `[propext, Classical.choice, Quot.sound]` only |

> **AI-Assisted Formalization Notice:** While the Lean 4 kernel mechanically verifies that all proofs are complete (`0 sorry`s) and depend only on standard axioms, human inspection is recommended to audit the faithfulness of the definitions and theorem statements to the published paper.

---

## Theorem & Lemma Index (Paper → Lean 4)

All declarations live in `namespace Papers.arxiv_2408_06172`. Equation numbers refer to the published *IMRN* version.

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| **Introduction Theorem** | Uniqueness for $\mathcal{K} = h$ ($p = 0$): $K = B$ | `eq_closedUnitBall_of_gaussCurvature_eq_innerSupportFun` | `Papers/arxiv_2408_06172/Uniqueness.lean` |
| **Theorem 1.1** | Quantitative $L^2$ stability $\delta_2(\bar{K}, B) \le \gamma \left(\frac{\max(h/\mathcal{K})}{\min(h/\mathcal{K})} - 1\right)^{1/2}$ | `coneVolumeCentroid`, `normalizedBody`, `coneVolumeRatioSpread`, `stabilityConst`, `l2Dist_normalizedBody_unitBall_le`, `theorem_1_1_stability` | `Papers/arxiv_2408_06172/Stability.lean` |
| **Corollary 1.2** (`[7, 8]`) | Local uniqueness for $h/\mathcal{K} = f$ when $\lVert f - 1\rVert_{C^\alpha} \le \varepsilon$ (parameterized by `[CFL22]` PDE bridge) | `CFL22UniquenessFromC0Bound`, `corollary_1_2_log_minkowski_uniqueness` | `Papers/arxiv_2408_06172/DiameterBound.lean` |
| **Section 2** | Support function, principal radii ($\sigma_1 = \bar{\Delta} h + n h$), $\delta_2$, $\delta_H$, $\mathrm{vol}(K) = \frac{1}{n+1}\int dV_K$ | `principalRadiiSymm`, `coneVolumeDensity`, `l2Dist`, `hausdorffSupportDist`, `principalRadiiSymm_one_eq_laplaceBeltrami_add`, `volume_real_eq_div_coneVolumeTotal` | `Papers/arxiv_2408_06172/Background.lean` |
| **Lemma 3.1**, Eq. (3.1) | Weighted gradient spectral inequality $n\int \lVert X\rVert^2 dV \le \int h(\bar{\Delta} h + n h)\,dV + n\frac{\lVert\int X\,dV\rVert^2}{\int dV}$ | `mul_integral_norm_sq_gradient_coneVolume_le` | `Papers/arxiv_2408_06172/Background.lean` |
| **Proposition 3.2** | Shifted-body estimate $n\int \lVert D\tilde{h}\rVert^2 d\theta \le \frac{M}{m}\int \tilde{h}(\bar{\Delta}\tilde{h} + n\tilde{h})\,d\theta$ under $m \le h/\mathcal{K} \le M$ | `mul_integral_norm_sq_gradient_shifted_le` | `Papers/arxiv_2408_06172/Stability.lean` |
| **Proof of Theorem 1.1**, Eqs. (3.2)–(3.4) | Spherical gradient energy, Poincaré variance, spherical-cap reverse bound, and squared $L^2$ bound | `mul_integral_norm_sq_mgradient_shifted_le`, `sphereAvg_shifted_sub_avg_sq_le`, `shifted_innerSupportFun_le_div_capConst_meanWidthHalf`, `sphereAvg_shifted_sq_le`, `l2Dist_normalizedBody_unitBall_sq_le` | `Papers/arxiv_2408_06172/Stability.lean` |
| **Remark 3.3** | Shifted unit ball $B + w$ exact identities and exponent obstruction for every $\beta > 1$ | `coneVolumeCentroid_vadd_unitBall`, `l2Dist_normalizedBody_vadd_unitBall`, `coneVolumeRatioSpread_vadd_unitBall`, `not_forall_l2Dist_le_rpow_of_one_lt` | `Papers/arxiv_2408_06172/Stability.lean` |
| **Lemma 3.4**, Eq. (3.5) | Schneider's $L^2$-to-Hausdorff inequality $\delta_2(K_1, K_2)^2 \ge \alpha_n \mathrm{diam}(K_1 \cup K_2)^{-n} \delta_H(K_1, K_2)^{n+2}$ | `schneiderAlpha`, `schneider_l2Dist_sq_ge` | `Papers/arxiv_2408_06172/DiameterBound.lean` |
| **Proposition 3.5**, Eqs. (3.6)–(3.7) | Uniform $C^0$ upper bound $h \le C(\varepsilon_0, n)$ under $1 - \varepsilon \le h/\mathcal{K} \le 1 + \varepsilon$ | `exists_eps_upper_bound_innerSupportFun` | `Papers/arxiv_2408_06172/DiameterBound.lean` |
| **Theorem 4.1** | Isotropic $L_p$ Minkowski uniqueness for $\mathcal{K} = h^{1-p}$, $p \in (-n - 1, 0]$ (with self-contained `[14, (4.4)]`) | `integral_norm_sq_mgradient_le_of_eq_rpow`, `eq_closedUnitBall_of_gaussCurvature_eq_rpow`, `theorem_4_1_uniqueness`, `closedUnitBall_gaussCurvature_eq_rpow` | `Papers/arxiv_2408_06172/Uniqueness.lean` |
| **Lemma 4.2**, Eq. (4.1) | Isotropy $\int x \otimes x\,dV = \left(\frac{1}{n+1}\int dV\right)\mathrm{Id}$ for $dV = h^p\,d\theta$, $p \ne -(n + 1)$ | `integral_inner_mul_inner_gradient_div_gaussCurvature_eq`, `integral_inner_mul_inner_coneVolume_eq_of_eq_rpow` | `Papers/arxiv_2408_06172/Uniqueness.lean` |
| **Lemma 4.3**, Eqs. (4.2)–(4.4) | Centroid-shift energy identity $\int \lVert\bar{\nabla} h\rVert^2 dV = \int \lVert\bar{\nabla}\tilde{h}\rVert^2 dV + \frac{n(n+1-p)\lVert c\rVert^2}{(n+1)(n+1+p)}\int dV$ | `integral_innerSupportFun_mul_inner_coneVolume_eq_of_eq_rpow`, `integral_norm_sq_mgradient_eq_shifted_add` | `Papers/arxiv_2408_06172/Uniqueness.lean` |
| **Lemma 4.4** | Centro-affine identities $\int \bar{\nabla}\log(h^{n+2}/\mathcal{K})\otimes x\,dV = 0$ and $\int X \otimes \frac{x}{h}\,dV = \left(\frac{1}{n+1}\int dV\right)\mathrm{Id}$ | `integral_inner_mgradient_log_mul_inner_coneVolume_eq_zero`, `integral_inner_mgradient_log_mgradient_height_mul_inner_coneVolume_eq_zero`, `integral_inner_gradient_mul_inner_div_innerSupportFun_coneVolume_eq` | `Papers/arxiv_2408_06172/Uniqueness.lean` |

---

## Formalization & Translation Notes

### 1. Source Text Correspondence
- The formalization targets `arXiv:2408.06172v2`, which is mathematically identical to the published *IMRN* version (`2025(6), 1–9`, DOI `10.1093/imrn/rnaf062`).

### 2. Remark 3.3 Prose Direction Slip (*IMRN* p. 4 / `arXiv:2408.06172v2`)
- The prose in Remark 3.3 states that the shifted-ball example *"shows that the exponent $1/2$ in Theorem 1.1 cannot be replaced by an exponent smaller than one."*
- For $K = B + w$ with $\lVert w\rVert < 1$, both $\delta_2(\bar{K}, B) = \lVert w\rVert / (n + 1)^{3/2}$ and $\frac{\max(h/\mathcal{K})}{\min(h/\mathcal{K})} - 1 = \frac{2\lVert w\rVert}{1 - \lVert w\rVert}$ scale linearly in $\lVert w\rVert$ as $\lVert w\rVert \to 0^+$. Since a **larger** exponent $\beta$ gives a tighter bound $\varepsilon^\beta$ for small $\varepsilon$, the example rules out replacing $1/2$ by any exponent **larger** than $1$ (not smaller than $1$, as $1/2 < 1$ already holds).
- [`Stability.lean`](Papers/arxiv_2408_06172/Stability.lean) proves all exact Remark 3.3 formulas (`coneVolumeCentroid_vadd_unitBall`, `l2Dist_normalizedBody_vadd_unitBall`, `coneVolumeRatioSpread_vadd_unitBall`) together with the corrected obstruction `not_forall_l2Dist_le_rpow_of_one_lt` for all $\beta > 1$ and $\gamma > 0$.

### 3. Exact Pinching Spread Factor in Proposition 3.5 (*IMRN* p. 5)
- Under $1 - \varepsilon \le h/\mathcal{K} \le 1 + \varepsilon$ with $\varepsilon \in (0, \varepsilon_0)$ and $\varepsilon_0 \le 1/2$, the exact relative spread satisfies $\frac{\max(h/\mathcal{K})}{\min(h/\mathcal{K})} - 1 \le \frac{1+\varepsilon}{1-\varepsilon} - 1 = \frac{2\varepsilon}{1-\varepsilon} \le 4\varepsilon_0$, rather than $\varepsilon_0$ as written informally on page 5.
- [`DiameterBound.lean`](Papers/arxiv_2408_06172/DiameterBound.lean) carries the exact factor $4\varepsilon_0$ through Theorem 1.1 and Lemma 3.4, absorbing it into the dimensional constant $\varepsilon_0(n)$.

### 4. Theorem 4.1 Proved Range & Corollary 1.2 External PDE Bridge
- **Theorem 4.1:** The statement cites prior literature for $p \in (-n - 1, 1)$, while Section 4 proves $p \in (-n - 1, 0]$. [`Uniqueness.lean`](Papers/arxiv_2408_06172/Uniqueness.lean) formalizes the complete self-contained proof for $p \in (-n - 1, 0]$, including the $p = 0$ case and a self-contained derivation of `[IM23a, (4.4)]` from Lemma 3.1.
- **Corollary 1.2:** The paper deduces local uniqueness of regular solutions to $h/\mathcal{K} = f$ for $\lVert f - 1\rVert_{C^\alpha} \le \varepsilon$ by combining Proposition 3.5's $C^0$ bound with the Schauder/continuity uniqueness machinery of `[CFL22]`. Rather than introducing a custom axiom, [`DiameterBound.lean`](Papers/arxiv_2408_06172/DiameterBound.lean) packages that cited PDE step as an explicit hypothesis `CFL22UniquenessFromC0Bound` and derives `corollary_1_2_log_minkowski_uniqueness` cleanly from `exists_eps_upper_bound_innerSupportFun`.

---

## Architecture & Repository Structure

The formalization reuses `PaperLib` and `TauCeti` (`v4.37.0`) for finite-dimensional $C^2_+$ convex bodies (`ConvexBody.IsC2Plus`, `ConvexBody.gaussCurvature`), elementary symmetric functions and Newton tensors (`LinearMap.elemSymm`, `LinearMap.newtonTensor`), Minkowski's first inequality and weighted curvature/spherical Poincaré inequalities (`ConvexBody.weighted_poincare_sub_le`, `ConvexBody.poincare_sphere_sub_avg_le`), and spherical Riemannian calculus ($\bar{\Delta}$, $\bar{\nabla}$, Green's identities, polar-coordinate integration).

```text
.
├── LICENSE                               -- Apache-2.0 license for the Lean 4 formalization
├── README.md                             -- Overview, theorem index, and formalization notes
├── Verify.lean                           -- Standalone #print axioms verification script (30 headline theorems)
├── formalization.yaml                    -- Machine-readable formalization metadata (v0.4 schema)
├── lake-manifest.json                    -- Locked dependency versions (PaperLib / TauCeti / Mathlib v4.37.0)
├── lakefile.toml                         -- Lake build & strict linter configuration
├── lean-toolchain                        -- leanprover/lean4:v4.37.0
└── Papers/
    └── arxiv_2408_06172/
        ├── Background.lean               -- 1,473 LOC: Section 1-2 definitions, spherical calculus, volume formula, Lemma 3.1
        ├── Stability.lean                -- 1,132 LOC: Proposition 3.2, Eqs. (3.2)-(3.4), Theorem 1.1, Remark 3.3
        ├── DiameterBound.lean            -- 1,188 LOC: Spherical-cap measure bound, Lemma 3.4, Proposition 3.5, Corollary 1.2
        └── Uniqueness.lean               -- 1,403 LOC: Section 4 centro-affine identities, Lemmas 4.2-4.4, Theorem 4.1, Intro Theorem
```

---

## Building & Auditing Locally

Requires [`elan`](https://github.com/leanprover/elan):

```bash
lake exe cache get
lake build
lake exe axioms --root Papers
lake exe module-system Papers.arxiv_2408_06172.Background \
  Papers.arxiv_2408_06172.Stability \
  Papers.arxiv_2408_06172.DiameterBound \
  Papers.arxiv_2408_06172.Uniqueness
lake exe runLinter --no-build Papers.arxiv_2408_06172.Background \
  Papers.arxiv_2408_06172.Stability \
  Papers.arxiv_2408_06172.DiameterBound \
  Papers.arxiv_2408_06172.Uniqueness
lake env lean Verify.lean
```

Every line printed by `lake env lean Verify.lean` should report only `[propext, Classical.choice, Quot.sound]`.

---

## License & Attribution

- **Formalization code**: Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)).
- **Source paper**: Copyright © 2024–2025 Yingxiang Hu and Mohammad N. Ivaki, Open Access under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
