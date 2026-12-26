# Constant Rank Theorems for Curvature Problems via a Viscosity Approach (Lean 4)

A **fully intrinsic Lean 4** formalization of:

> **Paul Bryan, Mohammad N. Ivaki, Julian Scheuer**,
> *Constant rank theorems for curvature problems via a viscosity approach*,
> *Calculus of Variations and Partial Differential Equations* **62** (2023), Art. 98,
> DOI [`10.1007/s00526-023-02442-5`](https://doi.org/10.1007/s00526-023-02442-5),
> preprint [`arXiv:2012.03867v2`](https://arxiv.org/abs/2012.03867).

Built directly on genuine **Mathlib + TauCeti** smooth Riemannian and pseudo-Riemannian manifolds, Levi-Civita connections, covariant derivatives of bilinear forms, Riemannian Hessians, Riemann curvature tensors, geodesic normal coordinates, elementary symmetric curvature functions $\sigma_k^{1/k}$ on Gårding cones $\Gamma_k$, concrete spaceforms ($\mathbb{S}^n$, $\mathbb{H}^n$), and codimension-1 hypersurfaces in Riemannian/Lorentzian spaceforms and $\mathbb{R}^{n+1}$ (with proved Gauss, Codazzi, and Weingarten equations).

---

## Verification Status

| Metric | Value |
| :--- | :--- |
| **Toolchain** | `leanprover/lean4:v4.37.0` |
| **Dependencies** | `PaperLib` (`v4.37.0`), `TauCeti` (`v4.37.0`), `mathlib` (`v4.37.0`) |
| **Source text** | `arXiv:2012.03867v2` |
| **Lines of Lean 4** | 19,003 (16 library modules + `Verify.lean`) |
| **`sorry` / `admit` count** | **0** |
| **Custom / external `axiom` count** | **0** (zero `megatheorem` axioms) |
| **Axioms used** | `[propext, Classical.choice, Quot.sound]` only (57 declarations verified) |

> **AI-Assisted Formalization Notice:** While the Lean 4 kernel mechanically verifies that all proofs are complete (`0 sorry`s) and depend only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), human inspection is recommended to audit the faithfulness of theorem statements to the published manuscript.

---

## Theorem & Lemma Index (Paper → Lean 4)

### 1. Intrinsic Riemannian, Spaceform & Hypersurface Formalization (Main Layer)

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| Levi-Civita & Normal Coordinates Bridge | Geodesic normal charts, radial parallel transport, $\nabla\alpha$, $\nabla^2\alpha$, Ricci commutation, and Codazzi property of $\nabla^2 s + \tau s g$ ($\tau^2 = 1$) | `tauCetiRiemannianManifold`, `SmoothBilinSection.toSmoothSymTensor`, `IsLeviCivitaCodazzi.toIsCodazzi`, `isLeviCivitaCodazzi_hessianAddMetric` | `CrtViscosity/Geometry/RiemannianBridge.lean` |
| Smooth Curvature Operators & $\sigma_k^{1/k}$ on $\Gamma_k$ | Genuine Fréchet derivatives of $O(n)$-invariant curvature functions; Gårding cones $\Gamma_k$, positive definiteness of Newton matrices, Marcus–Lopes superadditivity, and convexity of $\sigma_k^{-1/k}$ | `SmoothHomogeneousCurvatureFn.toHomogeneousCurvatureFn`, `gardingCone`, `newtonMatrix_posDef_of_strictKAdm`, `marcus_lopes_superadd`, `convexOn_elemSymmMatrix_inv_rpow`, `elemSymmRootCurvatureFn`, `elemSymmHomogeneousCurvatureFn` | `CrtViscosity/Curvature/SmoothCurvature.lean`, `CrtViscosity/Curvature/ElemSymmCurvature.lean` |
| **Lemma 3.2** & **Corollary 3.3** (Intrinsic) | Viscosity derivatives of $G_m$ and vanishing of Levi-Civita $\nabla \alpha$ on $\ker \alpha$ on smooth Riemannian manifolds | `lemma_3_2_subtrace_viscosity_riemannian`, `corollary_3_3_nabla_alpha_riemannian` | `CrtViscosity/CRT/IntrinsicCRT.lean` |
| **Theorem 3.4** (Intrinsic) | Viscosity differential inequality for $G_m(\alpha)$ of a Levi-Civita Codazzi tensor $\alpha$ | `theorem_3_4_viscosity_inequality_riemannian` | `CrtViscosity/CRT/IntrinsicCRT.lean` |
| **Theorem 1.5** (Intrinsic) | **Main Non-Homogeneous Constant Rank Theorem** on smooth Riemannian manifolds | `theorem_1_5_nonhomogeneous_crt_riemannian` | `CrtViscosity/CRT/IntrinsicCRT.lean` |
| **Theorem 1.2** (Intrinsic, `[CGM07, Thm. 1.4]`) | **Homogeneous Constant Rank & Full Rank Theorems** for smooth inverse-concave $\Psi$ and Levi-Civita Codazzi $\alpha$ | `theorem_1_2_homogeneous_crt_riemannian`, `theorem_1_2_full_rank_riemannian` | `CrtViscosity/CRT/IntrinsicCRT.lean` |
| **Theorem 1.1** (Concrete $\mathbb{S}^n$, `[Guan2003a, Thm. 1.2]`) | **Guan–Ma Full Rank Theorem** for $\sigma_k(\nabla^2 s + s g) = \phi$ on `RoundSphere n` | `theorem_1_1_guan_ma_sphere` | `CrtViscosity/Applications/SpaceformApps.lean` |
| **Theorem 2.2** (Concrete $\mathbb{H}^n, \mathbb{S}^n$) | **$L_p$-Christoffel–Minkowski** constant-rank & full-rank theorems on constant-curvature spaceforms, `HyperbolicSpace n`, and `RoundSphere n` | `theorem_2_2_lp_cm_constant_curvature`, `theorem_2_2_lp_cm_hyperbolic`, `theorem_2_2_lp_cm_sphere`, `theorem_2_2_lp_cm_sphere_full_rank` | `CrtViscosity/Applications/SpaceformApps.lean` |
| **Theorem 2.4** (Concrete $\mathbb{S}^n$) | **Non-Homogeneous Curvature Problem** $\sum_{k=1}^\ell \psi_k \sigma_k(\nabla^2 s + s g) = \phi$ on `RoundSphere n` (constant rank & full rank) | `theorem_2_4_nonhomogeneous_sphere`, `theorem_2_4_nonhomogeneous_sphere_full_rank` | `CrtViscosity/Applications/SpaceformApps.lean` |
| Hypersurface Gauss, Codazzi & Weingarten | Proved Codazzi equation, Gauss equation, Euclidean Weingarten formula, coordinate/radius Hessians, and compact elliptic-point existence (`h > 0` at max-radius point) | `isLeviCivitaCodazzi_scalarSFF`, `riemannCurvatureTensor_eq_gauss`, `euclidean_coord_hessian`, `euclidean_weingarten`, `euclidean_exists_posDef_of_compact` | `CrtViscosity/Applications/HypersurfaceApps.lean` |
| **Theorem 2.5** (Concrete Spaceform & $\mathbb{R}^{n+1}$ Hypersurfaces) | Constant rank of the second fundamental form $h$ for $\Psi(h) = f$ in constant-curvature Riemannian/Lorentzian spaceforms and in $\mathbb{R}^{n+1}$ (with `[BIS6, p. 15]` proved directly) | `theorem_2_5_spaceform_hypersurface_riemannian`, `theorem_2_5_euclidean_hypersurface` | `CrtViscosity/Applications/HypersurfaceApps.lean` |
| **Corollary 2.6** (Concrete $\mathbb{R}^{n+1}$ Hypersurfaces) | **Curvature Measures Type Equations** in $\mathbb{R}^{n+1}$: strict convexity ($h > 0$ everywhere) on compact hypersurfaces enclosing the origin | `corollary_2_6_curvature_measures_euclidean` | `CrtViscosity/Applications/HypersurfaceApps.lean` |

### 2. Core Linear Algebra, Viscosity PDE & Coordinate-Chart Engine

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| Ky Fan minimum principle, Eq. (3.7) | $G_m(\alpha) = \inf_{w_1,\dots,w_m} \sum_{k,l} g^{kl} \alpha(w_k, w_l)$ | `subtrace_le_gram_inv_trace`, `subtrace_eq_sum_sortedBasis` | `CrtViscosity/LinearAlgebra/Subtrace.lean` |
| 1D Gram-matrix viscosity calculus | Second-order Peano Taylor expansion of $G_m(A(s))$ along a curve | `subtrace_viscosity_1d` | `CrtViscosity/LinearAlgebra/GramCalculus.lean` |
| Hopf Viscosity SMP (`[Bardi1999]`) | Strong maximum principle for continuous viscosity supersolutions (Euclidean & manifold) | `viscosity_smp_euclidean`, `viscosity_smp_manifold` | `CrtViscosity/PDE/ViscositySMP.lean`, `CrtViscosity/Geometry/RiemannianFramework.lean` |
| **Lemma 3.1** (`[BCD17, Lem. 5]`), **Lemma 3.2**, **Corollary 3.3** | Coordinate-level viscosity derivatives of $\lambda_1$ and $G_m$ via swap/45° Givens polarization | `lemma_3_1_bcd`, `lemma_3_2_subtrace_viscosity`, `corollary_3_3_nabla_alpha` | `CrtViscosity/Geometry/SubtraceViscosity.lean` |
| **Theorem 3.4** & **Theorem 1.5** (Core Engine) | Pointwise curvature core (`PointwiseCurvatureCore`), viscosity differential inequality, and induction on $m$ | `theorem_3_4_viscosity_inequality`, `theorem_1_5_nonhomogeneous_crt` | `CrtViscosity/CRT/NonHomogeneousCRT.lean` |
| **Assumption 2.1 & Eq. (2.1)** | Andrews' inverse-concavity inequality $\Psi^{ij,kl}\eta_{ij}\eta_{kl} + 2\Psi^{ik}\beta^{jl}\eta_{ij}\eta_{kl} \ge \frac{2}{\Psi}(\Psi^{ij}\eta_{ij})^2$ and power-$k$ extension | `HomogeneousCurvatureFn`, `andrews_inverse_concavity`, `power_inverse_concavity` | `CrtViscosity/Curvature/InverseConcave.lean` |
| Coordinate-Level Applications & Non-Vacuity Instances | Abstract coordinate versions of Theorems 1.1, 1.2, 2.2, 2.4, 2.5, Corollary 2.6, plus concrete $\mathbb{R}^n, \Gamma_1, \mathrm{tr}$ instances | `theorem_1_2_homogeneous_crt`, `theorem_2_2_lp_christoffel_minkowski`, `theorem_1_1_guan_ma_christoffel_minkowski`, `theorem_2_4_nonhomogeneous_curvature`, `theorem_2_5_spaceform_hypersurface`, `corollary_2_6_curvature_measures`, `euclideanRiemannianManifold`, `traceCone`, `traceCurvatureFn` | `CrtViscosity/Applications/ConstantRankApps.lean`, `CrtViscosity/Geometry/ConcreteInstances.lean` |

---

## Formalization & Translation Notes

### 1. Fully Intrinsic Differential Geometry & Curvature Theory (Zero Postulated Bridges)
Every previously abstract geometric or analytic interface is now instantiated and proved directly from Mathlib and TauCeti primitives with **0 `sorry`s** and **0 custom or `megatheorem` axioms**:

- **Riemannian Geometry & Levi-Civita Connection (`RiemannianBridge.lean`)**: Smooth Riemannian manifolds (`IsManifold I ∞ M`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`), the genuine Levi-Civita connection (`leviCivitaConnection I M`), geodesic normal coordinates and radial parallel frames, covariant derivatives $\nabla \alpha$ and $\nabla^2 \alpha$, Ricci commutation, and the Codazzi identity for $\nabla^2 s + \tau s g$ on constant-curvature spaceforms ($\tau^2 = 1$).
- **Smooth Curvature Functions & $\sigma_k^{1/k}$ on $\Gamma_k$ (`SmoothCurvature.lean`, `ElemSymmCurvature.lean`)**: Smoothness ($C^\infty$) of $\sigma_k$, genuine Fréchet derivatives matching the Newton transformation matrices $T_{k-1}$, positive definiteness of $T_{k-1}$ on the Gårding cone $\Gamma_k$, Marcus–Lopes superadditivity, convexity of $\sigma_k^{-1/k}$ on $\Gamma_k$, and full verification of Assumption 2.1 (Andrews' inverse-concavity inequality Eq. (2.1)).
- **Concrete Spaceforms (`SpaceformApps.lean`)**: Instantiated directly on TauCeti's `RoundSphere n` ($\mathbb{S}^n$, constant curvature $+1$) and `HyperbolicSpace n` ($\mathbb{H}^n$, constant curvature $-1$), with compactness full-rank existence proved via the global minimum of $s$ on $\mathbb{S}^n$.
- **Concrete Hypersurfaces (`HypersurfaceApps.lean`)**: Genuine pseudo-isometric immersions into constant-curvature Riemannian/Lorentzian spaceforms and Euclidean space $\mathbb{R}^{n+1}$:
  - Codazzi equation (`isLeviCivitaCodazzi_scalarSFF`) and Gauss equation (`riemannCurvatureTensor_eq_gauss`) proved directly from TauCeti's pullback connection and normal/tangential curvature decomposition.
  - Euclidean Weingarten formula (`euclidean_weingarten`), coordinate Hessian (`euclidean_coord_hessian`), and half-radius-squared Hessian (`euclidean_half_norm_sq_hessian`) proved directly.
  - The principal-direction derivative inequality `[BIS6, p. 15]` in Theorem 2.5 is **proved** directly in `theorem_2_5_euclidean_hypersurface` from geodesic second derivatives of $f_M^{-1} = G \circ \Phi$ (for general curved/Lorentzian ambient spaceforms with $\tau_N \neq 0$, `theorem_2_5_spaceform_hypersurface_riemannian` proves Codazzi and Gauss from scratch and takes the ambient principal-direction inequality on $f_M$ as a hypothesis).
  - Existence of an elliptic point ($h > 0$) on a compact hypersurface enclosing the origin in Corollary 2.6 is **proved** directly in `euclidean_exists_posDef_of_compact` by maximizing $\frac{1}{2}\lVert f(x)\rVert^2$.

### 2. Source Version, Regularity & Minor Prose Typo
- This formalization follows **`arXiv:2012.03867v2`** (subsequently published as *Calc. Var. PDE* **62** (2023), Art. 98).
- All intrinsic manifold theorems are stated for $C^\infty$ smooth manifolds, tensors, and functions (matching `TauCeti`'s geodesic normal-coordinate API); in `theorem_1_1_guan_ma_sphere` and `theorem_2_2_lp_cm_sphere_full_rank`, $s > 0$ is taken explicitly.
- In the proof of **Theorem 3.4** (`arXiv:2012.03867v2`, right after Eq. (3.13)), the prose sentence states *"We have also used $\lambda_j - \lambda_k \ge \lambda_j$"*. Because $\lambda_k \ge 0$, the actual inequality is $0 < \lambda_j - \lambda_k \le \lambda_j$, which gives $-\frac{1}{\lambda_j - \lambda_k} \le -\frac{1}{\lambda_j}$. The displayed inequality in the paper is completely correct, and the Lean proof uses the true inequality $0 < \lambda_j - \lambda_k \le \lambda_j$.

### 3. Proof Simplification in Theorem 3.4 (Subcase $m \ge 2, \lambda_m > 0$)
In the paper's proof of Theorem 3.4, all subtrace inequalities for $1 \le q \le m$ are summed together. In the Lean formalization, keeping only $q = m$ and $q = m - 1$ already suffices (since $D_{m-1} = m - 1$ when $\lambda_1 = \dots = \lambda_{m-1} = 0 < \lambda_m$, and $m + (m - 1) \le m^2$ for $m \ge 2$), producing the exact same negative quadratic absorption term $-2 \lambda_F \sum_{b < m-1} \sum_{m-1 \le c < D_m} (\alpha_{bc;a})^2 / \xi$ for Young's inequality.

---

## Repository Structure

```
.
├── CrtViscosity.lean                       -- Root import module
├── Verify.lean                             -- Standalone #print axioms verification script (57 declarations)
├── formalization.yaml                      -- Machine-readable formalization metadata
├── lakefile.toml                           -- Lake build configuration (PaperLib / TauCeti / Mathlib v4.37.0)
├── lean-toolchain                          -- leanprover/lean4:v4.37.0
└── CrtViscosity/
    ├── LinearAlgebra/
    │   ├── Subtrace.lean                   -- Sorted eigenvalues, D_m, G_m, Ky Fan (orthonormal & Gram-inverse)
    │   └── GramCalculus.lean               -- Peano 2nd-order calculus & 1D Gram-inverse Lemma 3.2
    ├── PDE/
    │   └── ViscositySMP.lean               -- Exponential Hopf barrier & Euclidean viscosity SMP
    ├── Geometry/
    │   ├── RiemannianFramework.lean        -- Orthogonal rotations, LocalRiemannianChart, RiemannianManifold, manifold SMP
    │   ├── SubtraceViscosity.lean          -- Codazzi Ricci commutation, Lemma 3.2, swap/Givens Lemma 3.1, Corollary 3.3
    │   ├── ConcreteInstances.lean          -- Concrete instances: ℝ^n, Γ_1, Ψ = tr
    │   └── RiemannianBridge.lean           -- TauCeti Levi-Civita, normal coordinates, parallel transport, ∇^2 s + τ s g Codazzi
    ├── Curvature/
    │   ├── InverseConcave.lean             -- Assumption 2.1, Andrews Eq. (2.1), power-k & algebraic identities
    │   ├── SmoothCurvature.lean            -- Smooth O(n)-invariant curvature functions via Fréchet derivatives
    │   └── ElemSymmCurvature.lean          -- Gårding cones Γ_k, Newton matrices, Marcus–Lopes, convexity of σ_k^{-1/k}
    ├── CRT/
    │   ├── NonHomogeneousCRT.lean          -- CurvatureCone, PointwiseCurvatureCore, ω_F, Theorem 3.4, Theorem 1.5
    │   └── IntrinsicCRT.lean               -- Intrinsic Levi-Civita Lemma 3.2, Cor. 3.3, Thm. 3.4, Thm. 1.5, Thm. 1.2
    └── Applications/
        ├── ConstantRankApps.lean           -- Core coordinate-level Theorems 1.2, 2.2, 1.1, 2.4, 2.5 & Corollary 2.6
        ├── SpaceformApps.lean              -- Concrete RoundSphere n & HyperbolicSpace n Theorems 1.1, 2.2 & 2.4
        └── HypersurfaceApps.lean           -- Proved Gauss/Codazzi/Weingarten, Theorem 2.5 (spaceform & ℝ^{n+1}) & Corollary 2.6
```

---

## Building & Auditing Locally

Requires [`elan`](https://github.com/leanprover/elan):

```bash
lake update
lake build CrtViscosity
lake env lean Verify.lean
```

Every line printed by `lake env lean Verify.lean` should report only `[propext, Classical.choice, Quot.sound]`.
