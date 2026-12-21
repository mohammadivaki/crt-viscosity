# Constant Rank Theorems for Curvature Problems via a Viscosity Approach (Lean 4)

A Lean 4 formalization of:

> **Paul Bryan, Mohammad N. Ivaki, Julian Scheuer**,
> *Constant rank theorems for curvature problems via a viscosity approach*,
> *Calculus of Variations and Partial Differential Equations* **62** (2023), Art. 98,
> DOI [`10.1007/s00526-023-02442-5`](https://doi.org/10.1007/s00526-023-02442-5),
> preprint [`arXiv:2012.03867v2`](https://arxiv.org/abs/2012.03867).

---

## Verification Status

| Metric | Value |
| :--- | :--- |
| **Toolchain** | `leanprover/lean4:v4.37.0` |
| **Mathlib** | `v4.37.0` |
| **Source text** | `arXiv:2012.03867v2` |
| **Lines of Lean 4** | 7,645 (10 library modules) |
| **`sorry` / `admit` count** | **0** |
| **Custom `axiom` count** | **0** |
| **Axioms used** | `[propext, Classical.choice, Quot.sound]` only |

> **AI-Assisted Formalization Notice:** While the Lean 4 kernel mechanically verifies that all proofs are complete (`0 sorry`s) and depend only on standard axioms, human inspection is recommended to audit the faithfulness of the geometric interfaces and theorem statements to the published manuscript.

---

## Theorem & Lemma Index (Paper → Lean 4)

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| Ky Fan minimum principle, Eq. (3.7) | $G_m(\alpha) = \inf_{w_1,\dots,w_m} \sum_{k,l} g^{kl} \alpha(w_k, w_l)$ | `subtrace_le_gram_inv_trace`, `subtrace_eq_sum_sortedBasis` | `CrtViscosity/LinearAlgebra/Subtrace.lean` |
| 1D Gram-matrix viscosity calculus | Second-order Peano Taylor expansion of $G_m(A(s))$ along a curve | `subtrace_viscosity_1d` | `CrtViscosity/LinearAlgebra/GramCalculus.lean` |
| Hopf Viscosity SMP (`[Bardi1999]`) | Strong maximum principle for continuous viscosity supersolutions (Euclidean & manifold) | `viscosity_smp_euclidean`, `viscosity_smp_manifold` | `CrtViscosity/PDE/ViscositySMP.lean`, `CrtViscosity/Geometry/RiemannianFramework.lean` |
| **Lemma 3.1** (`[BCD17, Lem. 5]`) | Viscosity derivatives of $\lambda_1$ (off-diagonal & Hessian) via swap/Givens polarization | `lemma_3_1_bcd` | `CrtViscosity/Geometry/SubtraceViscosity.lean` |
| **Lemma 3.2** (`BCD-extension lemma`) | Viscosity derivatives of the $m$-th subtrace $G_m = \lambda_1 + \dots + \lambda_m$ | `lemma_3_2_subtrace_viscosity` | `CrtViscosity/Geometry/SubtraceViscosity.lean` |
| **Corollary 3.3** (`nabla-alpha`) | Vanishing of $\nabla \alpha$ on $\ker \alpha$ and scalar identity on the $m$-th eigenspace | `corollary_3_3_nabla_alpha` | `CrtViscosity/Geometry/SubtraceViscosity.lean` |
| **Theorem 3.4** (`viscosity`) | Linear differential inequality $F^{ij}\xi_{;ij} \le c(\xi + \|\nabla\xi\|)$ for $G_m$ | `theorem_3_4_viscosity_inequality` | `CrtViscosity/CRT/NonHomogeneousCRT.lean` |
| **Theorem 1.5** (`CRT`) | **Main Non-Homogeneous Constant Rank Theorem** (by induction on $m$) | `theorem_1_5_nonhomogeneous_crt` | `CrtViscosity/CRT/NonHomogeneousCRT.lean` |
| **Assumption 2.1 & Eq. (2.1)** | Andrews' inverse-concavity inequality $\Psi^{ij,kl}\eta_{ij}\eta_{kl} + 2\Psi^{ik}\beta^{jl}\eta_{ij}\eta_{kl} \ge \frac{2}{\Psi}(\Psi^{ij}\eta_{ij})^2$ and power-$k$ extension | `HomogeneousCurvatureFn`, `andrews_inverse_concavity`, `power_inverse_concavity` | `CrtViscosity/Curvature/InverseConcave.lean` |
| **Theorem 1.2** (`[CGM07, Thm. 1.4]`) | **Homogeneous Constant Rank Theorem** ($\Psi(\alpha, g) = f > 0$, $\nabla^2 f^{-1} + \tau f^{-1} g \ge 0$) | `theorem_1_2_homogeneous_crt` | `CrtViscosity/Applications/ConstantRankApps.lean` |
| **Theorem 2.2** (`FRT for p-CM`) | **$L_p$-Christoffel–Minkowski** on $\mathbb{H}^n$ ($p+k-1<0$) & $\mathbb{S}^n$ ($p \ge 1$), plus full rank $r_{\mathbb{S}^n}[s] > 0$ | `theorem_2_2_lp_christoffel_minkowski`, `theorem_2_2_sphere_full_rank` | `CrtViscosity/Applications/ConstantRankApps.lean` |
| **Theorem 1.1** (`[Guan2003a, Thm. 1.2]`) | **Guan–Ma Full Rank Theorem** for $\sigma_k(\nabla^2 s + sg) = \phi$ on $\mathbb{S}^n$ | `theorem_1_1_guan_ma_christoffel_minkowski` | `CrtViscosity/Applications/ConstantRankApps.lean` |
| **Theorem 2.4** (`non-homogeneous-appl`) | **Non-Homogeneous Curvature Problem** $\sum_{k=1}^\ell \psi_k \sigma_k(\alpha) = \phi$ on $\mathbb{S}^n$ + full rank for $r_{\mathbb{S}^n}[s]$ | `theorem_2_4_nonhomogeneous_curvature`, `theorem_2_4_sphere_full_rank` | `CrtViscosity/Applications/ConstantRankApps.lean` |
| **Theorem 2.5** (`thm:hypersurface`) | **Spaceform Hypersurfaces** $\Psi(\kappa) = f(x, s, \nu)$ (Riemannian & Lorentzian, Gauss equation) | `theorem_2_5_spaceform_hypersurface` | `CrtViscosity/Applications/ConstantRankApps.lean` |
| **Corollary 2.6** | **Curvature Measures Type Equations** in $\mathbb{R}^{n+1}$ (strict convexity $h > 0$) | `corollary_2_6_curvature_measures` | `CrtViscosity/Applications/ConstantRankApps.lean` |
| Non-vacuity instances | Concrete instantiations of `RiemannianManifold` ($\mathbb{R}^n$), `CurvatureCone` ($\Gamma_1$), and `HomogeneousCurvatureFn` ($\operatorname{tr}$) | `euclideanRiemannianManifold`, `traceCone`, `traceCurvatureFn` | `CrtViscosity/Geometry/ConcreteInstances.lean` |

---

## Formalization & Translation Notes

### 1. Source Version & Minor Prose Typo
- This formalization follows **`arXiv:2012.03867v2`** (subsequently published as *Calc. Var. PDE* **62** (2023), Art. 98).
- In the proof of **Theorem 3.4** (`arXiv:2012.03867v2`, right after Eq. (3.13)), the prose sentence states *"We have also used $\lambda_j - \lambda_k \ge \lambda_j$"*. Because $\lambda_k \ge 0$, the actual inequality is $0 < \lambda_j - \lambda_k \le \lambda_j$, which gives $-\frac{1}{\lambda_j - \lambda_k} \le -\frac{1}{\lambda_j}$. The displayed inequality in the paper is completely correct, and the Lean proof (`theorem_3_4_viscosity_inequality`) uses the true inequality $0 < \lambda_j - \lambda_k \le \lambda_j$.

### 2. What Is Proved From Scratch vs. Modeled as Interfaces
Because Mathlib `v4.37.0` does not yet provide a library of Riemannian Levi-Civita connections, geodesic normal coordinates, hypersurface Gauss–Weingarten equations, or smooth derivatives of $\sigma_k^{1/k}$ on Garding cones, the formalization cleanly separates:

- **Proved end-to-end from Mathlib primitives (0 `sorry`s, 0 custom axioms):**
  - Ascending eigenvalue sorting, multiplicity cutoffs $D_m$, Ky Fan minimum principle (orthonormal and Gram-inverse forms), orthogonal invariance, Lipschitz continuity of subtraces, and PSD kernel-dimension/rank equivalences.
  - Second-order Peano Taylor calculus (`HasPeano2At`) and the 1D Gram-matrix inverse expansion `G(s)⁻¹ = I - s² V + s⁴ G(s)⁻¹ V²` proving Lemma 3.2.
  - Explicit exponential Hopf barrier construction, Fréchet derivatives, the Euclidean viscosity strong maximum principle, connectedness globalization, and coordinate-chart pullback to manifolds.
  - Swap and 45° Givens polarization deriving Lemma 3.1 (Brendle–Choi–Daskalopoulos Lemma 5) and Corollary 3.3 from Lemma 3.2.
  - Theorem 3.4 (all eigenvalue multiplicity cases, Codazzi commutation, $\varepsilon \to 0^+$ limit of $\Phi$-inverse concavity, and Young's inequality) and the full induction proof of Theorem 1.5.
  - Andrews' inequality Eq. (2.1) from the 2D inverse-convexity ray, power-$k$ inverse concavity, completing-the-square and $L_p$-Christoffel–Minkowski identities, compactness full-rank arguments on $\mathbb{S}^n$, and all applications (Theorems 1.2, 2.2, 1.1, 2.4, 2.5, and Corollary 2.6).
- **Bundled as explicit Lean `structure` interfaces / theorem hypotheses (verified non-vacuous):**
  - `RiemannianManifold` and `LocalRiemannianChart` (smooth coordinate charts, frame matrices $P$, Christoffel symbols $\Gamma$, covariant gradient/Hessian, Riemann tensor symmetries in Gerhardt's sign convention).
  - `SmoothSymTensor` and `IsCodazzi` (second-order Peano expansions along geodesics and the Ricci commutation identity for Codazzi tensors).
  - `PointwiseCurvatureFn` and `HomogeneousCurvatureFn` (smoothness, ellipticity, Euler homogeneity, and 2D inverse-convexity ray of curvature operators such as $\sigma_k^{1/k}$ on $\Gamma_k$).
  - Standard external citations invoked in the paper: the principal-direction derivative bound `[BIS6, p. 15]` in Theorem 2.5, and the existence of an elliptic point on a compact hypersurface in $\mathbb{R}^{n+1}$ in Corollary 2.6.
  - **Non-vacuity:** [`ConcreteInstances.lean`](CrtViscosity/Geometry/ConcreteInstances.lean) instantiates `RiemannianManifold` for Euclidean space $\mathbb{R}^n$, `CurvatureCone` for $\Gamma_1$, and `HomogeneousCurvatureFn` for $\Psi(A) = \operatorname{tr}(A)$ directly from Mathlib without any axioms or `sorry`s.

### 3. Proof Simplification in Theorem 3.4 (Subcase $m \ge 2, \lambda_m > 0$)
In the paper's proof of Theorem 3.4, all subtrace inequalities for $1 \le q \le m$ are summed together. In the Lean formalization, keeping only $q = m$ and $q = m - 1$ already suffices (since $D_{m-1} = m - 1$ when $\lambda_1 = \dots = \lambda_{m-1} = 0 < \lambda_m$, and $m + (m - 1) \le m^2$ for $m \ge 2$), producing the exact same negative quadratic absorption term $-2 \lambda_F \sum_{b < m-1} \sum_{m-1 \le c < D_m} (\alpha_{bc;a})^2 / \xi$ for Young's inequality.

---

## Repository Structure

```
.
├── CrtViscosity.lean                     -- Root import module
├── Verify.lean                           -- Standalone #print axioms verification script
├── formalization.yaml                    -- Machine-readable formalization metadata
├── lakefile.toml                         -- Lake build configuration (Mathlib v4.37.0)
├── lean-toolchain                        -- leanprover/lean4:v4.37.0
└── CrtViscosity/
    ├── LinearAlgebra/
    │   ├── Subtrace.lean                 -- Sorted eigenvalues, D_m, G_m, Ky Fan (orthonormal & Gram-inverse)
    │   └── GramCalculus.lean             -- Peano 2nd-order calculus & 1D Gram-inverse Lemma 3.2
    ├── PDE/
    │   └── ViscositySMP.lean             -- Exponential Hopf barrier & Euclidean viscosity SMP
    ├── Geometry/
    │   ├── RiemannianFramework.lean      -- Orthogonal rotations, LocalRiemannianChart, RiemannianManifold, manifold SMP
    │   ├── SubtraceViscosity.lean        -- Codazzi Ricci commutation, Lemma 3.2, swap/Givens Lemma 3.1, Corollary 3.3
    │   └── ConcreteInstances.lean        -- Non-vacuity instances: ℝ^n, Γ_1, Ψ = tr
    ├── CRT/
    │   └── NonHomogeneousCRT.lean        -- CurvatureCone, PointwiseCurvatureFn, ω_F, Theorem 3.4, Theorem 1.5
    ├── Curvature/
    │   └── InverseConcave.lean           -- Assumption 2.1, Andrews Eq. (2.1), power-k & algebraic identities
    └── Applications/
        └── ConstantRankApps.lean         -- Theorems 1.2, 2.2, 1.1, 2.4, 2.5 & Corollary 2.6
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
