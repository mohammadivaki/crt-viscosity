# Formalization of `arXiv:2012.03867v2`

> **Version formalized** · [arXiv:2012.03867v2](https://arxiv.org/abs/2012.03867v2) (14 December 2020). The theorem numbers, equation numbers and corrections refer to that preprint.

Lean 4 (`v4.37.0`) formalization of *Constant rank theorems for curvature problems via a viscosity approach* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Constant rank theorems for curvature problems via a viscosity approach*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · [arXiv:2012.03867v2](https://arxiv.org/abs/2012.03867v2) · *Calculus of Variations and Partial Differential Equations* **62** (2023), article 98 · [DOI 10.1007/s00526-023-02442-5](https://doi.org/10.1007/s00526-023-02442-5)
- **Copyright of the journal article** · © 2023 Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.
- **Source paper license** · The [journal article](https://link.springer.com/article/10.1007/s00526-023-02442-5) is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The preprint carries the [arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).
- **Disclaimer of warranties** · [Section 5 of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5) applies to the material distributed under that license.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The [formalization notes](#formalization-notes) explain where the Lean statements or proofs differ from the source.
- **Formalization license** · The repository specifies no separate license for the Lean code.

## Architecture

[CrtViscosity.lean](CrtViscosity.lean) imports the project. The statements and proofs use smooth Riemannian manifolds, the Levi-Civita connection and the pullback connection in TauCeti. The [project metadata](formalization.yaml) identifies the source version and lists the Lean declarations.

| Directory | Contents |
| --- | --- |
| [LinearAlgebra](CrtViscosity/LinearAlgebra) | The subtrace and differentiation of Gram matrices |
| [PDE](CrtViscosity/PDE) | Strong maximum principle for viscosity supersolutions |
| [Geometry](CrtViscosity/Geometry) | Normal coordinates, parallel frames, Ricci commutation and the Codazzi identity |
| [Curvature](CrtViscosity/Curvature) | Fréchet derivatives of curvature functions, Newton transformations and inverse concavity |
| [CRT](CrtViscosity/CRT) | The viscosity inequality and the induction on the dimension of the kernel |
| [Applications](CrtViscosity/Applications) | The round sphere, hyperbolic space and hypersurfaces in spaces of constant curvature |

## Source Correspondence

### Intrinsic results and applications

| Paper | Statement | Lean declarations | Module |
| :--- | :--- | :--- | :--- |
| Levi-Civita connection and normal coordinates | Geodesic normal charts, radial parallel transport, $\nabla\alpha$, $\nabla^2\alpha$, Ricci commutation, and Codazzi property of $\nabla^2 s + \tau s g$ ($\tau^2 = 1$) | `tauCetiRiemannianManifold`, `SmoothBilinSection.toSmoothSymTensor`, `IsLeviCivitaCodazzi.toIsCodazzi`, `isLeviCivitaCodazzi_hessianAddMetric` | [RiemannianBridge](CrtViscosity/Geometry/RiemannianBridge.lean) |
| Smooth Curvature Operators & $\sigma_k^{1/k}$ on $\Gamma_k$ | Fréchet derivatives of $O(n)$-invariant curvature functions, Gårding cones $\Gamma_k$, positive definiteness of Newton matrices, Marcus–Lopes superadditivity, and inverse-concavity ($B \mapsto \sigma_k(B^{-1})^{1/k}$ convex on $\lbrace B > 0\rbrace$) | `SmoothHomogeneousCurvatureFn.toHomogeneousCurvatureFn`, `gardingCone`, `newtonMatrix_posDef_of_strictKAdm`, `marcus_lopes_superadd`, `convexOn_elemSymmMatrix_inv_rpow`, `elemSymmRootCurvatureFn`, `elemSymmHomogeneousCurvatureFn` | [SmoothCurvature](CrtViscosity/Curvature/SmoothCurvature.lean), [ElemSymmCurvature](CrtViscosity/Curvature/ElemSymmCurvature.lean) |
| **Lemma 3.2** & **Corollary 3.3** (Intrinsic) | Viscosity derivatives of $G_m$ and vanishing of Levi-Civita $\nabla \alpha$ on $\ker \alpha$ on smooth Riemannian manifolds | `lemma_3_2_subtrace_viscosity_riemannian`, `corollary_3_3_nabla_alpha_riemannian` | [IntrinsicCRT](CrtViscosity/CRT/IntrinsicCRT.lean) |
| **Theorem 3.4** (Intrinsic) | Viscosity differential inequality for $G_m(\alpha)$ of a Levi-Civita Codazzi tensor $\alpha$ | `theorem_3_4_viscosity_inequality_riemannian` | [IntrinsicCRT](CrtViscosity/CRT/IntrinsicCRT.lean) |
| **Theorem 1.6** (Intrinsic) | **Main Non-Homogeneous Constant Rank Theorem** on smooth Riemannian manifolds | `theorem_1_5_nonhomogeneous_crt_riemannian` | [IntrinsicCRT](CrtViscosity/CRT/IntrinsicCRT.lean) |
| **Theorem 1.2** (Intrinsic, `[CGM07, Thm. 1.4]`) | **Homogeneous Constant Rank & Full Rank Theorems** for smooth inverse-concave $\Psi$ and Levi-Civita Codazzi $\alpha$ | `theorem_1_2_homogeneous_crt_riemannian`, `theorem_1_2_full_rank_riemannian` | [IntrinsicCRT](CrtViscosity/CRT/IntrinsicCRT.lean) |
| **Theorem 1.1** (Concrete $\mathbb{S}^n$, `[Guan2003a, Thm. 1.2]`) | **Guan–Ma Full Rank Theorem** for $\sigma_k(\nabla^2 s + s g) = \phi$ on `RoundSphere n` | `theorem_1_1_guan_ma_sphere` | [SpaceformApps](CrtViscosity/Applications/SpaceformApps.lean) |
| **Theorem 2.2** (Concrete $\mathbb{H}^n, \mathbb{S}^n$) | **$L_p$-Christoffel–Minkowski** constant-rank & full-rank theorems on constant-curvature spaceforms, `HyperbolicSpace n`, and `RoundSphere n` | `theorem_2_2_lp_cm_constant_curvature`, `theorem_2_2_lp_cm_hyperbolic`, `theorem_2_2_lp_cm_sphere`, `theorem_2_2_lp_cm_sphere_full_rank` | [SpaceformApps](CrtViscosity/Applications/SpaceformApps.lean) |
| **Theorem 2.4** (Concrete $\mathbb{S}^n$) | **Non-Homogeneous Curvature Problem** $\sum_{k=1}^\ell \psi_k \sigma_k(\nabla^2 s + s g) = \phi$ on `RoundSphere n` (constant rank & full rank) | `theorem_2_4_nonhomogeneous_sphere`, `theorem_2_4_nonhomogeneous_sphere_full_rank` | [SpaceformApps](CrtViscosity/Applications/SpaceformApps.lean) |
| Hypersurface Gauss, Codazzi & Weingarten | Proved Codazzi equation, Gauss equation, Euclidean Weingarten formula, coordinate/radius Hessians, and compact elliptic-point existence (`h > 0` at max-radius point) | `isLeviCivitaCodazzi_scalarSFF`, `riemannCurvatureTensor_eq_gauss`, `euclidean_coord_hessian`, `euclidean_weingarten`, `euclidean_exists_posDef_of_compact` | [HypersurfaceApps](CrtViscosity/Applications/HypersurfaceApps.lean) |
| **Theorem 2.5** (Concrete Spaceform & $\mathbb{R}^{n+1}$ Hypersurfaces) | Constant rank of the second fundamental form $h$ for $\Psi(h) = f$ in constant-curvature Riemannian/Lorentzian spaceforms and in $\mathbb{R}^{n+1}$ (with the principal-direction inequality proved in the Euclidean case) | `theorem_2_5_spaceform_hypersurface_riemannian`, `theorem_2_5_euclidean_hypersurface` | [HypersurfaceApps](CrtViscosity/Applications/HypersurfaceApps.lean) |
| **Corollary 2.6** (Concrete $\mathbb{R}^{n+1}$ Hypersurfaces) | **Curvature Measures Type Equations** in $\mathbb{R}^{n+1}$: strict convexity ($h > 0$ everywhere) on compact hypersurfaces enclosing the origin | `corollary_2_6_curvature_measures_euclidean` | [HypersurfaceApps](CrtViscosity/Applications/HypersurfaceApps.lean) |

### Linear algebra and the viscosity argument

| Paper | Statement | Lean declarations | Module |
| :--- | :--- | :--- | :--- |
| Ky Fan’s principle, [p. 13](https://arxiv.org/pdf/2012.03867v2#page=13) | $G_m(\alpha) = \inf_{w_1,\dots,w_m} \sum_{k,l} g^{kl} \alpha(w_k, w_l)$ | `subtrace_le_gram_inv_trace`, `subtrace_eq_sum_sortedBasis` | [Subtrace](CrtViscosity/LinearAlgebra/Subtrace.lean) |
| 1D Gram-matrix viscosity calculus | Second-order Peano Taylor expansion of $G_m(A(s))$ along a curve | `subtrace_viscosity_1d` | [GramCalculus](CrtViscosity/LinearAlgebra/GramCalculus.lean) |
| Hopf Viscosity SMP (`[Bardi1999]`) | Strong maximum principle for continuous viscosity supersolutions (Euclidean & manifold) | `viscosity_smp_euclidean`, `viscosity_smp_manifold` | [ViscositySMP](CrtViscosity/PDE/ViscositySMP.lean), [RiemannianFramework](CrtViscosity/Geometry/RiemannianFramework.lean) |
| **Lemma 3.1** (`[BCD17, Lem. 5]`), **Lemma 3.2**, **Corollary 3.3** | Coordinate-level viscosity derivatives of $\lambda_1$ and $G_m$ via swap/45° Givens polarization | `lemma_3_1_bcd`, `lemma_3_2_subtrace_viscosity`, `corollary_3_3_nabla_alpha` | [SubtraceViscosity](CrtViscosity/Geometry/SubtraceViscosity.lean) |
| **Theorem 3.4** & **Theorem 1.6** (coordinate proof) | Pointwise curvature core (`PointwiseCurvatureCore`), viscosity differential inequality, and induction on $m$ | `theorem_3_4_viscosity_inequality`, `theorem_1_5_nonhomogeneous_crt` | [NonHomogeneousCRT](CrtViscosity/CRT/NonHomogeneousCRT.lean) |
| **Assumption 2.1 & Eq. (2.1)** | Andrews' inverse-concavity inequality $\Psi^{ij,kl}\eta_{ij}\eta_{kl} + 2\Psi^{ik}\beta^{jl}\eta_{ij}\eta_{kl} \ge \frac{2}{\Psi}(\Psi^{ij}\eta_{ij})^2$ and its extension to powers of degree $k$ | `HomogeneousCurvatureFn`, `andrews_inverse_concavity`, `power_inverse_concavity` | [InverseConcave](CrtViscosity/Curvature/InverseConcave.lean) |
| Applications in coordinates and examples | Abstract coordinate versions of Theorems 1.1, 1.2, 2.2, 2.4, 2.5, Corollary 2.6, plus concrete $\mathbb{R}^n, \Gamma_1, \mathrm{tr}$ instances | `theorem_1_2_homogeneous_crt`, `theorem_2_2_lp_christoffel_minkowski`, `theorem_1_1_guan_ma_christoffel_minkowski`, `theorem_2_4_nonhomogeneous_curvature`, `theorem_2_5_spaceform_hypersurface`, `corollary_2_6_curvature_measures`, `euclideanRiemannianManifold`, `traceCone`, `traceCurvatureFn` | [ConstantRankApps](CrtViscosity/Applications/ConstantRankApps.lean), [ConcreteInstances](CrtViscosity/Geometry/ConcreteInstances.lean) |

## Formalization Notes

### 1. Numbering and hypotheses

The nonhomogeneous constant rank theorem is [Theorem 1.6 on p. 5 of arXiv v2](https://arxiv.org/pdf/2012.03867v2#page=5). It is also Theorem 1.6 in the journal article. Remark 1.5 precedes it. The Lean names `theorem_1_5_nonhomogeneous_crt` and `theorem_1_5_nonhomogeneous_crt_riemannian` retain the earlier numbering used in this repository.

The manifold statements use smooth metrics, tensors and functions. The spherical results `theorem_1_1_guan_ma_sphere` and `theorem_2_2_lp_cm_sphere_full_rank` assume $s>0$ explicitly. On the compact round sphere the minimum of $s$ gives a point of full rank.

### 2. The eigenvalue difference in Theorem 3.4

The proof on [p. 17 of arXiv v2](https://arxiv.org/pdf/2012.03867v2#page=17) states $\lambda_j-\lambda_k\geq\lambda_j$ in the sentence following the long estimate. In this sum $\lambda_j>\lambda_k\geq 0$, so the correct comparison is

$$
0<\lambda_j-\lambda_k\leq\lambda_j,\qquad
-\frac{1}{\lambda_j-\lambda_k}\leq-\frac{1}{\lambda_j}.
$$

The displayed estimate in the paper has the correct sign. The Lean proof uses the latter inequality.

### 3. The subtrace argument in Theorem 3.4

For $m\geq 2$ and $\lambda_m>0$, the paper adds the subtrace inequalities for $1\leq q\leq m$. The Lean proof uses the terms $q=m-1$ and $q=m$. Indeed, $\lambda_1=\cdots=\lambda_{m-1}=0<\lambda_m$ gives $D_{m-1}=m-1$, and $m+(m-1)\leq m^2$. These terms yield the negative quadratic term needed in Young’s inequality.

### 4. Theorem 2.5 and Corollary 2.6

[HypersurfaceApps](CrtViscosity/Applications/HypersurfaceApps.lean) derives the Gauss and Codazzi equations for the immersion. In Euclidean space it also proves the Weingarten formula and the Hessian identities for coordinates and half the squared distance to the origin.

For Theorem 2.5, `theorem_2_5_euclidean_hypersurface` derives the principal-direction inequality cited on [p. 11](https://arxiv.org/pdf/2012.03867v2#page=11) by differentiating $f_M^{-1}=G\circ\Phi$ along geodesics. In the general space form statement `theorem_2_5_spaceform_hypersurface_riemannian` this inequality is a hypothesis. For Corollary 2.6, `euclidean_exists_posDef_of_compact` obtains an elliptic point by maximizing $\lVert f(x)\rVert^2/2$.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```bash
lake exe cache get
lake build CrtViscosity
lake env lean Verify.lean
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean, mathlib, PaperLib and TauCeti. The 16 library modules and [Verify.lean](Verify.lean) contain 19,003 lines of Lean. The audit lists 57 declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, `admit` or custom axioms.
