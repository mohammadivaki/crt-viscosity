# Formalization of `arXiv:2012.03867v2`

> **Version formalized** · [arXiv:2012.03867v2](https://arxiv.org/abs/2012.03867v2) (14 December 2020). Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Constant rank theorems for curvature problems via a viscosity approach* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Constant rank theorems for curvature problems via a viscosity approach*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · [arXiv:2012.03867v2](https://arxiv.org/abs/2012.03867v2) · *Calculus of Variations and Partial Differential Equations* **62** (2023), article 98 · [DOI 10.1007/s00526-023-02442-5](https://doi.org/10.1007/s00526-023-02442-5)
- **Copyright** · © 2023 Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.
- **Source paper license** · The [journal article](https://link.springer.com/article/10.1007/s00526-023-02442-5) is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The preprint carries the [arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).
- **Disclaimer of warranties** · [Section 5 of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5) applies to the material distributed under that license.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The [formalization notes](#formalization-notes) record a correction on p. 17 of the preprint.
- **Formalization license** · The repository specifies no separate license for the Lean code.

## Architecture

[CrtViscosity.lean](CrtViscosity.lean) imports the project. The statements and proofs use smooth Riemannian manifolds, the Levi-Civita connection and the pullback connection in TauCeti. The [project metadata](formalization.yaml) specifies the source version and lists the Lean declarations.

- [**LinearAlgebra**](CrtViscosity/LinearAlgebra) · The subtrace and differentiation of Gram matrices.
- [**PDE**](CrtViscosity/PDE) · Strong maximum principle for viscosity supersolutions.
- [**Geometry**](CrtViscosity/Geometry) · Normal coordinates, parallel frames, Ricci commutation and the Codazzi identity.
- [**Curvature**](CrtViscosity/Curvature) · Fréchet derivatives of curvature functions, Newton transformations and inverse concavity.
- [**CRT**](CrtViscosity/CRT) · The viscosity inequality and the induction on the dimension of the kernel.
- [**Applications**](CrtViscosity/Applications) · The round sphere, hyperbolic space and hypersurfaces in spaces of constant curvature.

## Source Correspondence

<details>
<summary>Main declarations and hypotheses</summary>

- [Theorem 1.1](CrtViscosity/Applications/SpaceformApps.lean) · Guan–Ma’s full rank theorem (`[Guan2003a, Thm. 1.2]`) for $\sigma_k(\nabla^2 s+s g)=\phi$ on `RoundSphere n`. `theorem_1_1_guan_ma_sphere`. Following [p. 2](https://arxiv.org/pdf/2012.03867v2#page=2), we [commute covariant derivatives](CrtViscosity/CRT/GuanMa.lean) and test the smallest eigenvalue $\lambda_1$ from below. We use inverse concavity on the orthogonal complement of the first eigenspace and Lemma 3.1 to estimate the terms in $\Lambda$. The strong maximum principle applies to $\lambda_1$. At a minimum of $s$ we have $\lambda_1\gt 0$.
- [Theorem 1.2](CrtViscosity/CRT/IntrinsicCRT.lean) · The homogeneous constant rank and full rank theorems (`[CGM07, Thm. 1.4]`) for smooth inverse-concave $\Psi$ and Codazzi tensors $\alpha$. `theorem_1_2_homogeneous_crt_riemannian`, `theorem_1_2_full_rank_riemannian`.
- [Theorem 1.6](CrtViscosity/CRT/SmoothCRT.lean) · The nonhomogeneous constant rank theorem for a smooth pointwise curvature function. `theorem_1_6_nonhomogeneous_crt_riemannian`.

  We use the [matrix formulation](CrtViscosity/CRT/SmoothOperator.lean) of Definition 1.3. For $\Phi$ we use continuity of its squared norm and continuity of its components in the matrix variable at each fixed point. We prove [local uniform ellipticity and the coefficient bounds](CrtViscosity/CRT/SmoothLocal.lean) in an orthonormal frame. Differentiating $F(\alpha^\sharp,x)=0$ twice along a geodesic in a parallel frame yields the [identity on p. 17](CrtViscosity/CRT/SmoothPDE.lean). The lower bound on $\omega_F$ is an assumption of [Theorem 1.6](https://arxiv.org/pdf/2012.03867v2#page=5).

  The manifold statements use smooth metrics, tensors and functions. The spherical results `theorem_1_1_guan_ma_sphere` and `theorem_2_2_lp_cm_sphere_full_rank` assume $s\gt 0$ explicitly. On the compact round sphere the minimum of $s$ is a point of full rank.

</details>

<details>
<summary>§2 · Curvature problems and hypersurfaces</summary>

- [Assumption 2.1 and (2.1)](CrtViscosity/Curvature/InverseConcave.lean) · Andrews’ inverse-concavity inequality and its extension to powers of degree $k$. With $a=\Psi^{ij}\eta_{ij}$ and $b=\Psi^{ik}\beta^{jl}\eta_{ij}\eta_{kl}$, (2.1) becomes

  <div align="center">

  $\displaystyle \Psi^{ij,kl}\eta_{ij}\eta_{kl}+2b\geq \frac{2a^2}{\Psi}.$

  </div>

  `HomogeneousCurvatureFn`, `andrews_inverse_concavity`, `power_inverse_concavity`.
- [Theorem 2.2](CrtViscosity/Applications/SpaceformApps.lean) · Constant rank and full rank for the $L_p$-Christoffel–Minkowski problem in space forms, including `HyperbolicSpace n` and `RoundSphere n`. `theorem_2_2_lp_cm_constant_curvature`, `theorem_2_2_lp_cm_hyperbolic`, `theorem_2_2_lp_cm_sphere`, `theorem_2_2_lp_cm_sphere_full_rank`.
- [Theorem 2.4](CrtViscosity/Applications/SpaceformApps.lean) · Constant rank and full rank for

  <div align="center">

  $\displaystyle \sum_{k=1}^\ell \psi_k\sigma_k(\nabla^2 s+s g)=\phi$

  </div>

  on `RoundSphere n`. `theorem_2_4_nonhomogeneous_sphere`, `theorem_2_4_nonhomogeneous_sphere_full_rank`.
- [Hypersurface identities](CrtViscosity/Applications/HypersurfaceApps.lean) · Gauss and Codazzi equations, the Euclidean Weingarten formula, the Hessians of the coordinate functions and half the squared distance, and an elliptic point at a maximum of the radius on a compact hypersurface. `isLeviCivitaCodazzi_scalarSFF`, `riemannCurvatureTensor_eq_gauss`, `euclidean_coord_hessian`, `euclidean_weingarten`, `euclidean_exists_posDef_of_compact`.
- **Theorem 2.5** · Constant rank of the second fundamental form for $\Psi(h)=f(x,s,\nu)$ in [Euclidean space](CrtViscosity/Applications/EuclideanAmbient.lean) and in [the spherical, hyperbolic and de Sitter models](CrtViscosity/Applications/SpaceformCRT.lean). `theorem_2_5_euclidean_ambient`, `theorem_2_5_quadric_hypersurface`.

  In $\bar D^2_{xx} f^{-1}$ we hold $s$ and $\nu$ fixed. We prove the [estimate used on p. 11](CrtViscosity/Applications/SpaceformEstimate.lean) by differentiating $f(x,s(x),\nu(x))^{-1}$ along a geodesic. By the Weingarten and Codazzi equations, the additional terms are bounded in absolute value by $C(\kappa_m+|\nabla h_{mm}|)$. We then use the [Gauss equation](CrtViscosity/Applications/HypersurfaceApps.lean).

  We use a smooth ambient representative of $f$ near each $(x,s,\nu)$. In Euclidean space $s=\langle x,\nu\rangle$. On the [unit quadrics](CrtViscosity/Applications/QuadricHeight.lean), $s$ is a fixed linear functional of the dual point.
- [Corollary 2.6](CrtViscosity/Applications/HypersurfaceApps.lean) · Strict convexity of compact hypersurfaces enclosing the origin in $\mathbb{R}^{n+1}$ for equations of curvature measure type. `corollary_2_6_curvature_measures_euclidean`.

  Maximizing $|x|^2/2$ yields an elliptic point.

</details>

<details>
<summary>§3 · The viscosity argument</summary>

- [Ky Fan’s principle](CrtViscosity/LinearAlgebra/Subtrace.lean) · For each independent family $w_1,\ldots,w_m$, let $(g^{kl})$ be the inverse Gram matrix. On [p. 13](https://arxiv.org/pdf/2012.03867v2#page=13), $G_m(\alpha)$ is the infimum of $\sum_{k,l}g^{kl}\alpha(w_k,w_l)$ over these families. `subtrace_le_gram_inv_trace`, `subtrace_eq_sum_sortedBasis`.
- [Gram matrices along a curve](CrtViscosity/LinearAlgebra/GramCalculus.lean) · Second-order Peano Taylor expansion of $G_m(A(s))$ along a curve. `subtrace_viscosity_1d`.
- [Strong maximum principle](CrtViscosity/PDE/ViscositySMP.lean) · The Euclidean and manifold versions for continuous viscosity supersolutions (`[Bardi1999]`). `viscosity_smp_euclidean`, `viscosity_smp_manifold`. See also [RiemannianFramework](CrtViscosity/Geometry/RiemannianFramework.lean).
- [Lemma 3.1, Lemma 3.2 and Corollary 3.3](CrtViscosity/Geometry/SubtraceViscosity.lean) · The coordinate proofs for $\lambda_1$ and $G_m$ use interchanges and rotations through $45^\circ$ (`[BCD17, Lem. 5]`). `lemma_3_1_bcd`, `lemma_3_2_subtrace_viscosity`, `corollary_3_3_nabla_alpha`.
- [Lemma 3.2 and Corollary 3.3](CrtViscosity/CRT/IntrinsicCRT.lean) · Intrinsic viscosity derivatives of $G_m$ and the vanishing of $\nabla\alpha$ on $\ker\alpha$. `lemma_3_2_subtrace_viscosity_riemannian`, `corollary_3_3_nabla_alpha_riemannian`.
- [Theorem 3.4](CrtViscosity/CRT/SmoothCRT.lean) · The viscosity inequality for $G_m(\alpha)$ on relatively compact subsets. `theorem_3_4_viscosity_inequality_smooth`.

  As on pp. 16–18, we [sum the subtrace inequalities](CrtViscosity/CRT/NonHomogeneousCRT.lean) for $1\leq q\leq m$ before applying Young’s inequality.
- [Theorems 3.4 and 1.6 in coordinates](CrtViscosity/CRT/NonHomogeneousCRT.lean) · The subtrace inequalities, Young’s inequality and induction on the dimension of the kernel. `theorem_3_4_viscosity_inequality_core`, `theorem_1_5_nonhomogeneous_crt_core`.

</details>

<details>
<summary>Geometry, curvature functions and examples</summary>

- [Levi-Civita connection and normal coordinates](CrtViscosity/Geometry/RiemannianBridge.lean) · Geodesic normal charts, radial parallel transport, $\nabla\alpha$, $\nabla^2\alpha$, Ricci commutation, and Codazzi property of $\nabla^2 s + \tau s g$ ($\tau^2=1$). `tauCetiRiemannianManifold`, `SmoothBilinSection.toSmoothSymTensor`, `IsLeviCivitaCodazzi.toIsCodazzi`, `isLeviCivitaCodazzi_hessianAddMetric`.
- [Curvature functions](CrtViscosity/Curvature/SmoothCurvature.lean) · Fréchet derivatives of $O(n)$-invariant curvature functions, Gårding cones $\Gamma_k$, positive definiteness of Newton matrices, Marcus–Lopes superadditivity, and inverse-concavity ($B \mapsto \sigma_k(B^{-1})^{1/k}$ convex on $\lbrace B\gt 0\rbrace$). `SmoothHomogeneousCurvatureFn.toHomogeneousCurvatureFn`, `gardingCone`, `newtonMatrix_posDef_of_strictKAdm`, `marcus_lopes_superadd`, `convexOn_elemSymmMatrix_inv_rpow`, `elemSymmRootCurvatureFn`, `elemSymmHomogeneousCurvatureFn`. See also [ElemSymmCurvature](CrtViscosity/Curvature/ElemSymmCurvature.lean).
- [Applications in coordinates and examples](CrtViscosity/Applications/ConstantRankApps.lean) · Abstract coordinate versions of Theorems 1.1, 1.2, 2.2, 2.4, 2.5, Corollary 2.6, plus concrete $\mathbb{R}^n, \Gamma_1, \operatorname{tr}$ instances. `theorem_1_2_homogeneous_crt`, `theorem_2_2_lp_christoffel_minkowski`, `theorem_1_1_guan_ma_christoffel_minkowski`, `theorem_2_4_nonhomogeneous_curvature`, `theorem_2_5_spaceform_hypersurface`, `corollary_2_6_curvature_measures`, `euclideanRiemannianManifold`, `traceCone`, `traceCurvatureFn`. See also [ConcreteInstances](CrtViscosity/Geometry/ConcreteInstances.lean).

</details>

## Formalization Notes

### The eigenvalue difference in Theorem 3.4

The proof on [p. 17 of arXiv v2](https://arxiv.org/pdf/2012.03867v2#page=17) states $\lambda_j-\lambda_k\geq \lambda_j$ in the sentence following the long estimate. Since $\lambda_j\gt \lambda_k\geq 0$, the correct comparison is

$$
0<\lambda_j-\lambda_k\leq \lambda_j,
$$

$$
-\frac{1}{\lambda_j-\lambda_k}\leq -\frac{1}{\lambda_j}.
$$

The estimate in the paper has the correct sign.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build CrtViscosity
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins mathlib, PaperLib and TauCeti. The 36 library modules contain 22,332 lines of Lean.

[Verify.lean](Verify.lean) checks all project declarations for incomplete proofs and unexpected axioms. It checks that both proofs of Theorem 1.1 use the smallest eigenvalue argument and lists the axiom dependencies of 75 declarations. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, `admit` or custom axioms.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import CrtViscosity
open CrtViscosity

#check theorem_1_1_guan_ma_christoffel_minkowski
#check theorem_1_1_guan_ma_sphere
#check theorem_1_2_homogeneous_crt_riemannian
#check theorem_1_5_nonhomogeneous_crt_riemannian

#print axioms theorem_1_1_guan_ma_christoffel_minkowski
#print axioms theorem_1_1_guan_ma_sphere
#print axioms theorem_1_2_homogeneous_crt_riemannian
#print axioms theorem_1_5_nonhomogeneous_crt_riemannian
```

</details>
