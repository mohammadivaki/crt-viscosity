import CrtViscosity

/-! # Axiom & Completeness Audit

Run with:
```bash
lake env lean Verify.lean
```
Every declaration below must report only standard Lean axioms:
`[propext, Classical.choice, Quot.sound]` (and never `sorryAx` or any custom/external axioms).
-/

open CrtViscosity

-- Core linear algebra, viscosity SMP, and coordinate-level CRT engine
#print axioms subtrace_le_gram_inv_trace
#print axioms subtrace_eq_sum_sortedBasis
#print axioms subtrace_viscosity_1d
#print axioms viscosity_smp_euclidean
#print axioms viscosity_smp_manifold
#print axioms lemma_3_1_bcd
#print axioms lemma_3_2_subtrace_viscosity
#print axioms corollary_3_3_nabla_alpha
#print axioms theorem_3_4_viscosity_inequality
#print axioms theorem_1_5_nonhomogeneous_crt
#print axioms andrews_inverse_concavity
#print axioms power_inverse_concavity
#print axioms theorem_1_2_homogeneous_crt
#print axioms theorem_2_2_lp_christoffel_minkowski
#print axioms theorem_2_2_sphere_full_rank
#print axioms theorem_1_1_guan_ma_christoffel_minkowski
#print axioms theorem_2_4_nonhomogeneous_curvature
#print axioms theorem_2_4_sphere_full_rank
#print axioms theorem_2_5_spaceform_hypersurface
#print axioms corollary_2_6_curvature_measures
#print axioms euclideanRiemannianManifold
#print axioms traceCone
#print axioms traceCurvatureFn

-- Intrinsic Levi-Civita Riemannian bridge (TauCeti + Mathlib)
#print axioms tauCetiRiemannianManifold
#print axioms SmoothBilinSection.toSmoothSymTensor
#print axioms IsLeviCivitaCodazzi.toIsCodazzi
#print axioms hessianAddMetricSection
#print axioms isLeviCivitaCodazzi_hessianAddMetric

-- Smooth curvature operators and elementary symmetric functions σ_k^{1/k} on Gårding cones Γ_k
#print axioms SmoothHomogeneousCurvatureFn.toHomogeneousCurvatureFn
#print axioms gardingCone
#print axioms newtonMatrix_posDef_of_strictKAdm
#print axioms marcus_lopes_superadd
#print axioms convexOn_elemSymmMatrix_inv_rpow
#print axioms elemSymmRootCurvatureFn
#print axioms elemSymmHomogeneousCurvatureFn

-- Intrinsic Levi-Civita constant rank theorems
#print axioms lemma_3_2_subtrace_viscosity_riemannian
#print axioms corollary_3_3_nabla_alpha_riemannian
#print axioms theorem_3_4_viscosity_inequality_riemannian
#print axioms theorem_1_5_nonhomogeneous_crt_riemannian
#print axioms theorem_homogeneous_crt_riemannian_of_omega_bound
#print axioms theorem_1_2_homogeneous_crt_riemannian
#print axioms theorem_1_2_full_rank_riemannian

-- Concrete spaceform applications on RoundSphere n and HyperbolicSpace n
#print axioms theorem_1_1_guan_ma_sphere
#print axioms theorem_2_2_lp_cm_constant_curvature
#print axioms theorem_2_2_lp_cm_hyperbolic
#print axioms theorem_2_2_lp_cm_sphere
#print axioms theorem_2_2_lp_cm_sphere_full_rank
#print axioms theorem_2_4_nonhomogeneous_sphere
#print axioms theorem_2_4_nonhomogeneous_sphere_full_rank

-- Concrete spaceform and Euclidean hypersurface applications (Gauss/Codazzi/Weingarten)
#print axioms isLeviCivitaCodazzi_scalarSFF
#print axioms riemannCurvatureTensor_eq_gauss
#print axioms euclidean_coord_hessian
#print axioms euclidean_weingarten
#print axioms euclidean_exists_posDef_of_compact
#print axioms theorem_2_5_spaceform_hypersurface_riemannian
#print axioms theorem_2_5_euclidean_hypersurface
#print axioms corollary_2_6_curvature_measures_euclidean

-- Theorems 1.6 and 3.4 for a smooth pointwise operator
#print axioms smooth_pointwise_local_bounds
#print axioms smooth_pointwise_pde_deriv2
#print axioms theorem_3_4_viscosity_inequality_smooth_local
#print axioms theorem_3_4_viscosity_inequality_smooth
#print axioms theorem_1_6_nonhomogeneous_crt_riemannian_local
#print axioms theorem_1_6_nonhomogeneous_crt_riemannian

-- Theorem 2.5 from the ambient Hessian condition
#print axioms Spaceform.hessian_comp_immersion
#print axioms Spaceform.mvfderiv_normalHeight
#print axioms Spaceform.normal_principal
#print axioms Spaceform.hessian_pair
#print axioms Spaceform.frozen_hessian
#print axioms Spaceform.uniform_bounds
#print axioms Spaceform.normal_error
#print axioms Spaceform.constant_rank_of_heights
#print axioms Spaceform.ambientHessian_quadric_linear
#print axioms Spaceform.curvatureTensor_quadric
#print axioms theorem_2_5_quadric_hypersurface
#print axioms theorem_2_5_euclidean_ambient
