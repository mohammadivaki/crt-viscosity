import CrtViscosity

/-! # Axiom & Completeness Audit

Run with:
```bash
lake env lean Verify.lean
```
Every declaration below must report only standard Lean axioms:
`[propext, Classical.choice, Quot.sound]` (and never `sorryAx`).
-/

open CrtViscosity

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
