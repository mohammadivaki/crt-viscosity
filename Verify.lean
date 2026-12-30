import CrtViscosity

/-!
After the build, run `lake env lean Verify.lean` from the repository root.
Check every source module and declaration, including private declarations.
The reports below list axiom dependencies of selected results.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "CrtViscosity.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `CrtViscosity
  for path in (← System.FilePath.walkDir "CrtViscosity") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`CrtViscosity).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

/- Both versions of Theorem 1.1 must use the direct proof on page 2. -/
run_cmd do
  let env ← getEnv
  let common := [
    `CrtViscosity.guan_ma_positive_of_minimum, `CrtViscosity.guan_ma_commute_eq,
    `CrtViscosity.codazzi_commute_rot, `CrtViscosity.guan_ma_lower_support,
    `CrtViscosity.lemma_3_1_bcd, `CrtViscosity.guan_ma_complement,
    `CrtViscosity.guan_ma_inverse_concavity, `CrtViscosity.andrews_inverse_concavity,
    `CrtViscosity.phi_inverse_concave_limit, `CrtViscosity.inv_hess_identity,
    `CrtViscosity.viscosity_smp_manifold]
  let sphere := [
    `CrtViscosity.isLeviCivitaCodazzi_hessianAddMetric, `CrtViscosity.elemSymmRootCurvatureFn,
    `CrtViscosity.smooth_homogeneous_pde_derivs, `CrtViscosity.smooth_homogeneous_local_bounds,
    `CrtViscosity.roundSphere_riemannCurvatureTensor, `CrtViscosity.hessian_inv_eq,
    `CrtViscosity.exists_posDef_hessianAddMetric_of_compact]
  let excluded := [
    `CrtViscosity.theorem_1_2_full_rank_riemannian, `CrtViscosity.theorem_1_2_homogeneous_crt,
    `CrtViscosity.theorem_1_2_homogeneous_crt_riemannian,
    `CrtViscosity.theorem_2_2_sphere_full_rank, `CrtViscosity.theorem_2_2_lp_christoffel_minkowski,
    `CrtViscosity.theorem_1_5_nonhomogeneous_crt_core,
    `CrtViscosity.theorem_3_4_viscosity_inequality_core, `CrtViscosity.posDef_everywhere_of_const_ker]
  for (target, extra) in [
      (`CrtViscosity.theorem_1_1_guan_ma_sphere, sphere),
      (`CrtViscosity.theorem_1_1_guan_ma_christoffel_minkowski,
        [`CrtViscosity.exists_posDef_of_compact_sphere_hess])] do
    let used := proofTerms env target
    for n in common ++ extra do
      unless used.contains n do throwError "{target} no longer uses {n}"
    for n in excluded do
      unless (env.find? n).isSome do throwError "Unknown declaration {n} in the exclusion list"
      if used.contains n then throwError "Unexpected dependence of {target} on {n}"
    logInfo m!"Checked the direct smallest-eigenvalue proof of {target}."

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
