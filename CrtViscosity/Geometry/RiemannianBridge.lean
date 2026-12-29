import CrtViscosity.Geometry.SubtraceViscosity
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Genuine Levi-Civita Riemannian Geometry Bridge (Mathlib + TauCeti)

This module instantiates the viscosity-CRT Riemannian framework (`RiemannianManifold`,
`SmoothSymTensor`, and `IsCodazzi`) automatically for **every** smooth finite-dimensional
Riemannian manifold `(M, g, ∇)` in Mathlib / TauCeti, using the genuine:

- Levi-Civita connection `CovariantDerivative.leviCivitaConnection I M`,
- Riemannian gradient `TauCeti.Manifold.mgradient I` and Hessian `TauCeti.Manifold.hessian I`,
- Riemann curvature tensor `(leviCivitaConnection I M).riemannCurvatureTensor`,
- Geodesic normal coordinates `IsNormalDomain`, `normalCoordinateField`, `normalOrthonormalFrame`,
  and radial parallel transport `radialParallelLinearMap`,
- First and second covariant derivatives `derivBilinearTensor` and `secondCovariantDerivative`
  of smooth symmetric `(0,2)`-tensors,
- Ricci commutation identity `secondCovariantDerivative_sub_swap_of_isTorsionFree`.

No geometric properties are postulated: local coordinate charts, Christoffel bounds,
pullback gradient/Hessian formulas, Ricci commutation, parallel-frame geodesic Peano-2 expansions,
and higher-order Codazzi symmetry are all **proved** directly from Mathlib and TauCeti.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace CrtViscosity

section HomFibreInstances

variable {M : Type*} {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]

private abbrev homFibreTopology : ∀ x : M, TopologicalSpace (V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.topologicalSpace

private abbrev bilinearFibreTopology : ∀ x : M, TopologicalSpace (V x →L[ℝ] V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.topologicalSpace

attribute [local instance] homFibreTopology bilinearFibreTopology

private theorem homFibreIsTopologicalAddGroup : ∀ x : M, IsTopologicalAddGroup (V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.isTopologicalAddGroup

private theorem bilinearFibreIsTopologicalAddGroup :
    ∀ x : M, IsTopologicalAddGroup (V x →L[ℝ] V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.isTopologicalAddGroup

end HomFibreInstances

attribute [local instance] homFibreTopology bilinearFibreTopology
  homFibreIsTopologicalAddGroup bilinearFibreIsTopologicalAddGroup

section BasisHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinate basis vector `stdBasis p` in `EuclideanSpace ℝ (Fin n)` equals
`EuclideanSpace.basisFun (Fin n) ℝ p`. -/
lemma stdBasis_eq_basisFun {n : ℕ} (p : Fin n) :
    stdBasis p = EuclideanSpace.basisFun (Fin n) ℝ p := by
  ext q
  simp [stdBasis, EuclideanSpace.single, PiLp.single_apply, EuclideanSpace.basisFun_apply]

/-- Linear expansion of any `v : EuclideanSpace ℝ (Fin n)` in `stdBasis`. -/
lemma euclidean_eq_sum_stdBasis {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ p : Fin n, v p • stdBasis p := by
  ext q
  have hsum : (∑ p : Fin n, v p • stdBasis p) q = ∑ p : Fin n, v p * (stdBasis p) q := by
    have hS : ∀ (S : Finset (Fin n)), (∑ p ∈ S, v p • stdBasis p) q =
        ∑ p ∈ S, v p * (stdBasis p) q := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]
    exact hS Finset.univ
  rw [hsum, Finset.sum_eq_single q]
  · simp [stdBasis, EuclideanSpace.single]
  · intro p _ hpq; simp [stdBasis, EuclideanSpace.single, hpq.symm]
  · intro hq; exact (hq (Finset.mem_univ q)).elim

/-- Orthogonal transition matrix `Q` between two orthonormal bases `b₁` and `b₂` of `V`:
`Q p a = ⟪b₁ p, b₂ a⟫_ℝ`. -/
def basisTransitionMat {n : ℕ} (b₁ b₂ : OrthonormalBasis (Fin n) ℝ V) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p a => ⟪b₁ p, b₂ a⟫_ℝ

lemma basisTransitionMat_transpose_mul [FiniteDimensional ℝ V] {n : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℝ V) :
    (basisTransitionMat b₁ b₂)ᵀ * basisTransitionMat b₁ b₂ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisTransitionMat, Matrix.of_apply,
    Matrix.one_apply]
  have h := b₁.sum_inner_mul_inner (b₂ a) (b₂ b)
  have hcomm : ∑ p : Fin n, ⟪b₁ p, b₂ a⟫_ℝ * ⟪b₁ p, b₂ b⟫_ℝ = ⟪b₂ a, b₂ b⟫_ℝ := by
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => by rw [real_inner_comm (b₂ a) (b₁ p)]
  rw [hcomm, orthonormal_iff_ite.mp b₂.orthonormal a b]

lemma basisTransitionMat_mul_transpose [FiniteDimensional ℝ V] {n : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℝ V) :
    basisTransitionMat b₁ b₂ * (basisTransitionMat b₁ b₂)ᵀ = 1 :=
  mul_eq_one_comm.mp (basisTransitionMat_transpose_mul b₁ b₂)

lemma sum_basisTransitionMat_smul [FiniteDimensional ℝ V] {n : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℝ V) (a : Fin n) :
    ∑ p : Fin n, basisTransitionMat b₁ b₂ p a • b₁ p = b₂ a := by
  simpa [basisTransitionMat] using b₁.sum_repr' (b₂ a)

private lemma rotateBasis_inner_eq [FiniteDimensional ℝ V] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ V)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (a c : Fin n) :
    ⟪∑ p : Fin n, Q p a • b p, ∑ q : Fin n, Q q c • b q⟫_ℝ = if a = c then 1 else 0 := by
  rw [sum_inner]
  have h1 : ∀ p : Fin n, ⟪Q p a • b p, ∑ q : Fin n, Q q c • b q⟫_ℝ = Q p a * Q p c := by
    intro p
    rw [inner_sum]
    rw [Finset.sum_eq_single p]
    · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal p p]
      simp
    · intro q _ hqp
      rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal p q]
      simp [hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  simp_rw [h1]
  have h2 : ∑ p : Fin n, Q p a * Q p c = (Qᵀ * Q) a c := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [h2, hQ, Matrix.one_apply]

variable [FiniteDimensional ℝ V] {n : ℕ}

/-- Rotating an orthonormal basis `b` by any orthogonal matrix `Q` gives an orthonormal basis
`rotateBasis b Q hQ`. -/
def rotateBasis (b : OrthonormalBasis (Fin n) ℝ V)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    OrthonormalBasis (Fin n) ℝ V :=
  OrthonormalBasis.mk
    (orthonormal_iff_ite.mpr (rotateBasis_inner_eq b Q hQ))
    (by
      have horth : Orthonormal ℝ (fun a : Fin n => ∑ p : Fin n, Q p a • b p) :=
        orthonormal_iff_ite.mpr (rotateBasis_inner_eq b Q hQ)
      exact (horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by
        have hcard : Fintype.card (Fin n) = Module.finrank ℝ V := by
          rw [← Module.finrank_eq_card_basis b.toBasis]
        simpa only [Fintype.card_fin] using hcard)).ge)

@[simp]
lemma rotateBasis_apply (b : OrthonormalBasis (Fin n) ℝ V)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (a : Fin n) :
    rotateBasis b Q hQ a = ∑ p : Fin n, Q p a • b p := by
  simp [rotateBasis]

end BasisHelpers

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} (hn : Module.finrank ℝ E = n)

/-! ## 1. Canonical Pointwise Orthonormal Basis -/

/-- Canonical pointwise orthonormal basis of `TangentSpace I x` indexed by `Fin n`.
(Not required to vary continuously in `x`: all manifold continuity is proved via local
`normalOrthonormalFrame` gauges, so this works on non-parallelizable manifolds such as `𝕊²`.) -/
def tangentBasisAt (x : M) : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hn))

/-- Chain rule for `mvfderiv` composed with a map between normed spaces. -/
private lemma mvfderiv_comp_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : M → F} {g : F → G} {x : M}
    (hg : DifferentiableAt ℝ g (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    mvfderiv I (g ∘ f) x = (fderiv ℝ g (f x)).comp (mvfderiv I f x) := by
  rw [mvfderiv_comp x hg.mdifferentiableAt hf, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_assoc]
  rfl

private lemma clm_add_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : V →L[ℝ] W) (x : V) :
    (f + g) x = f x + g x := rfl

private lemma clm_sub_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : V →L[ℝ] W) (x : V) :
    (f - g) x = f x - g x := rfl

private lemma clm_smul_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ) (f : V →L[ℝ] W) (x : V) :
    (c • f) x = c • f x := rfl

private lemma clm_zero_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (x : V) :
    (0 : V →L[ℝ] W) x = 0 := rfl

private lemma clm_sum_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*}
    (s : Finset ι) (f : ι → V →L[ℝ] W) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, clm_add_apply, ih]

/-- Bilinear expansion of `B (∑ p, c p • u p) (∑ q, d q • v q)`. -/
private lemma bilin_sum_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (c : ι → ℝ) (u : ι → V) (d : κ → ℝ) (v : κ → V) :
    B (∑ p ∈ s, c p • u p) (∑ q ∈ t, d q • v q) =
      ∑ p ∈ s, ∑ q ∈ t, c p * d q * B (u p) (v q) := by
  have h1 : B (∑ p ∈ s, c p • u p) = ∑ p ∈ s, c p • B (u p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => map_smul B (c p) (u p)
  rw [h1, clm_sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [clm_smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul, mul_assoc]

private lemma continuousOn_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {s : Finset ι} {t : Set α} {f : ι → α → β}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

/-! ## 2. Local Riemannian Chart via Normal Coordinates (`IsNormalDomain`) -/

/-- Construct a genuine `LocalRiemannianChart` around any `x₀ : M` using geodesic normal
coordinates (`IsNormalDomain.exists_isNormalDomain_ball`), with frame matrix `P` and Christoffel
symbols `Γ` derived directly from the Levi-Civita connection `leviCivitaConnection I M`. -/
def tauCetiLocalChart (x₀ : M) :
    LocalRiemannianChart M n
      (fun f x => ContMDiffAt I 𝓘(ℝ) 2 f x)
      (fun f x i => mvfderiv I f x (tangentBasisAt I hn x i))
      (fun f x => Matrix.of fun i j =>
        (hessian I f x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) +
          hessian I f x (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)) / 2)
      x₀ := by
  classical
  -- Choose a normal ball `B(0, R) ⊆ T_{x₀} M`.
  let R : ℝ := Classical.choose (exists_isNormalDomain_ball (I := I) (M := M) x₀)
  have hR_spec : 0 < R ∧ IsNormalDomain I M x₀ (Metric.ball 0 R) :=
    Classical.choose_spec (exists_isNormalDomain_ball (I := I) (M := M) x₀)
  have hR_pos : 0 < R := hR_spec.1
  have hN : IsNormalDomain I M x₀ (Metric.ball 0 R) := hR_spec.2
  -- Isometric identification `e₀ : ℝ^n ≃ₗᵢ T_{x₀} M` via `tangentBasisAt I hn x₀`.
  let b₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀) := tangentBasisAt I hn x₀
  let e₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I x₀ := b₀.repr.symm
  -- Chart sets `U = exp_{x₀}(B(0, R))` and `V = B(0, R) ⊆ ℝ^n`.
  let U : Set M := riemannianExp I M x₀ '' Metric.ball 0 R
  let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  have hU_open : IsOpen U := hN.isOpen_image
  have hx₀U : x₀ ∈ U := hN.self_mem_image
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_conn : IsPreconnected V := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) R).isPreconnected
  -- Smooth forward/inverse maps `φ_fun : M → ℝ^n` and `ψ_fun : ℝ^n → M`.
  let φ_fun : M → EuclideanSpace ℝ (Fin n) := fun z => e₀.symm (riemannianLog I M x₀ (Metric.ball 0 R) z)
  let ψ_fun : EuclideanSpace ℝ (Fin n) → M := fun y => riemannianExp I M x₀ (e₀ y)
  have he₀_ball : ∀ y : EuclideanSpace ℝ (Fin n), e₀ y ∈ Metric.ball (0 : TangentSpace I x₀) R ↔ y ∈ V := by
    intro y
    simp only [V, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hφ_maps : ∀ z ∈ U, φ_fun z ∈ V := fun z hz => by
    have hlog := riemannianLog_mem hz
    rw [← he₀_ball, LinearIsometryEquiv.apply_symm_apply]
    exact hlog
  have hψ_maps : ∀ y ∈ V, ψ_fun y ∈ U := fun y hy =>
    Set.mem_image_of_mem _ ((he₀_ball y).2 hy)
  have hφ_cont : ContinuousOn φ_fun U :=
    e₀.symm.continuous.comp_continuousOn hN.continuousOn_riemannianLog
  have hψ_cont : ContinuousOn ψ_fun V := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, TangentSpace I x₀) I ∞ (riemannianExp I M x₀) (e₀ y) :=
      (hN.isLocalDiffeomorphOn ⟨e₀ y, (he₀_ball y).2 hy⟩).contMDiffAt
    exact (h1.continuousAt.comp e₀.continuous.continuousAt).continuousWithinAt
  let φ : U ≃ₜ V :=
    { toFun := fun z => ⟨φ_fun z.1, hφ_maps z.1 z.2⟩
      invFun := fun y => ⟨ψ_fun y.1, hψ_maps y.1 y.2⟩
      left_inv := fun ⟨z, hz⟩ => by
        ext
        simp only [ψ_fun, φ_fun, LinearIsometryEquiv.apply_symm_apply]
        exact riemannianExp_riemannianLog hz
      right_inv := fun ⟨y, hy⟩ => by
        ext
        simp only [φ_fun, ψ_fun]
        rw [hN.riemannianLog_riemannianExp ((he₀_ball y).2 hy),
          LinearIsometryEquiv.symm_apply_apply]
      continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hφ_cont |>.subtype_mk _
      continuous_invFun := continuousOn_iff_continuous_domRestrict.mp hψ_cont |>.subtype_mk _ }
  -- Coordinate vector fields `coordVec p = normalCoordinateField (b₀ p)` on `U`.
  let coordVec : Fin n → Π z : M, TangentSpace I z :=
    fun p => normalCoordinateField I M x₀ (Metric.ball 0 R) (b₀ p)
  -- Frame matrix `P y p i = (dφ_{ψ y} (b (ψ y) i)) p` via `mvfderiv` (landing directly in `ℝ^n`).
  let P : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y =>
    Matrix.of fun p i =>
      (mvfderiv I φ_fun (ψ_fun y) (tangentBasisAt I hn (ψ_fun y) i)) p
  -- Christoffel symbols `Γ y p q r = (dφ_{ψ y} ((∇_{coordVec p} coordVec q) (ψ y))) r`.
  let Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ := fun y p q r =>
    (mvfderiv I φ_fun (ψ_fun y)
      (leviCivitaConnection I M (coordVec q) (ψ_fun y) (coordVec p (ψ_fun y)))) r
  -- Key smooth differentiability facts on `U` and `V`.
  have hφ_smooth : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ_fun U :=
    e₀.symm.contDiff.contMDiff.comp_contMDiffOn hN.contMDiffOn_riemannianLog
  have hψ_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ ψ_fun V := fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, TangentSpace I x₀) I ∞ (riemannianExp I M x₀) (e₀ y) :=
      (hN.isLocalDiffeomorphOn ⟨e₀ y, (he₀_ball y).2 hy⟩).contMDiffAt
    exact (h1.comp y e₀.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  have he₀_std (p : Fin n) : e₀ (stdBasis p) = b₀ p := by
    rw [stdBasis_eq_basisFun]; simp [e₀, b₀]
  have he₀_symm_b₀ (p : Fin n) : e₀.symm (b₀ p) = stdBasis p := by
    rw [← he₀_std p, LinearIsometryEquiv.symm_apply_apply]
  have hφ_mvfderiv : ∀ z ∈ U,
      mvfderiv I φ_fun z =
        e₀.symm.toLinearEquiv.toLinearMap.toContinuousLinearMap.comp
          (mvfderiv I (riemannianLog I M x₀ (Metric.ball 0 R)) z) := by
    intro z hz
    have hlog := hN.mdifferentiableAt_riemannianLog hz
    let L : TangentSpace I x₀ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      e₀.symm.toLinearEquiv.toLinearMap.toContinuousLinearMap
    have h1 := mvfderiv_comp_fderiv I (g := fun w => L w)
      (f := riemannianLog I M x₀ (Metric.ball 0 R)) L.differentiableAt hlog
    rw [L.hasFDerivAt.fderiv] at h1
    exact h1
  have hdφ_coordVec : ∀ z ∈ U, ∀ p : Fin n,
      mvfderiv I φ_fun z (coordVec p z) = stdBasis p := by
    intro z hz p
    rw [hφ_mvfderiv z hz, ContinuousLinearMap.comp_apply]
    have hlog_c : mvfderiv I (riemannianLog I M x₀ (Metric.ball 0 R)) z (coordVec p z) = b₀ p :=
      hN.mfderiv_riemannianLog_normalCoordinateField (b₀ p) hz
    rw [hlog_c]
    exact he₀_symm_b₀ p
  have hcoordVec_reconstruct : ∀ z ∈ U, ∀ v : TangentSpace I z,
      v = ∑ p : Fin n, (mvfderiv I φ_fun z v) p • coordVec p z := by
    intro z hz v
    let u := riemannianLog I M x₀ (Metric.ball 0 R) z
    have hu : u ∈ Metric.ball (0 : TangentSpace I x₀) R := riemannianLog_mem hz
    have hzu : riemannianExp I M x₀ u = z := riemannianExp_riemannianLog hz
    have h1 : ∀ z' (hz' : riemannianExp I M x₀ u = z') (v' : TangentSpace I z'),
        v' = ∑ p : Fin n, (mvfderiv I φ_fun z' v') p • coordVec p z' := by
      rintro _ rfl v'
      have hz'U : riemannianExp I M x₀ u ∈ U := Set.mem_image_of_mem _ hu
      let w' : EuclideanSpace ℝ (Fin n) := mvfderiv I φ_fun (riemannianExp I M x₀ u) v'
      have hew' : e₀ w' =
          mvfderiv I (riemannianLog I M x₀ (Metric.ball 0 R)) (riemannianExp I M x₀ u) v' := by
        have h := DFunLike.congr_fun (hφ_mvfderiv (riemannianExp I M x₀ u) hz'U) v'
        have h2 : e₀ w' = e₀ (e₀.symm (mvfderiv I (riemannianLog I M x₀ (Metric.ball 0 R))
            (riemannianExp I M x₀ u) v')) := by
          simpa [w'] using congrArg e₀ h
        rw [LinearIsometryEquiv.apply_symm_apply] at h2
        exact h2
      have hback : mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) u (e₀ w') = v' := by
        have h := DFunLike.congr_fun (hN.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hu) v'
        simp only [ContinuousLinearMap.id_apply] at h
        rw [hew']
        exact h
      let Lexp : TangentSpace I x₀ →L[ℝ] TangentSpace I (riemannianExp I M x₀ u) :=
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) u).comp
          (NormedSpace.fromTangentSpace u).symm.toContinuousLinearMap
      have hLexp_apply : ∀ a : TangentSpace I x₀,
          Lexp a = mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) u a := fun _ => rfl
      conv_lhs => rw [← hback, ← hLexp_apply, euclidean_eq_sum_stdBasis w']
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, map_smul, he₀_std p, hLexp_apply,
        ← hN.normalCoordinateField_riemannianExp hu (b₀ p)]
    exact h1 z hzu v
  have hbasis_expand : ∀ y ∈ V, ∀ i : Fin n,
      tangentBasisAt I hn (ψ_fun y) i = ∑ p : Fin n, P y p i • coordVec p (ψ_fun y) := fun y hy i =>
    hcoordVec_reconstruct (ψ_fun y) (hψ_maps y hy) (tangentBasisAt I hn (ψ_fun y) i)
  refine
    { U := U
      hU_open := hU_open
      hx₀U := hx₀U
      V := V
      hV_open := hV_open
      hV_conn := hV_conn
      φ := φ
      P := P
      Γ := Γ
      hbounds := ?_
      hpullback := ?_ }
  · -- Local boundedness and non-degeneracy of `P` and `Γ` on any compact `K ⊆ V`.
    intro K hKV hK_comp
    have hnorm_dψ_cont : ContinuousOn (fun y => ∑ p : Fin n, ‖coordVec p (ψ_fun y)‖) V := by
      refine continuousOn_sum fun p _ => ?_
      have hsqU : ContMDiffOn I 𝓘(ℝ) ∞ (fun z => ⟪coordVec p z, coordVec p z⟫_ℝ) U :=
        ContMDiffOn.inner_bundle (IM := I) (IB := I) (F := E)
          (E := fun z : M ↦ TangentSpace I z) (b := id)
          (hN.contMDiffOn_normalCoordinateField (b₀ p))
          (hN.contMDiffOn_normalCoordinateField (b₀ p))
      have hsq : ContinuousOn (fun y => ⟪coordVec p (ψ_fun y), coordVec p (ψ_fun y)⟫_ℝ) V :=
        (hsqU.comp hψ_smooth hψ_maps).continuousOn
      have hsqrt : ContinuousOn (fun y => Real.sqrt ⟪coordVec p (ψ_fun y), coordVec p (ψ_fun y)⟫_ℝ) V :=
        Real.continuous_sqrt.comp_continuousOn hsq
      exact hsqrt.congr fun y _ => by dsimp only; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    let E_frame : Fin n → Π z : M, TangentSpace I z :=
      fun a => normalOrthonormalFrame I M x₀ (Metric.ball 0 R) b₀ a
    have hE_orth : ∀ y ∈ V, Orthonormal ℝ (fun a => E_frame a (ψ_fun y)) := fun y hy =>
      hN.orthonormal_normalOrthonormalFrame b₀ (hψ_maps y hy)
    let E_basis : ∀ y ∈ V, OrthonormalBasis (Fin n) ℝ (TangentSpace I (ψ_fun y)) := fun y hy =>
      OrthonormalBasis.mk (hE_orth y hy)
        ((hN.isLocalFrameOn_normalOrthonormalFrame b₀).generating (hψ_maps y hy))
    have hE_dφ_cont : ContinuousOn (fun y => ∑ a : Fin n,
        ‖mvfderiv I φ_fun (ψ_fun y) (E_frame a (ψ_fun y))‖ ^ 2) V := by
      refine continuousOn_sum fun a _ => ?_
      have hcomp : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun z => mvfderiv I φ_fun z (E_frame a z)) U :=
        hφ_smooth.contMDiffOn_mvfderiv_apply hU_open
          (hN.contMDiffOn_normalOrthonormalFrame b₀ a) (by simp)
      exact ((hcomp.comp hψ_smooth hψ_maps).continuousOn.norm).pow 2
    -- Continuity of `Γ y p q r` on `V`!
    have hΓ_cont : ∀ p q r : Fin n, ContinuousOn (fun y => |Γ y p q r|) V := by
      intro p q r
      have hcp : ContMDiffOn I I.tangent ∞ (T% (coordVec p)) U :=
        hN.contMDiffOn_normalCoordinateField (b₀ p)
      have hcq : ContMDiffOn I I.tangent ∞ (T% (coordVec q)) U :=
        hN.contMDiffOn_normalCoordinateField (b₀ q)
      have hcov_coord : ContMDiffOn I I.tangent ∞
          (fun z => TotalSpace.mk' E z (leviCivitaConnection I M (coordVec q) z (coordVec p z))) U := by
        intro z hz
        obtain ⟨sq, hsq_eq, _⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
          isCompact_singleton (by rw [nhdsSet_singleton]; exact hU_open.mem_nhds hz) hcq
        obtain ⟨sp, hsp_eq, _⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
          isCompact_singleton (by rw [nhdsSet_singleton]; exact hU_open.mem_nhds hz) hcp
        simp only [nhdsSet_singleton] at hsq_eq hsp_eq
        have hglob : ContMDiff I I.tangent ∞
            (fun w => TotalSpace.mk' E w (leviCivitaConnection I M sq w (sp w))) :=
          CovariantDerivative.contMDiff_apply (leviCivitaConnection I M) sp.contMDiff
            (by simpa using sq.contMDiff)
        refine (hglob.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [hsq_eq.eventually_nhds, hsp_eq, hU_open.mem_nhds hz] with w hwq hwp hwU
        have hwq_nhds : coordVec q =ᶠ[𝓝 w] sq := hwq.mono fun u hu => hu.symm
        have hcov_eq' := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hcq.contMDiffAt (hU_open.mem_nhds hwU) |>.mdifferentiableAt (by simp))
          (sq.contMDiff.mdifferentiableAt (by simp))
          Filter.univ_mem hwq_nhds
        rw [hcov_eq', hwp]
      have hcomp : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun z => mvfderiv I φ_fun z
            (leviCivitaConnection I M (coordVec q) z (coordVec p z))) U :=
        hφ_smooth.contMDiffOn_mvfderiv_apply hU_open hcov_coord (by simp)
      have hcoord : ContinuousOn (fun y => Γ y p q r) V :=
        (PiLp.continuous_apply 2 _ r).comp_continuousOn (hcomp.comp hψ_smooth hψ_maps).continuousOn
      exact hcoord.abs
    -- Bound all three continuous functions on the compact set `K ⊆ V`.
    have hK_b1 : ∃ M1 : ℝ, 0 < M1 ∧ ∀ y ∈ K, ∑ p : Fin n, ‖coordVec p (ψ_fun y)‖ ≤ M1 := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
      · obtain ⟨y₁, _, hy₁⟩ := hK_comp.exists_isMaxOn hKne (hnorm_dψ_cont.mono hKV)
        have hnn : 0 ≤ ∑ p : Fin n, ‖coordVec p (ψ_fun y₁)‖ :=
          Finset.sum_nonneg fun p _ => norm_nonneg _
        exact ⟨(∑ p : Fin n, ‖coordVec p (ψ_fun y₁)‖) + 1, by linarith, fun y hy => by
          have hle : (∑ p : Fin n, ‖coordVec p (ψ_fun y)‖) ≤ ∑ p : Fin n, ‖coordVec p (ψ_fun y₁)‖ := hy₁ hy
          linarith⟩
    have hK_b2 : ∃ M2 : ℝ, 0 < M2 ∧ ∀ y ∈ K,
        ∑ a : Fin n, ‖mvfderiv I φ_fun (ψ_fun y) (E_frame a (ψ_fun y))‖ ^ 2 ≤ M2 ^ 2 := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
      · obtain ⟨y₂, _, hy₂⟩ := hK_comp.exists_isMaxOn hKne (hE_dφ_cont.mono hKV)
        have hnn : 0 ≤ ∑ a : Fin n,
            ‖mvfderiv I φ_fun (ψ_fun y₂) (E_frame a (ψ_fun y₂))‖ ^ 2 :=
          Finset.sum_nonneg fun a _ => sq_nonneg _
        refine ⟨Real.sqrt ((∑ a : Fin n,
            ‖mvfderiv I φ_fun (ψ_fun y₂) (E_frame a (ψ_fun y₂))‖ ^ 2) + 1),
          Real.sqrt_pos.mpr (by linarith), fun y hy => ?_⟩
        rw [Real.sq_sqrt (by linarith)]
        have hle : (∑ a : Fin n, ‖mvfderiv I φ_fun (ψ_fun y) (E_frame a (ψ_fun y))‖ ^ 2) ≤
            ∑ a : Fin n, ‖mvfderiv I φ_fun (ψ_fun y₂) (E_frame a (ψ_fun y₂))‖ ^ 2 := hy₂ hy
        linarith
    have hK_b3 : ∃ MΓ : ℝ, 0 ≤ MΓ ∧ ∀ y ∈ K, ∀ p q r : Fin n, |Γ y p q r| ≤ MΓ := by
      have hall : ContinuousOn (fun y => ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, |Γ y p q r|) V :=
        continuousOn_sum fun p _ => continuousOn_sum fun q _ => continuousOn_sum fun r _ => hΓ_cont p q r
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, le_refl 0, fun _ h => h.elim⟩
      · obtain ⟨y₃, _, hy₃⟩ := hK_comp.exists_isMaxOn hKne (hall.mono hKV)
        refine ⟨∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, |Γ y₃ p q r|,
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
          fun y hy p q r => ?_⟩
        have h1 : |Γ y p q r| ≤ ∑ r' : Fin n, |Γ y p q r'| :=
          Finset.single_le_sum (f := fun r' => |Γ y p q r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        have h2 : ∑ r' : Fin n, |Γ y p q r'| ≤ ∑ q' : Fin n, ∑ r' : Fin n, |Γ y p q' r'| :=
          Finset.single_le_sum (f := fun q' => ∑ r' : Fin n, |Γ y p q' r'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ q)
        have h3 : (∑ q' : Fin n, ∑ r' : Fin n, |Γ y p q' r'|) ≤
            ∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, |Γ y p' q' r'| :=
          Finset.single_le_sum (f := fun p' => ∑ q' : Fin n, ∑ r' : Fin n, |Γ y p' q' r'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
        have hmax : (∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, |Γ y p' q' r'|) ≤
            ∑ p' : Fin n, ∑ q' : Fin n, ∑ r' : Fin n, |Γ y₃ p' q' r'| := hy₃ hy
        linarith
    obtain ⟨M1, hM1_pos, hM1⟩ := hK_b1
    obtain ⟨M2, hM2_pos, hM2⟩ := hK_b2
    obtain ⟨MΓ, hMΓ_nn, hMΓ⟩ := hK_b3
    refine ⟨M1⁻¹, M2, MΓ, inv_pos.mpr hM1_pos, hM2_pos, hMΓ_nn, fun y hyK => ⟨?_, ?_, hMΓ y hyK⟩⟩
    · -- Lower bound `(M1⁻¹)^2 * ‖v‖^2 ≤ ∑_i (∑_p P y p i * v p)^2`.
      intro v
      have hyV : y ∈ V := hKV hyK
      let bx := tangentBasisAt I hn (ψ_fun y)
      let w : TangentSpace I (ψ_fun y) := ∑ i : Fin n, (∑ p : Fin n, P y p i * v p) • bx i
      have hw_norm_sq : ‖w‖ ^ 2 = ∑ i : Fin n, (∑ p : Fin n, P y p i * v p) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp bx.orthonormal]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hw_inner : ∀ z : TangentSpace I (ψ_fun y),
          ⟪w, z⟫_ℝ = ⟪mvfderiv I φ_fun (ψ_fun y) z, v⟫_ℝ := by
        intro z
        have hz_exp : z = ∑ i : Fin n, ⟪bx i, z⟫_ℝ • bx i := (bx.sum_repr' z).symm
        conv_lhs => rw [hz_exp]
        conv_rhs => rw [hz_exp, map_sum, sum_inner]
        have hL : ⟪w, ∑ i : Fin n, ⟪bx i, z⟫_ℝ • bx i⟫_ℝ =
            ∑ i : Fin n, (∑ p : Fin n, P y p i * v p) * ⟪bx i, z⟫_ℝ := by
          simp only [w, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp bx.orthonormal i i]
            simp
          · intro j _ hji
            rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp bx.orthonormal i j]
            simp [hji.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hL]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, real_inner_smul_left, PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by
          simp only [RCLike.inner_apply, conj_trivial, P, Matrix.of_apply, bx]; ring
      let u : TangentSpace I (ψ_fun y) := ∑ p : Fin n, v p • coordVec p (ψ_fun y)
      have hu_inner : ⟪w, u⟫_ℝ = ‖v‖ ^ 2 := by
        rw [hw_inner u]
        have hcomp : mvfderiv I φ_fun (ψ_fun y) u = v := by
          simp only [u, map_sum, map_smul]
          have h1 : ∑ p : Fin n, v p • mvfderiv I φ_fun (ψ_fun y) (coordVec p (ψ_fun y)) =
              ∑ p : Fin n, v p • stdBasis p :=
            Finset.sum_congr rfl fun p _ => by rw [hdφ_coordVec (ψ_fun y) (hψ_maps y hyV) p]
          rw [h1]
          exact (euclidean_eq_sum_stdBasis v).symm
        rw [hcomp, real_inner_self_eq_norm_sq]
      have hu_norm : ‖u‖ ≤ M1 * ‖v‖ := by
        calc
          ‖∑ p : Fin n, v p • coordVec p (ψ_fun y)‖
              ≤ ∑ p : Fin n, ‖v p • coordVec p (ψ_fun y)‖ := norm_sum_le _ _
          _ = ∑ p : Fin n, |v p| * ‖coordVec p (ψ_fun y)‖ := by
                refine Finset.sum_congr rfl fun p _ => by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ p : Fin n, ‖v‖ * ‖coordVec p (ψ_fun y)‖ := by
                refine Finset.sum_le_sum fun p _ => ?_
                have hvp : |v p| ≤ ‖v‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p
                exact mul_le_mul_of_nonneg_right hvp (norm_nonneg _)
          _ = ‖v‖ * ∑ p : Fin n, ‖coordVec p (ψ_fun y)‖ := by rw [← Finset.mul_sum]
          _ ≤ ‖v‖ * M1 := mul_le_mul_of_nonneg_left (hM1 y hyK) (norm_nonneg _)
          _ = M1 * ‖v‖ := mul_comm _ _
      have hcs : ‖v‖ ^ 2 ≤ ‖w‖ * (M1 * ‖v‖) := by
        calc
          ‖v‖ ^ 2 = ⟪w, u⟫_ℝ := hu_inner.symm
          _ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
          _ ≤ ‖w‖ * (M1 * ‖v‖) := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg w)
      have hv_le : ‖v‖ ≤ M1 * ‖w‖ := by
        by_cases hv0 : ‖v‖ = 0
        · rw [hv0]; positivity
        · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
          have h1 : ‖v‖ * ‖v‖ ≤ (M1 * ‖w‖) * ‖v‖ := by linarith [sq ‖v‖]
          exact le_of_mul_le_mul_right h1 hv_pos
      rw [← hw_norm_sq]
      have hsq : ‖v‖ ^ 2 ≤ (M1 * ‖w‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg w]) hv_le
      have hinv : M1⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ M1⁻¹ ^ 2 * (M1 * ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      have hcancel : M1⁻¹ ^ 2 * (M1 * ‖w‖) ^ 2 = ‖w‖ ^ 2 := by
        field_simp [ne_of_gt hM1_pos]
      linarith
    · -- Upper bound `|P y p i| ≤ M2`.
      intro p i
      have hyV : y ∈ V := hKV hyK
      let bx := tangentBasisAt I hn (ψ_fun y)
      let be := E_basis y hyV
      let L := mvfderiv I φ_fun (ψ_fun y)
      have hnorm_sq : ‖L (bx i)‖ ^ 2 ≤ ∑ a : Fin n, ‖L (be a)‖ ^ 2 := by
        have hsum_eq : ∑ j : Fin n, ‖L (bx j)‖ ^ 2 = ∑ a : Fin n, ‖L (be a)‖ ^ 2 := by
          have h1 : ∀ j : Fin n, ‖L (bx j)‖ ^ 2 =
              ∑ a : Fin n, ∑ c : Fin n, ⟪be a, bx j⟫_ℝ * ⟪be c, bx j⟫_ℝ * ⟪L (be a), L (be c)⟫_ℝ := by
            intro j
            conv_lhs => rw [← real_inner_self_eq_norm_sq, ← be.sum_repr' (bx j)]
            rw [map_sum, sum_inner]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          have hpull : ∀ a : Fin n,
              (∑ j : Fin n, ∑ c : Fin n, ⟪be a, bx j⟫_ℝ * ⟪be c, bx j⟫_ℝ * ⟪L (be a), L (be c)⟫_ℝ) =
              ∑ c : Fin n, (∑ j : Fin n, ⟪be a, bx j⟫_ℝ * ⟪be c, bx j⟫_ℝ) * ⟪L (be a), L (be c)⟫_ℝ := by
            intro a
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
          simp_rw [hpull]
          refine Finset.sum_congr rfl fun a _ => ?_
          have horth : ∀ c : Fin n, ∑ j : Fin n, ⟪be a, bx j⟫_ℝ * ⟪be c, bx j⟫_ℝ =
              if a = c then 1 else 0 := fun c => by
            have hb := bx.sum_inner_mul_inner (be a) (be c)
            have hc : ∑ j : Fin n, ⟪be a, bx j⟫_ℝ * ⟪be c, bx j⟫_ℝ = ⟪be a, be c⟫_ℝ := by
              rw [← hb]
              refine Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (bx j) (be c)]
            rw [hc, orthonormal_iff_ite.mp be.orthonormal a c]
          simp_rw [horth]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [hca.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [← hsum_eq]
        exact Finset.single_le_sum (f := fun j => ‖L (bx j)‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hcoord : |P y p i| ≤ ‖L (bx i)‖ := by
        simpa [P, L, bx, Real.norm_eq_abs] using PiLp.norm_apply_le (L (bx i)) p
      have hsq1 : |P y p i| ^ 2 ≤ M2 ^ 2 := by
        have h1 : |P y p i| ^ 2 ≤ ‖L (bx i)‖ ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (P y p i), norm_nonneg (L (bx i))]) hcoord
        have h2 : ∑ a : Fin n, ‖L (be a)‖ ^ 2 ≤ M2 ^ 2 := by
          have hbe : ∀ a : Fin n, be a = E_frame a (ψ_fun y) := fun a => by
            simp [be, E_basis]
          simpa [L, hbe] using hM2 y hyK
        linarith
      nlinarith [abs_nonneg (P y p i), hM2_pos]
  · -- Pullback gradient and Hessian formulas (`hpullback`).
    intro ξ_c y hyV hξ_c
    let x : M := ψ_fun y
    have hxU : x ∈ U := hψ_maps y hyV
    have hφ_at : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ_fun x :=
      hφ_smooth.contMDiffAt (hU_open.mem_nhds hxU)
    have hφx : φ_fun x = y := by
      dsimp only [x, φ_fun, ψ_fun]
      rw [hN.riemannianLog_riemannianExp ((he₀_ball y).2 hyV),
        LinearIsometryEquiv.symm_apply_apply]
    have hξ_ev : (fun z => if hz : z ∈ U then ξ_c (φ ⟨z, hz⟩).1 else 0) =ᶠ[𝓝 x] ξ_c ∘ φ_fun := by
      filter_upwards [hU_open.mem_nhds hxU] with z hz
      simp only [hz, ↓reduceDIte, Function.comp_apply]
      rfl
    have hξ_sm : ContMDiffAt I 𝓘(ℝ) 2
        (fun z => if hz : z ∈ U then ξ_c (φ ⟨z, hz⟩).1 else 0) x := by
      have hcomp : ContMDiffAt I 𝓘(ℝ) 2 (ξ_c ∘ φ_fun) x :=
        (contMDiffAt_iff_contDiffAt.2 (by rwa [hφx])).comp x (hφ_at.of_le (by simp))
      exact hcomp.congr_of_eventuallyEq hξ_ev
    have hderiv_eq : mvfderiv I (fun z => if hz : z ∈ U then ξ_c (φ ⟨z, hz⟩).1 else 0) x =
        (fderiv ℝ ξ_c y).comp (mvfderiv I φ_fun x) := by
      rw [hξ_ev.mvfderiv_eq]
      have hchain := mvfderiv_comp_fderiv I
        (g := ξ_c) (f := φ_fun) (x := x)
        (by rw [hφx]; exact hξ_c.differentiableAt (by norm_num))
        (hφ_at.mdifferentiableAt (by simp))
      rwa [hφx] at hchain
    refine ⟨hξ_sm, ?_, ?_⟩
    · -- Gradient pullback: `mvfderiv I ξ x (b x i) = ∑ p, P y p i * fderiv ℝ ξ_c y (stdBasis p)`.
      intro i
      change mvfderiv I (fun z => if hz : z ∈ U then ξ_c (φ ⟨z, hz⟩).1 else 0) x
        (tangentBasisAt I hn x i) = _
      rw [hderiv_eq, ContinuousLinearMap.comp_apply]
      let w := mvfderiv I φ_fun x (tangentBasisAt I hn x i)
      change fderiv ℝ ξ_c y w = _
      conv_lhs => rw [euclidean_eq_sum_stdBasis w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    · -- Hessian pullback: `hess ξ x i j = ∑ p q, P y p i * P y q j * (∂_p ∂_q ξ_c - ∑ r, Γ y p q r * ∂_r ξ_c)`.
      intro i j
      let ξ : M → ℝ := fun z => if hz : z ∈ U then ξ_c (φ ⟨z, hz⟩).1 else 0
      change (hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) +
        hessian I ξ x (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)) / 2 = _
      rw [hessian_symm x hξ_sm (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)]
      have havg : (hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) +
          hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j)) / 2 =
          hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) := by ring
      rw [havg]
      have hbi := hbasis_expand y hyV i
      have hbj := hbasis_expand y hyV j
      have hbilin : hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) =
          ∑ p : Fin n, ∑ q : Fin n, P y p i * P y q j * hessian I ξ x (coordVec p x) (coordVec q x) := by
        change I.hessianForm ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) = _
        rw [hbi, hbj, bilin_sum_sum]
        rfl
      rw [hbilin]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hcq_mdiff : MDiffAt (T% (coordVec q)) x :=
        hN.mdifferentiableAt_normalCoordinateField (b₀ q) hxU
      rw [hessian_apply_eq_mvfderiv_sub x hξ_sm (coordVec p) (coordVec q) hcq_mdiff]
      -- Term 1: `mvfderiv I (fun z => mvfderiv I ξ z (coordVec q z)) x (coordVec p x) = ∂_p ∂_q ξ_c (y)`.
      have hterm1 : mvfderiv I (fun z => mvfderiv I ξ z (coordVec q z)) x (coordVec p x) =
          fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) := by
        have hξ_c_ev : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ 2 ξ_c w := hξ_c.eventually (by norm_num)
        have hev_inner : (fun z => mvfderiv I ξ z (coordVec q z)) =ᶠ[𝓝 x]
            (fun z => fderiv ℝ ξ_c (φ_fun z) (stdBasis q)) := by
          have hpull := hφ_at.continuousAt.tendsto.eventually (by rw [hφx]; exact hξ_c_ev)
          filter_upwards [hU_open.mem_nhds hxU, hpull] with z hzU hξz
          have hξz_ev : ξ =ᶠ[𝓝 z] ξ_c ∘ φ_fun := by
            filter_upwards [hU_open.mem_nhds hzU] with w hw
            simp only [ξ, hw, ↓reduceDIte, Function.comp_apply]
            rfl
          have hφz_at := hφ_smooth.contMDiffAt (hU_open.mem_nhds hzU)
          have hdz : mvfderiv I ξ z =
              (fderiv ℝ ξ_c (φ_fun z)).comp (mvfderiv I φ_fun z) := by
            rw [hξz_ev.mvfderiv_eq]
            exact mvfderiv_comp_fderiv I (g := ξ_c) (f := φ_fun) (x := z)
              (hξz.differentiableAt (by norm_num)) (hφz_at.mdifferentiableAt (by simp))
          rw [hdz, ContinuousLinearMap.comp_apply, hdφ_coordVec z hzU q]
        rw [hev_inner.mvfderiv_eq]
        have hfderiv_diff : DifferentiableAt ℝ (fun w => fderiv ℝ ξ_c w (stdBasis q)) y :=
          ((hξ_c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
            (differentiableAt_const _)
        have hchain := mvfderiv_comp_fderiv I
          (g := fun w => fderiv ℝ ξ_c w (stdBasis q)) (f := φ_fun) (x := x)
          (by rw [hφx]; exact hfderiv_diff) (hφ_at.mdifferentiableAt (by simp))
        have hstep : mvfderiv I (fun z => fderiv ℝ ξ_c (φ_fun z) (stdBasis q)) x (coordVec p x) =
            fderiv ℝ (fun w => fderiv ℝ ξ_c w (stdBasis q)) y (mvfderiv I φ_fun x (coordVec p x)) := by
          have h := DFunLike.congr_fun hchain (coordVec p x)
          rwa [hφx] at h
        rw [hstep, hdφ_coordVec x hxU p]
        have heval_fd : HasFDerivAt (fun w => fderiv ℝ ξ_c w (stdBasis q))
            ((ContinuousLinearMap.apply ℝ ℝ (stdBasis q)).comp (fderiv ℝ (fderiv ℝ ξ_c) y)) y :=
          (ContinuousLinearMap.apply ℝ ℝ (stdBasis q)).hasFDerivAt.comp y
            ((hξ_c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        exact DFunLike.congr_fun heval_fd.fderiv (stdBasis p)
      -- Term 2: `mvfderiv I ξ x ((∇_{coordVec p} coordVec q) x) = ∑ r, Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)`.
      have hterm2 : mvfderiv I ξ x (leviCivitaConnection I M (coordVec q) x (coordVec p x)) =
          ∑ r : Fin n, Γ y p q r * fderiv ℝ ξ_c y (stdBasis r) := by
        rw [show mvfderiv I ξ x = (fderiv ℝ ξ_c y).comp (mvfderiv I φ_fun x) from hderiv_eq,
          ContinuousLinearMap.comp_apply]
        let v := mvfderiv I φ_fun x (leviCivitaConnection I M (coordVec q) x (coordVec p x))
        change fderiv ℝ ξ_c y v = _
        conv_lhs => rw [euclidean_eq_sum_stdBasis v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hterm1, hterm2]

/-- **Genuine `RiemannianManifold` instance for EVERY smooth finite-dimensional Mathlib / TauCeti
Riemannian manifold `(M, g, ∇_LC)`**.
Uses Gerhardt's sign convention `Rm(i, j, k, l) = R_LC(i, j, l, k)` so constant sectional curvature
`τ` satisfies `Rm(i, m, i, m) = τ` for `i ≠ m` (e.g., `+1` on `𝕊^n`, `-1` on `ℍ^n`). -/
def tauCetiRiemannianManifold : RiemannianManifold M n where
  Rm x i j k l :=
    (leviCivitaConnection I M).riemannCurvatureTensor x
      (tangentBasisAt I hn x i) (tangentBasisAt I hn x j)
      (tangentBasisAt I hn x l) (tangentBasisAt I hn x k)
  Rm_antisymm12 x i j k l :=
    (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x _ _ _ _
  Rm_antisymm34 x i j k l :=
    IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) x _ _ _ _
  Rm_pair_symm x i j k l := by
    have hswap := IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
      (torsion_leviCivitaConnection_eq_zero I) x
      (tangentBasisAt I hn x i) (tangentBasisAt I hn x j)
      (tangentBasisAt I hn x l) (tangentBasisAt I hn x k)
    have h1 := (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x
      (tangentBasisAt I hn x l) (tangentBasisAt I hn x k)
      (tangentBasisAt I hn x i) (tangentBasisAt I hn x j)
    have h2 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) x
      (tangentBasisAt I hn x k) (tangentBasisAt I hn x l)
      (tangentBasisAt I hn x i) (tangentBasisAt I hn x j)
    linarith
  IsSmoothFun f x := ContMDiffAt I 𝓘(ℝ) 2 f x
  grad f x i := mvfderiv I f x (tangentBasisAt I hn x i)
  hess f x := Matrix.of fun i j =>
    (hessian I f x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) +
      hessian I f x (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)) / 2
  hess_symm f x := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    ring
  isSmoothFun_zero _ := contMDiffAt_const
  grad_zero x i := by
    change mvfderiv I (fun _ => (0 : ℝ)) x _ = 0
    simp [mvfderiv_const]
  hess_zero x i j := by
    change (hessian I (fun _ => (0 : ℝ)) x _ _ + hessian I (fun _ => (0 : ℝ)) x _ _) / 2 = 0
    simp [hessian_const]
  chartAt := tauCetiLocalChart I hn

/-! ## 3. Genuine Smooth Symmetric `(0,2)`-Tensors, Ricci Identity, & Geodesic Parallel Calculus -/

variable (M) in
/-- A genuine smooth symmetric `(0,2)`-tensor on `(M, g, ∇_LC)`. -/
structure SmoothBilinSection where
  toFun : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (toFun y))
  symm : ∀ x u v, toFun x u v = toFun x v u

/-- Genuine 1st-order Codazzi condition for a smooth symmetric `(0,2)`-tensor `α` with respect to
the Levi-Civita connection `∇`: `(∇_w α)(u, v) = (∇_v α)(u, w)` for all `u, v, w ∈ T_x M`. -/
def IsLeviCivitaCodazzi (α : SmoothBilinSection I M) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    (leviCivitaConnection I M).derivBilinearTensor α.toFun x u v w =
      (leviCivitaConnection I M).derivBilinearTensor α.toFun x u w v

/-- Helper: differentiating any smooth bilinear form `B` along a radial geodesic `γ(s) = exp_{x₀}(s v)`
evaluated on two radially parallel vector fields `E_a(s), E_b(s)`. -/
theorem hasDerivAt_bilinear_along_radialParallel
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)))
    {x₀ : M} {U : Set (TangentSpace I x₀)} (hN : IsNormalDomain I M x₀ U)
    (b₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (v : TangentSpace I x₀) {l r : ℝ} (hlr : l ≤ r)
    (hseg : ∀ s ∈ Set.Icc l r, s • v ∈ U)
    (a c : TangentSpace I x₀) {t : ℝ} (ht : t ∈ Set.Icc l r) :
    HasDerivAt
      (fun s => B (riemannianExp I M x₀ (s • v))
        (hN.radialParallelLinearMap b₀ v hlr hseg s a)
        (hN.radialParallelLinearMap b₀ v hlr hseg s c))
      ((leviCivitaConnection I M).bilinear B (riemannianExp I M x₀ (t • v))
        (curveVelocity I (fun s => riemannianExp I M x₀ (s • v)) t)
        (hN.radialParallelLinearMap b₀ v hlr hseg t a)
        (hN.radialParallelLinearMap b₀ v hlr hseg t c)) t := by
  let γ : ℝ → M := fun s => riemannianExp I M x₀ (s • v)
  let P : ∀ (_ : TangentSpace I x₀) (s : ℝ), TangentSpace I (γ s) := fun w s =>
    hN.radialParallelLinearMap b₀ v hlr hseg s w
  change HasDerivAt (fun s => B (γ s) (P a s) (P c s))
    ((leviCivitaConnection I M).bilinear B (γ t) (curveVelocity I γ t) (P a t) (P c t)) t
  set cov := leviCivitaConnection I M
  have htU : t • v ∈ U := hseg t ht
  have hqt : γ t ∈ riemannianExp I M x₀ '' U := Set.mem_image_of_mem _ htU
  -- Extend the normal orthonormal frame near `γ t` to globally smooth vector fields `e_p`.
  have hext (p : Fin n) := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    isCompact_singleton
    (by rw [nhdsSet_singleton]; exact hN.isOpen_image.mem_nhds hqt)
    (hN.contMDiffOn_normalOrthonormalFrame b₀ p)
  choose e he_eq _ using hext
  simp only [nhdsSet_singleton] at he_eq
  -- Radial curve regularity at `t`.
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => s • v) := contDiff_id.smul contDiff_const
  have hγ_sm : ContMDiffAt 𝓘(ℝ) I ∞ γ t :=
    ContMDiffAt.comp (f := fun s : ℝ => s • v) (g := riemannianExp I M x₀) t
      (contMDiffAt_riemannianExp (hN.subset_expDomain htU)) hlin.contMDiff.contMDiffAt
  have hγ_md : MDiffAt γ t := hγ_sm.mdifferentiableAt (by simp)
  -- Coefficients `coeff w p s = ⟪b₀ p, radialParallelCoefficients ... s w⟫_ℝ`.
  let coeff (w : TangentSpace I x₀) (p : Fin n) (s : ℝ) : ℝ :=
    ⟪b₀ p, hN.radialParallelCoefficients b₀ v hlr hseg s w⟫_ℝ
  let coeff' (w : TangentSpace I x₀) (p : Fin n) : ℝ :=
    ⟪b₀ p, -b₀.normalFrameConnectionOperator (U := U) v (γ t)
      (hN.radialParallelCoefficients b₀ v hlr hseg t w)⟫_ℝ
  have hcoeff_deriv (w : TangentSpace I x₀) (p : Fin n) :
      HasDerivAt (coeff w p) (coeff' w p) t :=
    (innerSL ℝ (b₀ p)).hasFDerivAt.comp_hasDerivAt t
      (hN.hasDerivAt_radialParallelCoefficients_apply b₀ v hlr hseg w ht)
  -- Smoothness of `z ↦ B z (e p z) (e q z)` and its derivative along `γ` at `t`.
  have hBpq_deriv (p q : Fin n) :
      HasDerivAt (fun s => B (γ s) (e p (γ s)) (e q (γ s)))
        (cov.bilinear B (γ t) (curveVelocity I γ t) (e p (γ t)) (e q (γ t)) +
          B (γ t) (cov (e p) (γ t) (curveVelocity I γ t)) (e q (γ t)) +
          B (γ t) (e p (γ t)) (cov (e q) (γ t) (curveVelocity I γ t))) t := by
    have hpair : MDiffAt (fun z => B z (e p z) (e q z)) (γ t) :=
      (hB.mdifferentiableAt (by simp)).clm_bundle_apply₂_trivial
        ((e p).contMDiff.mdifferentiableAt (by simp))
        ((e q).contMDiff.mdifferentiableAt (by simp))
    have hcomp := hasDerivAt_comp_curve hpair (hasMFDerivAt_curveVelocity hγ_md)
    have hcov_pair := cov.bilinear_apply (hB.mdifferentiableAt (by simp))
      (curveVelocity I γ t) (e p (γ t)) (e q (γ t))
    have hdb := cov.derivBilinearTensor_apply
      (fun {σ τ} hσ hτ => (hB.mdifferentiableAt (by simp)).clm_bundle_apply₂_trivial hσ hτ)
      ((e p).contMDiff.mdifferentiableAt (by simp))
      ((e q).contMDiff.mdifferentiableAt (by simp))
      (curveVelocity I γ t)
    refine hcomp.congr_deriv ?_
    rw [hcov_pair, hdb]
    ring
  -- Near `t`, `B (γ s) (P a s) (P c s) = ∑ p q, coeff a p s * coeff c q s * B (γ s) (e p (γ s)) (e q (γ s))`.
  have hev_eq : (fun s => B (γ s) (P a s) (P c s)) =ᶠ[𝓝 t]
      fun s => ∑ p : Fin n, ∑ q : Fin n,
        coeff a p s * coeff c q s * B (γ s) (e p (γ s)) (e q (γ s)) := by
    have hnear : ∀ᶠ s in 𝓝 t, ∀ p : Fin n, e p (γ s) = normalOrthonormalFrame I M x₀ U b₀ p (γ s) :=
      Filter.eventually_all.2 fun p => hγ_md.continuousAt.tendsto.eventually (he_eq p)
    filter_upwards [hnear] with s hs
    have hPa : P a s = ∑ p : Fin n, coeff a p s • e p (γ s) := by
      simp only [P, hN.radialParallelLinearMap_apply, OrthonormalBasis.normalFrameExpansion_apply, coeff]
      refine Finset.sum_congr rfl fun p _ => by rw [hs p]
    have hPc : P c s = ∑ q : Fin n, coeff c q s • e q (γ s) := by
      simp only [P, hN.radialParallelLinearMap_apply, OrthonormalBasis.normalFrameExpansion_apply, coeff]
      refine Finset.sum_congr rfl fun q _ => by rw [hs q]
    rw [hPa, hPc, bilin_sum_sum]
  -- Differentiate the finite sum term by term.
  have hsum_deriv : HasDerivAt
      (fun s => ∑ p : Fin n, ∑ q : Fin n,
        coeff a p s * coeff c q s * B (γ s) (e p (γ s)) (e q (γ s)))
      (∑ p : Fin n, ∑ q : Fin n,
        ((coeff' a p * coeff c q t + coeff a p t * coeff' c q) * B (γ t) (e p (γ t)) (e q (γ t)) +
          coeff a p t * coeff c q t *
            (cov.bilinear B (γ t) (curveVelocity I γ t) (e p (γ t)) (e q (γ t)) +
              B (γ t) (cov (e p) (γ t) (curveVelocity I γ t)) (e q (γ t)) +
              B (γ t) (e p (γ t)) (cov (e q) (γ t) (curveVelocity I γ t))))) t := by
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
    have h12 := (hcoeff_deriv a p).mul (hcoeff_deriv c q)
    exact h12.mul (hBpq_deriv p q)
  -- Key vanishing: `∑ p, (coeff' w p • e p (γ t) + coeff w p t • cov (e p) (γ t) (γ'(t))) = 0`
  -- because `P w` is parallel at `t` (`alongCurve_radialParallel_eq_zero`)!
  have hpar_zero : ∀ w : TangentSpace I x₀,
      ∑ p : Fin n, (coeff' w p • e p (γ t) + coeff w p t • cov (e p) (γ t) (curveVelocity I γ t)) = 0 := by
    intro w
    have hpar := hN.alongCurve_radialParallel_eq_zero b₀ v hlr hseg w ht
    have hframe_eq : ∀ p : Fin n,
        alongCurve cov γ (fun s => normalOrthonormalFrame I M x₀ U b₀ p (γ s)) t =
          cov (e p) (γ t) (curveVelocity I γ t) := by
      intro p
      have hfp_md : MDiffAt (T% (normalOrthonormalFrame I M x₀ U b₀ p)) (γ t) :=
        ((hN.contMDiffOn_normalOrthonormalFrame b₀ p).contMDiffAt
          (hN.isOpen_image.mem_nhds hqt)).mdifferentiableAt (by simp)
      rw [alongCurve_pullback cov γ _ (hasMFDerivAt_curveVelocity hγ_md) hfp_md]
      have heq_cov := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hfp_md ((e p).contMDiff.mdifferentiableAt (by simp))
        Filter.univ_mem ((he_eq p).mono fun z hz => hz.symm)
      rw [heq_cov]
    have hecoord (p : Fin n) : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (fun s => normalOrthonormalFrame I M x₀ U b₀ p (γ s)) (γ t)) t :=
      differentiableAt_sectionCoord γ _
        ((((hN.contMDiffOn_normalOrthonormalFrame b₀ p).contMDiffAt
          (hN.isOpen_image.mem_nhds hqt)).mdifferentiableAt (by simp)).comp t hγ_md)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hterm (p : Fin n) : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ
          (fun s => coeff w p s • normalOrthonormalFrame I M x₀ U b₀ p (γ s)) (γ t)) t := by
      rw [sectionCoord_fun_smul]
      exact (hcoeff_deriv w p).differentiableAt.smul (hecoord p)
    have hexp : (fun s => b₀.normalFrameExpansion (U := U) (γ s)
        (hN.radialParallelCoefficients b₀ v hlr hseg s w)) =
        fun s => ∑ p : Fin n, coeff w p s • normalOrthonormalFrame I M x₀ U b₀ p (γ s) := by
      funext s; exact b₀.normalFrameExpansion_apply (γ s) _
    rw [hexp, alongCurve_sum _ _ Finset.univ _ (fun p _ => hterm p)] at hpar
    rw [← hpar]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [alongCurve_smul _ _ _ _ (hcoeff_deriv w p).differentiableAt (hecoord p),
      (hcoeff_deriv w p).deriv, hframe_eq p, (he_eq p).self_of_nhds]
  -- Simplify the derivative sum using `hpar_zero a`, `hpar_zero c`, and expansion of `P a t`, `P c t`.
  have hPa_t : P a t = ∑ p : Fin n, coeff a p t • e p (γ t) := by
    simp only [P, hN.radialParallelLinearMap_apply, OrthonormalBasis.normalFrameExpansion_apply, coeff]
    refine Finset.sum_congr rfl fun p _ => by rw [(he_eq p).self_of_nhds]
  have hPc_t : P c t = ∑ q : Fin n, coeff c q t • e q (γ t) := by
    simp only [P, hN.radialParallelLinearMap_apply, OrthonormalBasis.normalFrameExpansion_apply, coeff]
    refine Finset.sum_congr rfl fun q _ => by rw [(he_eq q).self_of_nhds]
  refine (hsum_deriv.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hterm_A :
      ∑ p : Fin n, ∑ q : Fin n,
        (coeff' a p * coeff c q t * B (γ t) (e p (γ t)) (e q (γ t)) +
          coeff a p t * coeff c q t * B (γ t) (cov (e p) (γ t) (curveVelocity I γ t)) (e q (γ t))) = 0 := by
    have h1 : B (γ t)
        (∑ p : Fin n, (coeff' a p • e p (γ t) + coeff a p t • cov (e p) (γ t) (curveVelocity I γ t)))
        (P c t) = 0 := by
      rw [hpar_zero a, map_zero, clm_zero_apply]
    have hL : B (γ t)
        (∑ p : Fin n, (coeff' a p • e p (γ t) + coeff a p t • cov (e p) (γ t) (curveVelocity I γ t))) =
        ∑ p : Fin n, (coeff' a p • B (γ t) (e p (γ t)) +
          coeff a p t • B (γ t) (cov (e p) (γ t) (curveVelocity I γ t))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [map_add, map_smul, map_smul]
    rw [← h1, hL, clm_sum_apply, hPc_t]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [clm_add_apply, clm_smul_apply, clm_smul_apply, smul_eq_mul, smul_eq_mul,
      map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hterm_C :
      ∑ p : Fin n, ∑ q : Fin n,
        (coeff a p t * coeff' c q * B (γ t) (e p (γ t)) (e q (γ t)) +
          coeff a p t * coeff c q t * B (γ t) (e p (γ t)) (cov (e q) (γ t) (curveVelocity I γ t))) = 0 := by
    have h1 : B (γ t) (P a t)
        (∑ q : Fin n, (coeff' c q • e q (γ t) + coeff c q t • cov (e q) (γ t) (curveVelocity I γ t))) = 0 := by
      rw [hpar_zero c, map_zero]
    have hL : B (γ t) (P a t) = ∑ p : Fin n, coeff a p t • B (γ t) (e p (γ t)) := by
      rw [hPa_t, map_sum]
      refine Finset.sum_congr rfl fun p _ => map_smul (B (γ t)) _ _
    rw [← h1, hL, clm_sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [clm_smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hterm_main :
      ∑ p : Fin n, ∑ q : Fin n,
        coeff a p t * coeff c q t * cov.bilinear B (γ t) (curveVelocity I γ t) (e p (γ t)) (e q (γ t)) =
      cov.bilinear B (γ t) (curveVelocity I γ t) (P a t) (P c t) := by
    rw [hPa_t, hPc_t, bilin_sum_sum]
  have hsplit :
      (∑ p : Fin n, ∑ q : Fin n,
        ((coeff' a p * coeff c q t + coeff a p t * coeff' c q) * B (γ t) (e p (γ t)) (e q (γ t)) +
          coeff a p t * coeff c q t *
            (cov.bilinear B (γ t) (curveVelocity I γ t) (e p (γ t)) (e q (γ t)) +
              B (γ t) (cov (e p) (γ t) (curveVelocity I γ t)) (e q (γ t)) +
              B (γ t) (e p (γ t)) (cov (e q) (γ t) (curveVelocity I γ t))))) =
      (∑ p : Fin n, ∑ q : Fin n,
        coeff a p t * coeff c q t * cov.bilinear B (γ t) (curveVelocity I γ t) (e p (γ t)) (e q (γ t))) +
      (∑ p : Fin n, ∑ q : Fin n,
        (coeff' a p * coeff c q t * B (γ t) (e p (γ t)) (e q (γ t)) +
          coeff a p t * coeff c q t * B (γ t) (cov (e p) (γ t) (curveVelocity I γ t)) (e q (γ t)))) +
      (∑ p : Fin n, ∑ q : Fin n,
        (coeff a p t * coeff' c q * B (γ t) (e p (γ t)) (e q (γ t)) +
          coeff a p t * coeff c q t * B (γ t) (e p (γ t)) (cov (e q) (γ t) (curveVelocity I γ t)))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit, hterm_main, hterm_A, hterm_C, add_zero, add_zero]

/-- Convert ANY genuine smooth symmetric `(0,2)`-tensor `α` on `(M, g, ∇_LC)` into a
`SmoothSymTensor (tauCetiRiemannianManifold I hn)`, proving the Ricci commutation identity,
local orthonormal-gauge continuity, and parallel-frame geodesic Peano-2 calculus directly from
Mathlib and TauCeti! -/
def SmoothBilinSection.toSmoothSymTensor (α : SmoothBilinSection I M) :
    SmoothSymTensor (tauCetiRiemannianManifold (M := M) I hn) where
  val x := Matrix.of fun a b =>
    α.toFun x (tangentBasisAt I hn x a) (tangentBasisAt I hn x b)
  val_symm x := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact α.symm x _ _
  local_frame_cont x₀ := by
    classical
    obtain ⟨R, hR_pos, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
    let U := riemannianExp I M x₀ '' Metric.ball 0 R
    let b₀ := tangentBasisAt I hn x₀
    let E_frame : Fin n → Π z : M, TangentSpace I z :=
      fun a => normalOrthonormalFrame I M x₀ (Metric.ball 0 R) b₀ a
    let Q : M → Matrix (Fin n) (Fin n) ℝ := fun x =>
      if hx : x ∈ U then
        basisTransitionMat (tangentBasisAt I hn x)
          (OrthonormalBasis.mk (hN.orthonormal_normalOrthonormalFrame b₀ hx)
            ((hN.isLocalFrameOn_normalOrthonormalFrame b₀).generating hx))
      else 1
    refine ⟨U, hN.isOpen_image, hN.self_mem_image, Q, ?_, ?_⟩
    · intro x hx
      simp only [Q, hx, ↓reduceDIte]
      exact ⟨basisTransitionMat_transpose_mul _ _, basisTransitionMat_mul_transpose _ _⟩
    · -- On `U`, `rotMat (Q x) (val x) a b = α.toFun x (E_frame a x) (E_frame b x)`!
      have hcont_entry : ∀ a b : Fin n,
          ContinuousOn (fun x => α.toFun x (E_frame a x) (E_frame b x)) U := fun a b =>
        ((α.smooth.contMDiffOn).clm_bundle_apply₂_trivial
          (hN.contMDiffOn_normalOrthonormalFrame b₀ a)
          (hN.contMDiffOn_normalOrthonormalFrame b₀ b)).continuousOn
      have hmat_cont : ContinuousOn (fun x => Matrix.of fun a b => α.toFun x (E_frame a x) (E_frame b x)) U := by
        change ContinuousOn (fun x a b => α.toFun x (E_frame a x) (E_frame b x)) U
        rw [continuousOn_pi]
        intro a
        rw [continuousOn_pi]
        intro b
        exact hcont_entry a b
      refine hmat_cont.congr fun x hx => ?_
      ext a b
      rw [rotMat_apply]
      simp only [Matrix.of_apply, Q, hx, ↓reduceDIte]
      let be := OrthonormalBasis.mk (hN.orthonormal_normalOrthonormalFrame b₀ hx)
        ((hN.isLocalFrameOn_normalOrthonormalFrame b₀).generating hx)
      have hbe_eq : ∀ c : Fin n, be c = E_frame c x := fun c => by
        simp only [be, OrthonormalBasis.coe_mk]; rfl
      have hEa : E_frame a x = ∑ p : Fin n, basisTransitionMat (tangentBasisAt I hn x) be p a •
          tangentBasisAt I hn x p := by
        rw [← hbe_eq a]; exact (sum_basisTransitionMat_smul (tangentBasisAt I hn x) be a).symm
      have hEb : E_frame b x = ∑ q : Fin n, basisTransitionMat (tangentBasisAt I hn x) be q b •
          tangentBasisAt I hn x q := by
        rw [← hbe_eq b]; exact (sum_basisTransitionMat_smul (tangentBasisAt I hn x) be b).symm
      calc
        ∑ p : Fin n, ∑ q : Fin n,
            basisTransitionMat (tangentBasisAt I hn x) be p a *
              basisTransitionMat (tangentBasisAt I hn x) be q b *
              α.toFun x (tangentBasisAt I hn x p) (tangentBasisAt I hn x q)
            = α.toFun x
                (∑ p : Fin n, basisTransitionMat (tangentBasisAt I hn x) be p a • tangentBasisAt I hn x p)
                (∑ q : Fin n, basisTransitionMat (tangentBasisAt I hn x) be q b • tangentBasisAt I hn x q) := by
              rw [bilin_sum_sum]
        _ = α.toFun x (E_frame a x) (E_frame b x) := by rw [← hEa, ← hEb]
  deriv1 x a b c :=
    (leviCivitaConnection I M).derivBilinearTensor α.toFun x
      (tangentBasisAt I hn x a) (tangentBasisAt I hn x b) (tangentBasisAt I hn x c)
  deriv1_symm12 x a b c :=
    congrArg (fun L => L (tangentBasisAt I hn x c))
      ((leviCivitaConnection I M).derivBilinearTensor_apply_comm (x := x) α.symm _ _)
  deriv2 x a b c d :=
    (leviCivitaConnection I M).bilinear.secondCovariantDerivative (leviCivitaConnection I M)
      α.toFun x (tangentBasisAt I hn x d) (tangentBasisAt I hn x c)
      (tangentBasisAt I hn x a) (tangentBasisAt I hn x b)
  deriv2_symm12 x a b c d :=
    (leviCivitaConnection I M).secondCovariantDerivative_bilinear_apply_tensor_slots_comm
      (leviCivitaConnection I M) α.symm x _ _ _ _
  ricci_comm x a b c d := by
    set cov := leviCivitaConnection I M
    let bx := tangentBasisAt I hn x
    have htf : cov.IsTorsionFree :=
      (isTorsionFree_iff_torsion_eq_zero cov).2 (torsion_leviCivitaConnection_eq_zero I)
    have hric := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ => B (bx a) (bx b))
      (cov.bilinear.secondCovariantDerivative_sub_swap_of_isTorsionFree
        cov htf α.smooth x (bx d) (bx c))
    simp only [clm_sub_apply, cov.curvatureTensor_bilinear_apply] at hric
    rw [hric]
    -- Expand `α(R(d, c) a, b)` and `α(a, R(d, c) b)` in orthonormal basis `bx`!
    have hexp1 : -α.toFun x (cov.curvatureTensor x (bx d) (bx c) (bx a)) (bx b) =
        ∑ p : Fin n, (tauCetiRiemannianManifold (M := M) I hn).Rm x p a c d * α.toFun x (bx p) (bx b) := by
      conv_lhs => rw [← bx.sum_repr' (cov.curvatureTensor x (bx d) (bx c) (bx a))]
      rw [map_sum, clm_sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, clm_smul_apply, smul_eq_mul,
        show ⟪bx p, cov.curvatureTensor x (bx d) (bx c) (bx a)⟫_ℝ =
          cov.riemannCurvatureTensor x (bx d) (bx c) (bx a) (bx p) by
            rw [riemannCurvatureTensor_apply, real_inner_comm]]
      have hsym : -cov.riemannCurvatureTensor x (bx d) (bx c) (bx a) (bx p) =
          cov.riemannCurvatureTensor x (bx p) (bx a) (bx d) (bx c) := by
        have h1 := cov.riemannCurvatureTensor_antisymm_first x (bx d) (bx c) (bx a) (bx p)
        have h2 := IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov
          (isMetricCompatible_leviCivitaConnection I)
          (torsion_leviCivitaConnection_eq_zero I) x (bx c) (bx d) (bx a) (bx p)
        have h3 := cov.riemannCurvatureTensor_antisymm_first x (bx a) (bx p) (bx c) (bx d)
        have h4 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov
          (isMetricCompatible_leviCivitaConnection I)
          x (bx p) (bx a) (bx c) (bx d)
        linarith
      simp only [tauCetiRiemannianManifold]
      linear_combination α.toFun x (bx p) (bx b) * hsym
    have hexp2 : -α.toFun x (bx a) (cov.curvatureTensor x (bx d) (bx c) (bx b)) =
        ∑ p : Fin n, (tauCetiRiemannianManifold (M := M) I hn).Rm x p b c d * α.toFun x (bx p) (bx a) := by
      rw [α.symm x (bx a)]
      conv_lhs => rw [← bx.sum_repr' (cov.curvatureTensor x (bx d) (bx c) (bx b))]
      rw [map_sum, clm_sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, clm_smul_apply, smul_eq_mul,
        show ⟪bx p, cov.curvatureTensor x (bx d) (bx c) (bx b)⟫_ℝ =
          cov.riemannCurvatureTensor x (bx d) (bx c) (bx b) (bx p) by
            rw [riemannCurvatureTensor_apply, real_inner_comm]]
      have hsym : -cov.riemannCurvatureTensor x (bx d) (bx c) (bx b) (bx p) =
          cov.riemannCurvatureTensor x (bx p) (bx b) (bx d) (bx c) := by
        have h1 := cov.riemannCurvatureTensor_antisymm_first x (bx d) (bx c) (bx b) (bx p)
        have h2 := IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov
          (isMetricCompatible_leviCivitaConnection I)
          (torsion_leviCivitaConnection_eq_zero I) x (bx c) (bx d) (bx b) (bx p)
        have h3 := cov.riemannCurvatureTensor_antisymm_first x (bx b) (bx p) (bx c) (bx d)
        have h4 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov
          (isMetricCompatible_leviCivitaConnection I)
          x (bx p) (bx b) (bx c) (bx d)
        linarith
      simp only [tauCetiRiemannianManifold]
      linear_combination α.toFun x (bx p) (bx a) * hsym
    simp only [Matrix.of_apply]
    linarith
  geodesic_peano2 x₀ Q hQ hQ' i := by
    set cov := leviCivitaConnection I M
    let b₀ := tangentBasisAt I hn x₀
    let v₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀) := rotateBasis b₀ Q hQ
    obtain ⟨R, hR_pos, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
    let δ : ℝ := R / 2
    have hδ_pos : 0 < δ := half_pos hR_pos
    have hseg : ∀ s ∈ Set.Icc (-δ) δ, s • v₀ i ∈ Metric.ball (0 : TangentSpace I x₀) R := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, v₀.orthonormal.1 i, mul_one]
      have habs : |s| ≤ δ := abs_le.mpr hs
      have hδ_lt : δ < R := half_lt_self hR_pos
      linarith
    have hneg_lt : -δ < δ := by linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
    let γ : ℝ → M := fun s => riemannianExp I M x₀ (s • v₀ i)
    let P : ∀ (_ : TangentSpace I x₀) (s : ℝ), TangentSpace I (γ s) := fun w s =>
      hN.radialParallelLinearMap b₀ (v₀ i) hneg_lt.le hseg s w
    -- Orthonormal basis along `γ s` for `s ∈ [-δ, δ]`.
    have hP_orth : ∀ s ∈ Set.Icc (-δ) δ, Orthonormal ℝ (fun a : Fin n => P (v₀ a) s) := by
      intro s hs
      rw [orthonormal_iff_ite]
      intro a b
      have hin := hN.inner_radialParallel b₀ (v₀ i) hneg_lt hseg h0_mem (v₀ a) (v₀ b) hs
      simpa only [P, hN.radialParallelLinearMap_apply, orthonormal_iff_ite.mp v₀.orthonormal a b] using hin
    let P_basis : ∀ s ∈ Set.Icc (-δ) δ, OrthonormalBasis (Fin n) ℝ (TangentSpace I (γ s)) :=
      fun s hs =>
        OrthonormalBasis.mk (hP_orth s hs)
          (((hP_orth s hs).linearIndependent.span_eq_top_of_card_eq_finrank' (by
            rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, hn])).ge)
    -- Define `A s` via parallel frame on `[-δ, δ]` and canonical frame outside.
    let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
      if _hs : s ∈ Set.Icc (-δ) δ then
        Matrix.of fun a b => α.toFun (γ s) (P (v₀ a) s) (P (v₀ b) s)
      else
        Matrix.of fun a b => α.toFun (γ s) (tangentBasisAt I hn (γ s) a) (tangentBasisAt I hn (γ s) b)
    -- Basic properties of `γ` near `0`.
    have hlin : ContDiff ℝ ∞ (fun s : ℝ => s • v₀ i) := contDiff_id.smul contDiff_const
    have hγ_sm_at : ∀ s ∈ Set.Icc (-δ) δ, ContMDiffAt 𝓘(ℝ) I ∞ γ s := fun s hs =>
      ContMDiffAt.comp (f := fun s : ℝ => s • v₀ i) (g := riemannianExp I M x₀) s
        (contMDiffAt_riemannianExp (hN.subset_expDomain (hseg s hs))) hlin.contMDiff.contMDiffAt
    have hγ_cont0 : ContinuousAt γ 0 := (hγ_sm_at 0 h0_mem).continuousAt
    have hγ0 : γ 0 = x₀ := by simp [γ]
    -- At `s = 0`, `P w 0 = w` (after transport along `γ 0 = x₀`).
    have hP0_val : ∀ (B0 : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (w₁ w₂ : TangentSpace I x₀),
        B0 (γ 0) (P w₁ 0) (P w₂ 0) = B0 x₀ w₁ w₂ := by
      intro B0 w₁ w₂
      have h0eq : (0 : ℝ) • v₀ i = 0 := zero_smul ℝ _
      have h1 : ∀ w : TangentSpace I x₀,
          (hN.radialParallelLinearMap b₀ (v₀ i) hneg_lt.le hseg 0 w) =
            b₀.normalFrameExpansion (U := Metric.ball 0 R) (riemannianExp I M x₀ (0 • v₀ i)) w := by
        intro w
        rw [hN.radialParallelLinearMap_apply, hN.radialParallelCoefficients_zero]
        rfl
      simp only [P, h1]
      have hgen : ∀ (q : M) (hq : q = x₀),
          B0 q (b₀.normalFrameExpansion (U := Metric.ball 0 R) q w₁)
            (b₀.normalFrameExpansion (U := Metric.ball 0 R) q w₂) =
          B0 x₀ w₁ w₂ := by
        rintro _ rfl
        simp only [hN.normalFrameExpansion_self]
      exact hgen (riemannianExp I M x₀ ((0 : ℝ) • v₀ i)) (by simp [h0eq])
    have hA0_eq : A 0 = rotMat Q (Matrix.of fun p q => α.toFun x₀ (b₀ p) (b₀ q)) := by
      ext a b
      simp only [A, h0_mem, ↓reduceDIte, Matrix.of_apply, hP0_val α.toFun (v₀ a) (v₀ b), rotMat_apply]
      simp only [v₀, rotateBasis_apply]
      exact bilin_sum_sum Finset.univ Finset.univ (α.toFun x₀) _ _ _ _
    -- Smooth extension `W` of the radial velocity `normalCoordinateField (v₀ i)` near `x₀`!
    obtain ⟨W, hW_eq, _⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
      isCompact_singleton
      (by rw [nhdsSet_singleton]; exact hN.isOpen_image.mem_nhds hN.self_mem_image)
      (hN.contMDiffOn_normalCoordinateField (v₀ i))
    simp only [nhdsSet_singleton] at hW_eq
    have hW0 : W x₀ = v₀ i := by
      rw [hW_eq.self_of_nhds, hN.normalCoordinateField_self]
    have hcovW0 : cov W x₀ = 0 := by
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (W.contMDiff.mdifferentiableAt (by simp))
        (hN.mdifferentiableAt_normalCoordinateField (v₀ i) hN.self_mem_image)
        Filter.univ_mem hW_eq]
      exact hN.leviCivitaConnection_normalCoordinateField_self (v₀ i)
    -- Smooth bilinear tensor `B₁ y := cov.bilinear α.toFun y (W y)`.
    let B₁ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      fun y => cov.bilinear α.toFun y (W y)
    have hB₁_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B₁ y)) :=
      CovariantDerivative.contMDiff_apply cov.bilinear W.contMDiff (by simpa using α.smooth)
    -- Helper: `A s a b` equals `α.toFun (γ s) (P (v₀ a) s) (P (v₀ b) s)` near `0`,
    -- and its first derivative near `0` equals `B₁ (γ s) (P (v₀ a) s) (P (v₀ b) s)`!
    have hIoo_mem : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) :=
      IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
    have hA_peano : ∀ a b : Fin n,
        HasPeano2At (fun s => A s a b) (A 0 a b)
          (rotTensor3 Q (fun p q r => cov.derivBilinearTensor α.toFun x₀ (b₀ p) (b₀ q) (b₀ r)) a b i)
          (rotTensor4 Q (fun p q r s' =>
            cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) a b i i) := by
      intro a b
      let f : ℝ → ℝ := fun s => α.toFun (γ s) (P (v₀ a) s) (P (v₀ b) s)
      let f' : ℝ → ℝ := fun s => B₁ (γ s) (P (v₀ a) s) (P (v₀ b) s)
      have hf_eq_A : (fun s => A s a b) =ᶠ[𝓝 (0 : ℝ)] f := by
        filter_upwards [hIoo_mem] with s hs
        simp only [A, Set.Ioo_subset_Icc_self hs, ↓reduceDIte, Matrix.of_apply, f]
      have hf_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s := by
        have hW_γ : ∀ᶠ s in 𝓝 (0 : ℝ),
            W (γ s) = normalCoordinateField I M x₀ (Metric.ball 0 R) (v₀ i) (γ s) :=
          hγ_cont0.tendsto.eventually (by rwa [hγ0])
        filter_upwards [hIoo_mem, hW_γ] with s hs hWs
        have hsIcc : s ∈ Set.Icc (-δ) δ := Set.Ioo_subset_Icc_self hs
        have hd := hasDerivAt_bilinear_along_radialParallel I α.toFun α.smooth hN b₀ (v₀ i)
          hneg_lt.le hseg (v₀ a) (v₀ b) hsIcc
        have hvel : curveVelocity I (fun r => riemannianExp I M x₀ (r • v₀ i)) s = W (γ s) := by
          rw [hWs]
          exact hN.curveVelocity_riemannianExp_smul_eq_normalCoordinateField (hseg s hsIcc)
        exact hd.congr_deriv (by simp only [f', B₁, γ, P, cov, hvel])
      have hf'0 : f' 0 = rotTensor3 Q (fun p q r => cov.derivBilinearTensor α.toFun x₀ (b₀ p) (b₀ q) (b₀ r)) a b i := by
        have h1 : f' 0 = cov.bilinear α.toFun x₀ (v₀ i) (v₀ a) (v₀ b) := by
          change B₁ (γ 0) (P (v₀ a) 0) (P (v₀ b) 0) = _
          rw [hP0_val B₁ (v₀ a) (v₀ b)]
          simp only [B₁, hW0]
        rw [h1, cov.bilinear_apply (α.smooth.mdifferentiableAt (by simp))]
        simp only [v₀, rotateBasis_apply, rotTensor3]
        have hD1 : cov.derivBilinearTensor α.toFun x₀ (∑ p, Q p a • b₀ p) =
            ∑ p, Q p a • cov.derivBilinearTensor α.toFun x₀ (b₀ p) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ => map_smul _ _ _
        rw [hD1, clm_sum_apply, clm_sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [clm_smul_apply, clm_smul_apply, smul_eq_mul, bilin_sum_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hf'_deriv : HasDerivAt f'
          (rotTensor4 Q (fun p q r s' =>
            cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) a b i i) 0 := by
        have hd := hasDerivAt_bilinear_along_radialParallel I B₁ hB₁_sm hN b₀ (v₀ i)
          hneg_lt.le hseg (v₀ a) (v₀ b) h0_mem
        have hB1_val :
            cov.bilinear B₁ (riemannianExp I M x₀ ((0 : ℝ) • v₀ i))
              (curveVelocity I (fun r => riemannianExp I M x₀ (r • v₀ i)) 0)
              (P (v₀ a) 0) (P (v₀ b) 0) =
            cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (v₀ i) (v₀ i) (v₀ a) (v₀ b) := by
          have hvel0 : curveVelocity I (fun r => riemannianExp I M x₀ (r • v₀ i)) 0 =
              normalCoordinateField I M x₀ (Metric.ball 0 R) (v₀ i) (γ 0) :=
            hN.curveVelocity_riemannianExp_smul_eq_normalCoordinateField (hseg 0 h0_mem)
          rw [hvel0]
          have htmp : cov.bilinear B₁ (γ 0)
              (normalCoordinateField I M x₀ (Metric.ball 0 R) (v₀ i) (γ 0))
              (P (v₀ a) 0) (P (v₀ b) 0) =
              cov.bilinear B₁ x₀ (v₀ i) (v₀ a) (v₀ b) := by
            have h := hP0_val (fun y => cov.bilinear B₁ y (normalCoordinateField I M x₀ (Metric.ball 0 R) (v₀ i) y))
              (v₀ a) (v₀ b)
            simpa only [hN.normalCoordinateField_self] using h
          rw [htmp]
          have hsec := secondCovariantDerivative_apply cov.bilinear cov α.smooth x₀ W.contMDiff (v₀ i)
          have hsec_eval := congrArg (fun L : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ => L (v₀ a) (v₀ b)) hsec
          simp only [hW0, hcovW0, clm_zero_apply, map_zero, sub_zero] at hsec_eval
          exact hsec_eval.symm
        -- Expand `secondCovariantDerivative` in `b₀`!
        have hexp4 : cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (v₀ i) (v₀ i) (v₀ a) (v₀ b) =
            rotTensor4 Q (fun p q r s' =>
              cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) a b i i := by
          simp only [v₀, rotateBasis_apply, rotTensor4]
          have hS0 : cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (∑ s', Q s' i • b₀ s') =
              ∑ s', Q s' i • cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun s' _ => map_smul _ _ _
          rw [hS0, LinearMap.sum_apply, clm_sum_apply, clm_sum_apply]
          have hs1 : ∀ s' : Fin n,
              (Q s' i • cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s'))
                (∑ r, Q r i • b₀ r) (∑ p, Q p a • b₀ p) (∑ q, Q q b • b₀ q) =
              ∑ r, ∑ p, ∑ q, Q s' i * (Q r i * Q p a * Q q b *
                cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) := by
            intro s'
            rw [LinearMap.smul_apply, clm_smul_apply, clm_smul_apply, smul_eq_mul]
            have hR0 : cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (∑ r, Q r i • b₀ r) =
                ∑ r, Q r i • cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun r _ => map_smul _ _ _
            rw [hR0, clm_sum_apply, clm_sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [clm_smul_apply, clm_smul_apply, smul_eq_mul,
              bilin_sum_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          simp_rw [hs1]
          calc
            ∑ s', ∑ r, ∑ p, ∑ q, Q s' i * (Q r i * Q p a * Q q b *
                cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q))
                = ∑ s', ∑ p, ∑ q, ∑ r, Q p a * Q q b * Q r i * Q s' i *
                    cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q) := by
                  refine Finset.sum_congr rfl fun s' _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ p, ∑ q, ∑ r, ∑ s', Q p a * Q q b * Q r i * Q s' i *
                  cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        exact hd.congr_deriv (by rw [← hexp4, ← hB1_val])
      have hf_peano := HasPeano2At.of_hasDerivAt_eq hf_deriv hf'0 hf'_deriv
      -- Transfer `HasPeano2At` from `f` to `fun s => A s a b` using `hf_eq_A`.
      have hA0_f0 : A 0 a b = f 0 := hf_eq_A.self_of_nhds
      rw [hA0_f0]
      rw [HasPeano2At] at hf_peano ⊢
      exact hf_peano.congr' (hf_eq_A.mono fun s hs => by simp [hs]) (Filter.EventuallyEq.refl _ _)
    refine ⟨γ, A, hγ_cont0, hγ0, ?_, hA0_eq, ?_, hA_peano, ?_⟩
    · -- Orthogonal conjugation at every `s : ℝ`.
      intro s
      by_cases hs : s ∈ Set.Icc (-δ) δ
      · let bs := P_basis s hs
        let Rs := basisTransitionMat (tangentBasisAt I hn (γ s)) bs
        refine ⟨Rs, basisTransitionMat_transpose_mul _ _, basisTransitionMat_mul_transpose _ _, ?_⟩
        ext a b
        rw [rotMat_apply]
        simp only [A, hs, ↓reduceDIte, Matrix.of_apply]
        have hbs : ∀ c : Fin n, bs c = P (v₀ c) s := fun c => by
          simp only [bs, P_basis, OrthonormalBasis.coe_mk]
        have hPa : P (v₀ a) s = ∑ p : Fin n, Rs p a • tangentBasisAt I hn (γ s) p := by
          rw [← hbs a]; exact (sum_basisTransitionMat_smul (tangentBasisAt I hn (γ s)) bs a).symm
        have hPb : P (v₀ b) s = ∑ q : Fin n, Rs q b • tangentBasisAt I hn (γ s) q := by
          rw [← hbs b]; exact (sum_basisTransitionMat_smul (tangentBasisAt I hn (γ s)) bs b).symm
        rw [hPa, hPb, bilin_sum_sum]
      · refine ⟨1, by simp, by simp, ?_⟩
        simp only [A, hs, ↓reduceDIte, rotMat, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    · -- Continuity of `s ↦ A s a b` at `0`.
      intro a b
      have hpeano := hA_peano a b
      rw [HasPeano2At] at hpeano
      have hsq0 : Filter.Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)).tendsto
      have hrem0 : Filter.Tendsto (fun s : ℝ => A s a b - (A 0 a b +
          rotTensor3 Q (fun p q r => cov.derivBilinearTensor α.toFun x₀ (b₀ p) (b₀ q) (b₀ r)) a b i * s +
          rotTensor4 Q (fun p q r s' =>
            cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) a b i i / 2 * s ^ 2))
          (𝓝 0) (𝓝 0) :=
        Asymptotics.IsLittleO.tendsto_zero_of_tendsto hpeano hsq0
      have hpoly : Filter.Tendsto (fun s : ℝ => A 0 a b +
          rotTensor3 Q (fun p q r => cov.derivBilinearTensor α.toFun x₀ (b₀ p) (b₀ q) (b₀ r)) a b i * s +
          rotTensor4 Q (fun p q r s' =>
            cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) a b i i / 2 * s ^ 2)
          (𝓝 0) (𝓝 (A 0 a b)) := by
        have hc : Continuous (fun s : ℝ => A 0 a b +
            rotTensor3 Q (fun p q r => cov.derivBilinearTensor α.toFun x₀ (b₀ p) (b₀ q) (b₀ r)) a b i * s +
            rotTensor4 Q (fun p q r s' =>
              cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) a b i i / 2 * s ^ 2) := by
          fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      rw [ContinuousAt]
      simpa using hrem0.add hpoly
    · -- Geodesic Peano-2 expansion of any `C^2` scalar function `ξ` at `x₀`!
      intro ξ hξ_sm
      have hξ_c2 : ContMDiffAt I 𝓘(ℝ) 2 ξ x₀ := hξ_sm
      have hderiv_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (ξ ∘ γ) (deriv (ξ ∘ γ) s) s :=
        (eventually_differentiableAt_comp_riemannianExp_smul (hξ_c2.of_le (by norm_num)) (v₀ i)).mono
          fun _ h => h.hasDerivAt
      have hd1 : deriv (ξ ∘ γ) 0 = rotVec Q (fun p => mvfderiv I ξ x₀ (b₀ p)) i := by
        have h1 := hasDerivAt_comp_riemannianExp_smul (hξ_c2.mdifferentiableAt two_ne_zero) (v₀ i)
        change deriv (fun s => ξ (riemannianExp I M x₀ (s • v₀ i))) 0 = _
        rw [h1.deriv]
        simp only [v₀, rotateBasis_apply, rotVec, map_sum, map_smul, smul_eq_mul]
      have hd2 : HasDerivAt (deriv (ξ ∘ γ))
          (rotMat Q ((tauCetiRiemannianManifold (M := M) I hn).hess ξ x₀) i i) 0 := by
        have h2 := hasDerivAt_deriv_comp_riemannianExp hξ_c2 (v₀ i)
        have hhess_eq : hessian I ξ x₀ (v₀ i) (v₀ i) =
            rotMat Q ((tauCetiRiemannianManifold (M := M) I hn).hess ξ x₀) i i := by
          rw [rotMat_apply]
          change I.hessianForm ξ x₀ (v₀ i) (v₀ i) = _
          simp only [v₀, rotateBasis_apply]
          rw [bilin_sum_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [tauCetiRiemannianManifold, Matrix.of_apply]
          have hsym := hessian_symm x₀ hξ_c2 (b₀ q) (b₀ p)
          have havg : (hessian I ξ x₀ (b₀ p) (b₀ q) + hessian I ξ x₀ (b₀ q) (b₀ p)) / 2 =
              hessian I ξ x₀ (b₀ p) (b₀ q) := by linarith
          rw [havg]
          rfl
        exact h2.congr_deriv hhess_eq
      have hpeano := HasPeano2At.of_hasDerivAt_eq hderiv_nhds hd1 hd2
      simpa only [Function.comp_def, hγ0, tauCetiRiemannianManifold] using hpeano

/-- **Genuine 1st-order Codazzi implies full `IsCodazzi`** (proving `deriv2_symm13` automatically
from `∀ x u v w, (∇_w α)(u, v) = (∇_v α)(u, w)`!). -/
theorem IsLeviCivitaCodazzi.toIsCodazzi {α : SmoothBilinSection I M}
    (hcod : IsLeviCivitaCodazzi I α) :
    IsCodazzi (α.toSmoothSymTensor I hn) where
  deriv1_symm23 x a b c := hcod x _ _ _
  deriv2_symm13 x a b c d := by
    set cov := leviCivitaConnection I M
    let bx := tangentBasisAt I hn x
    -- Extend `bx a, bx b, bx c` to smooth vector fields `A, B, C`.
    obtain ⟨A, hA, hAx⟩ := exists_contMDiff_section_eq I E ∞ (bx a)
    obtain ⟨B, hB, hBx⟩ := exists_contMDiff_section_eq I E ∞ (bx b)
    obtain ⟨C, hC, hCx⟩ := exists_contMDiff_section_eq I E ∞ (bx c)
    -- Helper: total symmetry of `cov.bilinear α.toFun y` for all `y : M`.
    have hsym_all : ∀ y (u v w : TangentSpace I y),
        cov.bilinear α.toFun y w u v = cov.bilinear α.toFun y u w v := fun y u v w => by
      rw [cov.bilinear_apply (α.smooth.mdifferentiableAt (by simp)),
        cov.bilinear_apply (α.smooth.mdifferentiableAt (by simp)),
        congrArg (fun L => L w) (cov.derivBilinearTensor_apply_comm (x := y) α.symm u v),
        hcod y v u w,
        congrArg (fun L => L u) (cov.derivBilinearTensor_apply_comm (x := y) α.symm v w)]
    -- The scalar function `F(y) = (∇_{C y} α)(A y, B y) - (∇_{A y} α)(C y, B y)` vanishes identically!
    have hF0 : (fun y => cov.bilinear α.toFun y (C y) (A y) (B y) -
        cov.bilinear α.toFun y (A y) (C y) (B y)) = fun _ => 0 := by
      funext y
      rw [hsym_all y (A y) (B y) (C y), sub_self]
    have hD1 : MDiffAt (fun y => cov.bilinear α.toFun y (C y) (A y) (B y)) x :=
      ((cov.bilinear.contMDiff_covariantDerivative (n := ∞) (by simpa using α.smooth)).mdifferentiableAt
        (by simp) |>.clm_bundle_apply (hC.mdifferentiableAt (by simp))).clm_bundle_apply₂_trivial
          (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
    have hD2 : MDiffAt (fun y => cov.bilinear α.toFun y (A y) (C y) (B y)) x :=
      ((cov.bilinear.contMDiff_covariantDerivative (n := ∞) (by simpa using α.smooth)).mdifferentiableAt
        (by simp) |>.clm_bundle_apply (hA.mdifferentiableAt (by simp))).clm_bundle_apply₂_trivial
          (hC.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
    have hdiff0 : mvfderiv I (fun y => cov.bilinear α.toFun y (C y) (A y) (B y)) x (bx d) -
        mvfderiv I (fun y => cov.bilinear α.toFun y (A y) (C y) (B y)) x (bx d) = 0 := by
      have hsub := congrArg (fun L => L (bx d)) (mvfderiv_sub hD1 hD2)
      simp only [clm_sub_apply] at hsub
      rw [← hsub]
      change mvfderiv I (fun y => cov.bilinear α.toFun y (C y) (A y) (B y) -
        cov.bilinear α.toFun y (A y) (C y) (B y)) x (bx d) = 0
      rw [hF0, mvfderiv_const, clm_zero_apply]
    have hsec1 := cov.secondCovariantDerivative_bilinear_apply cov α.smooth hC x
      (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp)) (bx d)
    have hsec2 := cov.secondCovariantDerivative_bilinear_apply cov α.smooth hA x
      (hC.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp)) (bx d)
    rw [hAx, hBx, hCx] at hsec1 hsec2
    -- All three first-order connection correction pairs cancel by `hsym_all`!
    have hc1 : cov.bilinear α.toFun x (bx c) (cov A x (bx d)) (bx b) =
        cov.bilinear α.toFun x (cov A x (bx d)) (bx c) (bx b) :=
      hsym_all x (cov A x (bx d)) (bx b) (bx c)
    have hc2 : cov.bilinear α.toFun x (bx c) (bx a) (cov B x (bx d)) =
        cov.bilinear α.toFun x (bx a) (bx c) (cov B x (bx d)) :=
      hsym_all x (bx a) (cov B x (bx d)) (bx c)
    have hc3 : cov.bilinear α.toFun x (cov C x (bx d)) (bx a) (bx b) =
        cov.bilinear α.toFun x (bx a) (cov C x (bx d)) (bx b) :=
      hsym_all x (bx a) (bx b) (cov C x (bx d))
    change cov.bilinear.secondCovariantDerivative cov α.toFun x (bx d) (bx c) (bx a) (bx b) =
      cov.bilinear.secondCovariantDerivative cov α.toFun x (bx d) (bx a) (bx c) (bx b)
    linarith

/-! ## 4. The Hessian + Metric Tensor `r_M[s] = τ_M ∇²s + s g` on Constant-Curvature Manifolds -/

/-- The real inner product packaged as an `ℝ`-bilinear continuous linear map `V →L[ℝ] V →L[ℝ] ℝ`. -/
private def realInnerCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => innerSL ℝ u
      map_add' := fun u v => by ext w; simp
      map_smul' := fun c u => by ext w; simp }

@[simp]
private lemma realInnerCLM_apply (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (u v : V) :
    realInnerCLM V u v = ⟪u, v⟫_ℝ := rfl

/-- The smooth symmetric `(0,2)`-tensor `r_M[s] = τ • ∇²s + s • g` for any smooth scalar
function `s : M → ℝ` and constant `τ : ℝ`. -/
def hessianAddMetricSection (τ : ℝ) {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) :
    SmoothBilinSection I M where
  toFun x := τ • I.hessianForm s x + s x • realInnerCLM (TangentSpace I x)
  smooth := by
    intro x
    refine TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂ (n := ∞) ?_
    intro U V hU hV
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => hessian I s y (U y) (V y)) x := by
      have hgrad : CMDiff ∞ (T% (mgradient I s)) := contMDiff_mgradient hs
      have hcov : ContMDiffAt I I.tangent ∞
          (fun y => TotalSpace.mk' E y (leviCivitaConnection I M (mgradient I s) y (U y))) x :=
        CovariantDerivative.contMDiffAt_apply (leviCivitaConnection I M) hU (by simpa using hgrad)
      have heq : (fun y => hessian I s y (U y) (V y)) =
          fun y => ⟪leviCivitaConnection I M (mgradient I s) y (U y), V y⟫_ℝ := by
        funext y; exact I.hessian_eq_inner_leviCivitaConnection_mgradient s y (U y) (V y)
      rw [heq]
      exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hcov hV
    have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ⟪U y, V y⟫_ℝ) x :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hU hV
    have hfun : (fun y => (τ • I.hessianForm s y + s y • realInnerCLM (TangentSpace I y)) (U y) (V y)) =
        fun y => τ * hessian I s y (U y) (V y) + s y * ⟪U y, V y⟫_ℝ := by
      funext y
      simp only [clm_add_apply, clm_smul_apply, smul_eq_mul,
        I.hessianForm_apply, realInnerCLM_apply]
    rw [hfun]
    exact (contMDiffAt_const.mul h1).add (hs.contMDiffAt.mul h2)
  symm x u v := by
    simp only [clm_add_apply, clm_smul_apply, smul_eq_mul,
      I.hessianForm_apply, realInnerCLM_apply, real_inner_comm u v]
    rw [hessian_symm x (hs.contMDiffAt.of_le (by simp)) u v]

omit [I.Boundaryless] in
/-- **Theorem**: On any smooth Riemannian manifold with constant sectional curvature `τ` satisfying
`τ ^ 2 = 1` (i.e. `τ = 1` on `𝕊^n` or `τ = -1` on `ℍ^n`), for ANY smooth `s : M → ℝ`, the tensor
`r_M[s] = τ • ∇²s + s • g` is a genuine **Codazzi tensor** (`IsLeviCivitaCodazzi`)! -/
theorem isLeviCivitaCodazzi_hessianAddMetric {τ : ℝ} (hτ : τ ^ 2 = 1)
    (hcurv : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        τ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v))
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) :
    IsLeviCivitaCodazzi I (hessianAddMetricSection I τ hs) := by
  intro x u v w
  set cov := leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let α := (hessianAddMetricSection I τ hs).toFun
  have hpair : ∀ ⦃σ τ' : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ') x → MDiffAt (fun y => α y (σ y) (τ' y)) x :=
    fun _ _ hσ hτ' => ((hessianAddMetricSection I τ hs).smooth.mdifferentiableAt
      (by simp)).clm_bundle_apply₂_trivial hσ hτ'
  rw [cov.derivBilinearTensor_apply hpair (hU.mdifferentiableAt (by simp))
      (hV.mdifferentiableAt (by simp)),
    cov.derivBilinearTensor_apply hpair (hU.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp))]
  -- Expand `α y (X y) (Y y) = τ * hessian s y (X y) (Y y) + s y * ⟪X y, Y y⟫` and differentiate!
  have hα_deriv : ∀ {X Y : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ (z : TangentSpace I x),
      mvfderiv I (fun y => α y (X y) (Y y)) x z -
        α x (cov X x z) (Y x) - α x (X x) (cov Y x z) =
      τ * (mvfderiv I (fun y => hessian I s y (X y) (Y y)) x z -
        hessian I s x (cov X x z) (Y x) - hessian I s x (X x) (cov Y x z)) +
      mvfderiv I s x z * ⟪X x, Y x⟫_ℝ := by
    intro X Y hX hY z
    have hH_sm : CMDiff ∞ (fun y => hessian I s y (X y) (Y y)) := by
      have hgrad : CMDiff ∞ (T% (mgradient I s)) := contMDiff_mgradient hs
      have hcov := CovariantDerivative.contMDiff_apply cov hX hgrad
      have heq : (fun y => hessian I s y (X y) (Y y)) =
          fun y => ⟪cov (mgradient I s) y (X y), Y y⟫_ℝ := by
        funext y; exact I.hessian_eq_inner_leviCivitaConnection_mgradient s y (X y) (Y y)
      rw [heq]
      exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hcov hY
    have hIn_sm : CMDiff ∞ (fun y => ⟪X y, Y y⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hX hY
    have hfun : (fun y => α y (X y) (Y y)) =
        fun y => τ * hessian I s y (X y) (Y y) + s y * ⟪X y, Y y⟫_ℝ := by
      funext y
      simp only [α, hessianAddMetricSection, clm_add_apply, clm_smul_apply, smul_eq_mul,
        I.hessianForm_apply, realInnerCLM_apply]
    rw [hfun]
    have hd_add := congrArg (fun L => L z)
      (mvfderiv_add (((contMDiff_const (n := ∞) (c := τ)).mul hH_sm).mdifferentiableAt (by simp))
        ((hs.mul hIn_sm).mdifferentiableAt (by simp)))
    have hd_cmul : mvfderiv I (fun y => τ * hessian I s y (X y) (Y y)) x z =
        τ * mvfderiv I (fun y => hessian I s y (X y) (Y y)) x z := by
      have h := congrArg (fun L => L z)
        (mvfderiv_mul ((contMDiff_const (n := ∞) (c := τ)).mdifferentiableAt (by simp))
          (hH_sm.mdifferentiableAt (by simp)))
      simp only [clm_add_apply, clm_smul_apply, smul_eq_mul, mvfderiv_const,
        clm_zero_apply, mul_zero, add_zero] at h
      exact h
    have hd_mul := congrArg (fun L => L z)
      (mvfderiv_mul (hs.mdifferentiableAt (by simp)) (hIn_sm.mdifferentiableAt (by simp)))
    have hd_in := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (x := x)
      (FiberBundle.extend E z) (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    simp only [FiberBundle.extend_apply_self] at hd_in
    simp only [clm_add_apply, clm_smul_apply, smul_eq_mul] at hd_add hd_mul
    have hfun2 : (fun y => τ * hessian I s y (X y) (Y y) + s y * ⟪X y, Y y⟫_ℝ) =
        ((fun _ => τ) * fun y => hessian I s y (X y) (Y y)) + s * fun y => ⟪X y, Y y⟫_ℝ :=
      funext fun _ => rfl
    have hfun3 : ((fun _ => τ) * fun y => hessian I s y (X y) (Y y)) =
        fun y => τ * hessian I s y (X y) (Y y) := funext fun _ => rfl
    rw [hfun2, hd_add, hfun3, hd_cmul, hd_mul, hd_in]
    simp only [α, hessianAddMetricSection, clm_add_apply, clm_smul_apply, smul_eq_mul,
      I.hessianForm_apply, realInnerCLM_apply]
    ring
  rw [hα_deriv hU hV (W x), hα_deriv hU hW (V x)]
  -- Apply TauCeti's Ricci identity for the Hessian `mvfderiv_hessian_sub_swap`!
  have hric := TauCeti.Manifold.mvfderiv_hessian_sub_swap hs hU hV hW x
  rw [hcurv x (W x) (V x) (mgradient I s x)] at hric
  have h3 : ⟪V x, mgradient I s x⟫_ℝ = mvfderiv I s x (V x) := by
    rw [real_inner_comm, inner_mgradient]
  have h4 : ⟪W x, mgradient I s x⟫_ℝ = mvfderiv I s x (W x) := by
    rw [real_inner_comm, inner_mgradient]
  simp only [real_inner_smul_left, inner_sub_left, h3, h4] at hric
  have h1 : ⟪U x, W x⟫_ℝ = ⟪W x, U x⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪U x, V x⟫_ℝ = ⟪V x, U x⟫_ℝ := real_inner_comm _ _
  linear_combination τ * hric + (mvfderiv I s x (V x) * ⟪W x, U x⟫_ℝ -
    mvfderiv I s x (W x) * ⟪V x, U x⟫_ℝ) * hτ +
    mvfderiv I s x (W x) * h2 - mvfderiv I s x (V x) * h1

end Bridge

end CrtViscosity
