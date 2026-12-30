import CrtViscosity.CRT.IntrinsicCRT
import CrtViscosity.Curvature.ElemSymmCurvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest

/-!
# Concrete Spaceform Applications of the Viscosity Constant Rank Theorems

This module proves the concrete Riemannian spaceform applications of Bryan–Ivaki–Scheuer
(`arXiv:2012.03867v2`, Calc. Var. PDE 62 (2023), Art. 98) on the **genuine TauCeti round unit
sphere** `𝕊^n = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` and **genuine TauCeti
hyperbolic space** `ℍ^n = TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (n - 1)))`, with
**zero postulated geometric or analytic interfaces**:

- **Theorem 1.1** (`theorem_1_1_guan_ma_sphere`): Guan–Ma full-rank theorem for the
  Christoffel–Minkowski equation `σ_k(∇²s + s g) = φ` on `𝕊^n` with genuine `elemSymmMatrix k`,
  genuine Gårding cone `gardingCone n k`, genuine Levi-Civita Hessian `hessian (𝓡 n)`, and
  full-rank existence proved directly via compactness of `𝕊^n` and
  `TauCeti.Manifold.hessian_self_nonneg_of_isLocalMin`.
- **Theorem 2.2** (`theorem_2_2_lp_cm_hyperbolic`, `theorem_2_2_lp_cm_sphere`,
  `theorem_2_2_lp_cm_sphere_full_rank`): $L_p$-Christoffel–Minkowski constant-rank and full-rank
  theorems on both `ℍ^n` (`p + k - 1 < 0`) and `𝕊^n` (`p ≥ 1`), with the product/power Riemannian
  Hessian identity (Eq. (2.8)–(2.10)) proved directly from `hessian_mul` and `hessian_rpow`.
- **Theorem 2.4** (`theorem_2_4_nonhomogeneous_sphere`, `theorem_2_4_nonhomogeneous_sphere_full_rank`):
  Non-homogeneous curvature equation `∑_{k=1}^ℓ ψ_k(x) σ_k(α) = φ(x)` on `𝕊^n` for genuine
  `elemSymmMatrix k` on `gardingCone n ℓ`, proving all PDE derivatives and local uniform bounds
  directly from smoothness.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set TauCeti.PDE Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

/-! ## 1. Intrinsic Riemannian Hessian Calculus (`hessian_mul`, `hessian_rpow`, Compact Full Rank) -/

section HessianCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma sf_clm_add_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (f g : V →L[ℝ] W) (x : V) : (f + g) x = f x + g x := rfl

private lemma sf_clm_smul_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousConstSMul ℝ W]
    (c : ℝ) (f : V →L[ℝ] W) (x : V) : (c • f) x = c • f x := rfl

private lemma sf_clm_sum_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W] {ι : Type*}
    (s : Finset ι) (f : ι → V →L[ℝ] W) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sf_clm_add_apply, ih]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma isManifold_two_of_inf : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (m := 2) (by simp)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma isManifold_one_of_inf : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (m := 1) (by simp)

omit [FiniteDimensional ℝ E] in
private lemma isContMDiffRiemannianBundle_one_of_inf :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- **Product rule for the Riemannian Hessian**: for `C²` functions `f, g : M → ℝ`,
`Hess (f * g)(v, w) = f Hess g(v, w) + df(v) dg(w) + dg(v) df(w) + g Hess f(v, w)`. -/
theorem hessian_mul {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (v w : TangentSpace I x) :
    hessian I (fun y => f y * g y) x v w =
      f x * hessian I g x v w + mvfderiv I f x v * mvfderiv I g x w +
        mvfderiv I g x v * mvfderiv I f x w + g x * hessian I f x v w := by
  have : IsManifold I 2 M := isManifold_two_of_inf I
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    isContMDiffRiemannianBundle_one_of_inf I
  let cov := leviCivitaConnection I M
  have hGf : MDiffAt (T% (mgradient I f)) x := mdifferentiableAt_mgradient hf
  have hGg : MDiffAt (T% (mgradient I g)) x := mdifferentiableAt_mgradient hg
  have hF : MDiffAt f x := hf.mdifferentiableAt (by norm_num)
  have hG : MDiffAt g x := hg.mdifferentiableAt (by norm_num)
  have hscaledg : MDiffAt (T% (f • mgradient I g)) x := hF.smul_section hGg
  have hscaledf : MDiffAt (T% (g • mgradient I f)) x := hG.smul_section hGf
  have hprod : MDiffAt (T% (mgradient I (f * g))) x := mdifferentiableAt_mgradient (hf.mul hg)
  have hsum : MDiffAt (T% (f • mgradient I g + g • mgradient I f)) x :=
    mdifferentiableAt_add_section hscaledg hscaledf
  have heq : ∀ᶠ y in 𝓝 x, mgradient I (f * g) y = (f • mgradient I g + g • mgradient I f) y := by
    filter_upwards [hf.eventually_mdifferentiableAt (by norm_num),
      hg.eventually_mdifferentiableAt (by norm_num)] with y hyf hyg
    exact mgradient_mul_apply hyf hyg
  have hcov := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hprod hsum Filter.univ_mem heq
  change hessian I (f * g) x v w = _
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient, hcov,
    cov.isCovariantDerivativeOnUniv.add hscaledg hscaledf,
    sf_clm_add_apply, inner_add_left,
    cov.isCovariantDerivativeOnUniv.leibniz hGg hF,
    cov.isCovariantDerivativeOnUniv.leibniz hGf hG]
  simp only [sf_clm_add_apply, sf_clm_smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_left, real_inner_smul_left, inner_mgradient,
    I.hessian_eq_inner_leviCivitaConnection_mgradient, cov]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Chain rule for `mvfderiv` of `y ↦ (f y) ^ a`** when `0 < f x`. -/
theorem mvfderiv_rpow {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hfpos : 0 < f x) (a : ℝ) (v : TangentSpace I x) :
    mvfderiv I (fun y => (f y) ^ a) x v = a * (f x) ^ (a - 1) * mvfderiv I f x v := by
  have : IsManifold I 1 M := isManifold_one_of_inf I
  have hd : HasDerivAt (fun t : ℝ => t ^ a) (a * (f x) ^ (a - 1)) (f x) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hfpos))
  change mvfderiv I ((fun t : ℝ => t ^ a) ∘ f) x v = _
  rw [← inner_mgradient, mgradient_comp_deriv hd.differentiableAt hf, hd.deriv,
    real_inner_smul_left, inner_mgradient]

/-- **Chain rule for the Riemannian Hessian of `y ↦ (f y) ^ a`** when `0 < f x`. -/
theorem hessian_rpow {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hfpos : 0 < f x) (a : ℝ) (v : TangentSpace I x) :
    hessian I (fun y => (f y) ^ a) x v v =
      a * (f x) ^ (a - 1) * hessian I f x v v +
        a * (a - 1) * (f x) ^ (a - 2) * (mvfderiv I f x v) ^ 2 := by
  have : IsManifold I 2 M := isManifold_two_of_inf I
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    isContMDiffRiemannianBundle_one_of_inf I
  have hne : f x ≠ 0 := ne_of_gt hfpos
  have hsm : ContDiffAt ℝ 2 (fun t : ℝ => t ^ a) (f x) :=
    Real.contDiffAt_rpow_const_of_ne hne
  have hcomp := TauCeti.Manifold.hessian_comp (I := I) (h := fun t : ℝ => t ^ a) hsm hf v v
  have hd1 : deriv (fun t : ℝ => t ^ a) (f x) = a * (f x) ^ (a - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hne)).deriv
  have hd2 : deriv (deriv (fun t : ℝ => t ^ a)) (f x) = a * (a - 1) * (f x) ^ (a - 2) := by
    have hev : deriv (fun t : ℝ => t ^ a) =ᶠ[𝓝 (f x)] fun t => a * t ^ (a - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl ht)).deriv
    have hd_a1 : HasDerivAt (fun t : ℝ => a * t ^ (a - 1))
        (a * ((a - 1) * (f x) ^ (a - 1 - 1))) (f x) :=
      (Real.hasDerivAt_rpow_const (Or.inl hne)).const_mul a
    have h2 : deriv (deriv (fun t : ℝ => t ^ a)) (f x) =
        a * ((a - 1) * (f x) ^ (a - 1 - 1)) := (hd_a1.congr_of_eventuallyEq hev).deriv
    rw [h2, show a - 1 - 1 = a - 2 by ring]; ring
  change hessian I ((fun t : ℝ => t ^ a) ∘ f) x v v = _
  rw [hcomp, hd1, hd2]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Smoothness of `y ↦ (f y) ^ a`** for any `C^∞` positive function `f : M → ℝ`. -/
theorem contMDiff_rpow_of_pos {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfpos : ∀ x, 0 < f x) (a : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (f y) ^ a) := fun x =>
  (Real.contDiffAt_rpow_const_of_ne (n := ∞) (ne_of_gt (hfpos x))).contMDiffAt.comp x (hf x)

/-- **Full-rank existence at a global minimum on any compact manifold**:
on a compact nonempty boundaryless smooth Riemannian manifold `(M, g)`, for any smooth `s > 0`,
the spherical Hessian `r := ∇²s + s g` is strictly positive definite at any global minimizer `y₀`
of `s` (proved directly from `TauCeti.Manifold.hessian_self_nonneg_of_isLocalMin`). -/
theorem exists_posDef_hessianAddMetric_of_compact [I.Boundaryless] [CompactSpace M] [Nonempty M]
    {s : M → ℝ} (hs_sm : ContMDiff I 𝓘(ℝ) ∞ s) (hs_pos : ∀ x, 0 < s x) :
    ∃ y₀ : M, ∀ v : TangentSpace I y₀, v ≠ 0 →
      0 < (hessianAddMetricSection I 1 hs_sm).toFun y₀ v v := by
  have : IsManifold I 2 M := isManifold_two_of_inf I
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    isContMDiffRiemannianBundle_one_of_inf I
  obtain ⟨y₀, _, hmin_on⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hs_sm.continuous.continuousOn
  have hmin : IsLocalMin s y₀ := hmin_on.isLocalMin Filter.univ_mem
  have hy₀_int : I.IsInteriorPoint y₀ := BoundarylessManifold.isInteriorPoint
  refine ⟨y₀, fun v hv => ?_⟩
  have hhess_nn : 0 ≤ hessian I s y₀ v v :=
    TauCeti.Manifold.hessian_self_nonneg_of_isLocalMin ((hs_sm y₀).of_le (by simp)) hy₀_int hmin v
  have hinner_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  change 0 < (1 : ℝ) * hessian I s y₀ v v + s y₀ * ⟪v, v⟫_ℝ
  nlinarith [hs_pos y₀]

end HessianCalculus

/-! ## 2. Concrete Round Unit Sphere `𝕊^n` and Hyperbolic Space `ℍ^n` Setup -/

/-- The round unit `n`-sphere `𝕊^n ⊂ ℝ^{n+1}` with its analytic TauCeti round metric. -/
abbrev RoundSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Real hyperbolic `n`-space `ℍ^n` in the upper half-space model `{(x, t) ∈ ℝ^{n-1} × ℝ | t > 0}`
with its analytic TauCeti hyperbolic metric `(‖dx‖² + dt²) / t²`. -/
abbrev HyperbolicSpace (n : ℕ) := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (n - 1)))

instance instFactFinrankEuclideanSucc (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

instance instIsContMDiffRiemannianBundleInfSphere (n : ℕ) :
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : RoundSphere n ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le le_top

instance instIsContMDiffRiemannianBundleInfHyperbolic (n : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) ∞
      (WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (fun x : HyperbolicSpace n ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) x) :=
  IsContMDiffRiemannianBundle.of_le le_top

instance instCompactSpaceRoundSphere (n : ℕ) : CompactSpace (RoundSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

instance instNonemptyRoundSphere (n : ℕ) : Nonempty (RoundSphere n) :=
  ⟨⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0⟩⟩

theorem connectedSpace_roundSphere {n : ℕ} (hn : 1 ≤ n) : ConnectedSpace (RoundSphere n) :=
  Subtype.connectedSpace (TauCeti.isConnected_sphere_of_one_le hn)

theorem connectedSpace_hyperbolicSpace (n : ℕ) : ConnectedSpace (HyperbolicSpace n) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let s : Set (WithLp 2 (E × ℝ)) := {p | 0 < p.snd}
  have hconv : Convex ℝ s := by
    intro p hp q hq a b ha hb hab
    change 0 < p.snd at hp
    change 0 < q.snd at hq
    change 0 < (a • p + b • q).snd
    have hsnd : (a • p + b • q).snd = a * p.snd + b * q.snd := rfl
    rw [hsnd]
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [mul_pos hap hp, mul_nonneg hb (le_of_lt hq)]
  have hconn : IsConnected s := ⟨⟨WithLp.toLp 2 (0, 1), by simp [s]⟩, hconv.isPreconnected⟩
  exact Subtype.connectedSpace hconn

theorem hyperbolicSpace_finrank {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) = n := by
  rw [TauCeti.UpperHalfSpace.finrank_model, finrank_euclideanSpace_fin]
  omega

theorem roundSphere_riemannCurvatureTensor {n : ℕ} (p : RoundSphere n)
    (u v : TangentSpace (𝓡 n) p) (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).riemannCurvatureTensor p u v v u = 1 := by
  change ⟪(leviCivitaConnection (𝓡 n) (RoundSphere n)).curvatureTensor p u v v, u⟫_ℝ = 1
  rw [TauCeti.curvatureTensor_sphere, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hu, hv, huv]
  ring

theorem hyperbolicSpace_riemannCurvatureTensor {n : ℕ} (p : HyperbolicSpace n)
    (u v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) p)
    (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (HyperbolicSpace n)).riemannCurvatureTensor p u v v u = -1 := by
  change ⟪(leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (HyperbolicSpace n)).curvatureTensor p u v v, u⟫_ℝ = -1
  rw [TauCeti.UpperHalfSpace.curvatureTensor_eq, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hu, hv, huv]
  ring

/-! ## 3. Bryan–Ivaki–Scheuer Theorem 1.1 (Guan–Ma Full-Rank Theorem on `𝕊^n`) -/

/-- **Bryan–Ivaki–Scheuer Theorem 1.1 / Guan–Ma [GM03, Thm. 1.2]** on the genuine TauCeti round
unit sphere `𝕊^n`:

Let `n ≥ 2`, `1 ≤ k ≤ n - 1`, and let `0 < s, φ ∈ C^∞(𝕊^n)` satisfy:
1. `∇²(φ^{-1/k}) + φ^{-1/k} g ≥ 0`,
2. `0 ≤ r := ∇²s + s g` is `Γ_k`-admissible (`gardingCone n k`),
3. `σ_k(r) = φ` (`elemSymmMatrix k`).

Then `r` is **strictly positive definite everywhere** on `𝕊^n` (`∀ x v, v ≠ 0 → 0 < r_x(v, v)`).
Zero postulated geometric, analytic, or full-rank interfaces. -/
theorem theorem_1_1_guan_ma_sphere {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {s φ : RoundSphere n → ℝ}
    (hs_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ s) (hs_pos : ∀ x, 0 < s x)
    (hφ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_conv : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ hessian (𝓡 n) (fun y => (φ y) ^ (-(1 : ℝ) / (k : ℝ))) x v v +
        (φ x) ^ (-(1 : ℝ) / (k : ℝ)) * ⟪v, v⟫_ℝ)
    (hpsd : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v)
    (hadm : ∀ x : RoundSphere n,
      sortedEig (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val_symm x) ∈ (gardingCone n k hk1 (by omega)).carrier)
    (hpde : ∀ x : RoundSphere n,
      elemSymmMatrix k (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val x) = φ x) :
    ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
      0 < (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v := by
  have : ConnectedSpace (RoundSphere n) := connectedSpace_roundSphere (by omega)
  have : IsManifold (𝓡 n) 2 (RoundSphere n) := isManifold_two_of_inf (𝓡 n)
  have : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : RoundSphere n ↦ TangentSpace (𝓡 n) x) :=
    isContMDiffRiemannianBundle_one_of_inf (𝓡 n)
  let r := hessianAddMetricSection (𝓡 n) 1 hs_sm
  -- The normalization Ψ(I) = n multiplies both sides of the equation on p. 2 by c.
  let Ψ := elemSymmRootCurvatureFn n k hk1 (by omega)
  let c : ℝ := elemSymmNormConst n k
  have hc_pos : 0 < c := elemSymmNormConst_pos hk1 (by omega)
  have hcod : IsLeviCivitaCodazzi (𝓡 n) r :=
    isLeviCivitaCodazzi_hessianAddMetric (𝓡 n) (by norm_num)
      (fun p u v w => by rw [TauCeti.curvatureTensor_sphere, one_smul]) hs_sm
  let f : RoundSphere n → ℝ := fun x => c * (φ x) ^ ((1 : ℝ) / (k : ℝ))
  have hf_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    contMDiff_const.mul (contMDiff_rpow_of_pos (𝓡 n) hφ_sm hφ_pos _)
  have hf_pos : ∀ x, 0 < f x := fun x => mul_pos hc_pos (Real.rpow_pos_of_pos (hφ_pos x) _)
  have hpde_f : ∀ x, Ψ.val ((r.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val x) = f x :=
    fun x => by simp only [Ψ, elemSymmRootCurvatureFn, f, c, r, hpde x]
  have hinv_eq : (fun y : RoundSphere n => (f y)⁻¹) =
      c⁻¹ • (fun y : RoundSphere n => (φ y) ^ (-(1 : ℝ) / (k : ℝ))) := by
    funext y
    simp only [f, Pi.smul_apply, smul_eq_mul, mul_inv, neg_div]
    rw [Real.rpow_neg (le_of_lt (hφ_pos y))]
  have hinv_conv : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ hessian (𝓡 n) (fun y => (f y)⁻¹) x v v + (1 : ℝ) * (f x)⁻¹ * ⟪v, v⟫_ℝ := by
    intro x v
    have hφpow_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun y => (φ y) ^ (-(1 : ℝ) / (k : ℝ))) :=
      contMDiff_rpow_of_pos (𝓡 n) hφ_sm hφ_pos _
    rw [hinv_eq,
      (𝓡 n).hessian_smul_of_mdifferentiableAt_mgradient c⁻¹
        (mdifferentiableAt_mgradient ((hφpow_sm x).of_le (by simp)))]
    have hfx_inv : (f x)⁻¹ = c⁻¹ * (φ x) ^ (-(1 : ℝ) / (k : ℝ)) := by
      have := congrFun hinv_eq x; simpa using this
    rw [hfx_inv, one_mul]
    have hfac : c⁻¹ * hessian (𝓡 n) (fun y => (φ y) ^ (-(1 : ℝ) / (k : ℝ))) x v v +
        c⁻¹ * (φ x) ^ (-(1 : ℝ) / (k : ℝ)) * ⟪v, v⟫_ℝ =
        c⁻¹ * (hessian (𝓡 n) (fun y => (φ y) ^ (-(1 : ℝ) / (k : ℝ))) x v v +
          (φ x) ^ (-(1 : ℝ) / (k : ℝ)) * ⟪v, v⟫_ℝ) := by ring
    rw [hfac]
    exact mul_nonneg (le_of_lt (inv_pos.mpr hc_pos)) (hφ_conv x v)
  obtain ⟨y₀, hy₀⟩ := exists_posDef_hessianAddMetric_of_compact (𝓡 n) hs_sm hs_pos
  let RM := tauCetiRiemannianManifold (M := RoundSphere n) (𝓡 n) finrank_euclideanSpace_fin
  let rT := r.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin
  have hderiv := smooth_homogeneous_pde_derivs (𝓡 n) finrank_euclideanSpace_fin Ψ r hadm hf_sm hpde_f
  have hpd : ∀ x, (rT.val x).PosDef := by
    refine guan_ma_positive_of_minimum Ψ.toHomogeneousCurvatureFn rT
      (hcod.toIsCodazzi (𝓡 n) finrank_euclideanSpace_fin)
      (fun x => (r.posSemidef_val_iff (𝓡 n) finrank_euclideanSpace_fin x).mp (hpsd x))
      hadm f hf_pos (RM.grad f) (RM.hess f) hpde_f
      (fun x Q hQ hQ' m => (hderiv x hQ hQ' m).1)
      (fun x Q hQ hQ' m => (hderiv x hQ hQ' m).2)
      (smooth_homogeneous_local_bounds (𝓡 n) finrank_euclideanSpace_fin Ψ r hadm) ?_ ?_
      ((r.posDef_val_iff (𝓡 n) finrank_euclideanSpace_fin y₀).mp hy₀)
    · intro x Q hQ _ i m him
      rw [rotTensor4_Rm_eq_riemannCurvatureTensor (𝓡 n) finrank_euclideanSpace_fin hQ i m]
      let b := rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ
      have hb : ∀ j, ⟪b j, b j⟫_ℝ = 1 := fun j => by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      exact (roundSphere_riemannCurvatureTensor x (b i) (b m) (hb i) (hb m) (b.orthonormal.2 him)).ge
    · intro x Q hQ _ m
      let b := rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ
      let v := b m
      have hv : ⟪v, v⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, show ‖v‖ = 1 from b.orthonormal.1 m, one_pow]
      have h := hinv_conv x v
      rw [hessian_inv_eq (𝓡 n) ((hf_sm x).of_le (by simp)) (hf_pos x) v, hv, one_mul, mul_one] at h
      change 0 ≤ -(f x)⁻¹ ^ 2 * rotMat Q (RM.hess f x) m m +
        2 * (f x)⁻¹ ^ 3 * (rotVec Q (RM.grad f x) m) ^ 2 + (f x)⁻¹
      unfold RM
      rw [rotMat_hess_eq_hessian (𝓡 n) finrank_euclideanSpace_fin hQ m,
        rotVec_grad_eq_mvfderiv (𝓡 n) finrank_euclideanSpace_fin hQ m]
      exact h
  exact fun x => (r.posDef_val_iff (𝓡 n) finrank_euclideanSpace_fin x).mpr (hpd x)

/-! ## 4. Bryan–Ivaki–Scheuer Theorem 2.2 ($L_p$-Christoffel–Minkowski on `ℍ^n` and `𝕊^n`) -/

/-- **General Constant-Curvature $L_p$-Christoffel–Minkowski Constant Rank Theorem**
(Bryan–Ivaki–Scheuer Theorem 2.2, `arXiv:2012.03867v2`, Eq. (2.8)–(2.10)) on ANY connected
constant-curvature Riemannian manifold `(M, g, ∇_LC)` with `τ ∈ {+1, -1}`!
Derives Eq. (2.8)–(2.10) directly via `hessian_mul`, `hessian_rpow`, and `mvfderiv_rpow`. -/
theorem theorem_2_2_lp_cm_constant_curvature
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    {τ : ℝ} (hτ_sq : τ ^ 2 = 1)
    (hcurv : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        τ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v))
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hregime : (τ = -1 ∧ p + (k : ℝ) - 1 < 0) ∨ (τ = 1 ∧ 1 ≤ p))
    {s φ : M → ℝ}
    (hs_sm : ContMDiff I 𝓘(ℝ) ∞ s) (hs_pos : ∀ x, 0 < s x)
    (hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hpsd : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (hessianAddMetricSection I τ hs_sm).toFun x v v)
    (hadm : ∀ x : M,
      sortedEig (((hessianAddMetricSection I τ hs_sm).toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x : M,
      (s x) ^ (1 - p) * (Ψ.val (((hessianAddMetricSection I τ hs_sm).toSmoothSymTensor I hn).val x)) ^ k = φ x)
    (hφ_cond : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ τ * hessian I (fun y => (φ y) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1))) x v v +
        (φ x) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1)) * ⟪v, v⟫_ℝ) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker ((hessianAddMetricSection I τ hs_sm).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((hessianAddMetricSection I τ hs_sm).toFun y).toLinearMap) := by
  let r := hessianAddMetricSection I τ hs_sm
  let αT := r.toSmoothSymTensor I hn
  let ΨH := Ψ.toHomogeneousCurvatureFn
  have hcod : IsLeviCivitaCodazzi I r :=
    isLeviCivitaCodazzi_hessianAddMetric I hτ_sq hcurv hs_sm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
  have hq_sign : (τ = -1 ∧ q < 0) ∨ (τ = 1 ∧ 1 ≤ q) := by
    rcases hregime with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
    · left; refine ⟨rfl, div_neg_of_neg_of_pos hlt hk_pos⟩
    · right; refine ⟨rfl, (one_le_div hk_pos).mpr (by linarith)⟩
  have hq_ne : q ≠ 0 := by
    rcases hq_sign with ⟨_, hlt⟩ | ⟨_, hge⟩ <;> linarith
  have hτq_pos : 0 < τ * q := by
    rcases hq_sign with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩ <;> nlinarith
  have hqm1_div_q_nn : 0 ≤ (q - 1) / q := by
    rcases hq_sign with ⟨_, hlt⟩ | ⟨_, hge⟩
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt hlt)
    · exact div_nonneg (by linarith) (by linarith)
  have hτqm1_nn : 0 ≤ τ * (q - 1) := by
    rcases hq_sign with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩ <;> nlinarith
  let u : M → ℝ := fun x => (φ x) ^ ((1 : ℝ) / (k : ℝ))
  let f : M → ℝ := fun x => u x * (s x) ^ (q - 1)
  have hu_sm : ContMDiff I 𝓘(ℝ) ∞ u := contMDiff_rpow_of_pos I hφ_sm hφ_pos _
  have hu_pos : ∀ x, 0 < u x := fun x => Real.rpow_pos_of_pos (hφ_pos x) _
  have hsq_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x => (s x) ^ (q - 1)) :=
    contMDiff_rpow_of_pos I hs_sm hs_pos _
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := hu_sm.mul hsq_sm
  have hf_pos : ∀ x, 0 < f x := fun x => mul_pos (hu_pos x) (Real.rpow_pos_of_pos (hs_pos x) _)
  -- Rewrite the PDE `s^{1-p} Ψ(r)^k = φ` as `Ψ(r) = u * s^{q-1} = f`!
  have hpde_f : ∀ x, Ψ.val (αT.val x) = f x := by
    intro x
    have hΨp : 0 < Ψ.val (αT.val x) := Ψ.pos (αT.val x) (αT.val_symm x) (hadm x)
    have hsx : 0 < s x := hs_pos x
    have h1 : (Ψ.val (αT.val x)) ^ k = φ x * (s x) ^ (p - 1) := by
      have h0 := hpde x
      have hmul : (s x) ^ (p - 1) * ((s x) ^ (1 - p) * (Ψ.val (αT.val x)) ^ k) =
          (s x) ^ (p - 1) * φ x := congrArg ((s x) ^ (p - 1) * ·) h0
      rw [← mul_assoc, ← Real.rpow_add hsx, show (p - 1) + (1 - p) = 0 by ring,
        Real.rpow_zero, one_mul, mul_comm] at hmul
      exact hmul
    have h2 : ((Ψ.val (αT.val x)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = Ψ.val (αT.val x) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hΨp), mul_one_div_cancel hk_ne,
        Real.rpow_one]
    rw [← h2, h1, Real.mul_rpow (le_of_lt (hφ_pos x)) (le_of_lt (Real.rpow_pos_of_pos hsx _)),
      ← Real.rpow_mul (le_of_lt hsx)]
    have hexp : (p - 1) * ((1 : ℝ) / (k : ℝ)) = q - 1 := by
      simp only [q]; field_simp [hk_ne]; ring
    rw [hexp]
  -- Convert `hφ_cond` (`r_M[φ^{-1/(p+k-1)}] ≥ 0`) to `0 ≤ τ q u + ((q+1)/q) u_v² / u - u_{vv}`!
  have hu_cond : ∀ (x : M) (v : TangentSpace I x), ⟪v, v⟫_ℝ = 1 →
      0 ≤ τ * q * u x + ((q + 1) / q) * (mvfderiv I u x v) ^ 2 / u x - hessian I u x v v := by
    intro x v hv1
    have hw_eq : (fun y : M => (φ y) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1))) =
        fun y : M => (u y) ^ (-(1 : ℝ) / q) := by
      funext y
      simp only [u]
      rw [← Real.rpow_mul (le_of_lt (hφ_pos y))]
      congr 1
      have hpk_ne : p + (k : ℝ) - 1 ≠ 0 := by
        rcases hregime with ⟨_, hlt⟩ | ⟨_, hge⟩ <;> linarith
      simp only [q]; field_simp [hk_ne, hpk_ne]
    have hc := hφ_cond x v
    rw [hw_eq, congrFun hw_eq x, hv1, mul_one,
      hessian_rpow I ((hu_sm x).of_le (by simp)) (hu_pos x) (-(1 : ℝ) / q) v] at hc
    have hux : 0 < u x := hu_pos x
    have hux_ne : u x ≠ 0 := ne_of_gt hux
    have hpow_pos : 0 < (u x) ^ ((1 : ℝ) / q + 1) := Real.rpow_pos_of_pos hux _
    have hscale : 0 ≤ (τ * q * (u x) ^ ((1 : ℝ) / q + 1)) *
        (τ * (-(1 : ℝ) / q * (u x) ^ (-(1 : ℝ) / q - 1) * hessian I u x v v +
          -(1 : ℝ) / q * (-(1 : ℝ) / q - 1) * (u x) ^ (-(1 : ℝ) / q - 2) * (mvfderiv I u x v) ^ 2) +
          (u x) ^ (-(1 : ℝ) / q)) :=
      mul_nonneg (mul_nonneg (le_of_lt hτq_pos) (le_of_lt hpow_pos)) hc
    have hpow1 : (u x) ^ ((1 : ℝ) / q + 1) * (u x) ^ (-(1 : ℝ) / q - 1) = 1 := by
      rw [← Real.rpow_add hux, show (1 : ℝ) / q + 1 + (-(1 : ℝ) / q - 1) = 0 by ring,
        Real.rpow_zero]
    have hpow2 : (u x) ^ ((1 : ℝ) / q + 1) * (u x) ^ (-(1 : ℝ) / q - 2) = (u x)⁻¹ := by
      rw [← Real.rpow_add hux, show (1 : ℝ) / q + 1 + (-(1 : ℝ) / q - 2) = -1 by ring,
        Real.rpow_neg_one]
    have hpow0 : (u x) ^ ((1 : ℝ) / q + 1) * (u x) ^ (-(1 : ℝ) / q) = u x := by
      rw [← Real.rpow_add hux, show (1 : ℝ) / q + 1 + (-(1 : ℝ) / q) = 1 by ring,
        Real.rpow_one]
    have halg : (τ * q * (u x) ^ ((1 : ℝ) / q + 1)) *
        (τ * (-(1 : ℝ) / q * (u x) ^ (-(1 : ℝ) / q - 1) * hessian I u x v v +
          -(1 : ℝ) / q * (-(1 : ℝ) / q - 1) * (u x) ^ (-(1 : ℝ) / q - 2) * (mvfderiv I u x v) ^ 2) +
          (u x) ^ (-(1 : ℝ) / q)) =
        τ * q * u x + ((q + 1) / q) * (mvfderiv I u x v) ^ 2 / u x - hessian I u x v v := by
      calc
        _ = τ ^ 2 * (q * (-(1 : ℝ) / q)) * ((u x) ^ ((1 : ℝ) / q + 1) * (u x) ^ (-(1 : ℝ) / q - 1)) *
              hessian I u x v v +
            τ ^ 2 * (q * (-(1 : ℝ) / q * (-(1 : ℝ) / q - 1))) *
              ((u x) ^ ((1 : ℝ) / q + 1) * (u x) ^ (-(1 : ℝ) / q - 2)) * (mvfderiv I u x v) ^ 2 +
            τ * q * ((u x) ^ ((1 : ℝ) / q + 1) * (u x) ^ (-(1 : ℝ) / q)) := by ring
        _ = 1 * (-1) * 1 * hessian I u x v v +
            1 * ((q + 1) / q) * (u x)⁻¹ * (mvfderiv I u x v) ^ 2 +
            τ * q * u x := by
              rw [hτ_sq, hpow1, hpow2, hpow0]
              have h1 : q * (-(1 : ℝ) / q) = -1 := by field_simp [hq_ne]
              have h2 : q * (-(1 : ℝ) / q * (-(1 : ℝ) / q - 1)) = (q + 1) / q := by
                field_simp [hq_ne]; ring
              rw [h1, h2]
        _ = _ := by rw [div_eq_mul_inv]; ring
    rwa [halg] at hscale
  -- Now prove Bryan–Ivaki–Scheuer Eq. (2.8)–(2.10) for `f = u * s^{q-1}` at any unit vector `v`!
  have hf_ineq : ∀ (x : M) (v : TangentSpace I x), ⟪v, v⟫_ℝ = 1 →
      hessian I f x v v - 2 * (f x)⁻¹ * (mvfderiv I f x v) ^ 2 - τ * f x ≤
        τ * (q - 1) * f x * (s x)⁻¹ * r.toFun x v v := by
    intro x v hv1
    have hux : 0 < u x := hu_pos x
    have hsx : 0 < s x := hs_pos x
    have hfx : 0 < f x := hf_pos x
    have hux_ne : u x ≠ 0 := ne_of_gt hux
    have hsx_ne : s x ≠ 0 := ne_of_gt hsx
    have hsq_pos : 0 < (s x) ^ (q - 1) := Real.rpow_pos_of_pos hsx _
    have hsq_ne : (s x) ^ (q - 1) ≠ 0 := ne_of_gt hsq_pos
    -- Expand `mvfderiv I f x v` and `hessian I f x v v`!
    have hdf : mvfderiv I f x v =
        mvfderiv I u x v * (s x) ^ (q - 1) +
          u x * ((q - 1) * (s x) ^ (q - 2) * mvfderiv I s x v) := by
      have hmul := mvfderiv_fun_mul (hu_sm x |>.mdifferentiableAt (by simp))
        (hsq_sm x |>.mdifferentiableAt (by simp))
      have hev := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hmul
      simp only [sf_clm_add_apply, sf_clm_smul_apply, smul_eq_mul] at hev
      have hds := mvfderiv_rpow I (hs_sm x |>.mdifferentiableAt (by simp)) hsx (q - 1) v
      rw [show q - 1 - 1 = q - 2 by ring] at hds
      change mvfderiv I (fun y => u y * (s y) ^ (q - 1)) x v = _
      rw [hev, hds]; ring
    have hd2f : hessian I f x v v =
        u x * ((q - 1) * (s x) ^ (q - 2) * hessian I s x v v +
          (q - 1) * (q - 2) * (s x) ^ (q - 3) * (mvfderiv I s x v) ^ 2) +
        2 * mvfderiv I u x v * ((q - 1) * (s x) ^ (q - 2) * mvfderiv I s x v) +
        (s x) ^ (q - 1) * hessian I u x v v := by
      have hhm := hessian_mul I ((hu_sm x).of_le (by simp)) ((hsq_sm x).of_le (by simp)) v v
      have hds := mvfderiv_rpow I (hs_sm x |>.mdifferentiableAt (by simp)) hsx (q - 1) v
      have hd2s := hessian_rpow I ((hs_sm x).of_le (by simp)) hsx (q - 1) v
      rw [show q - 1 - 1 = q - 2 by ring] at hds hd2s
      rw [show q - 1 - 2 = q - 3 by ring] at hd2s
      change hessian I (fun y => u y * (s y) ^ (q - 1)) x v v = _
      rw [hhm, hds, hd2s]; ring
    have hs_m2 : (s x) ^ (q - 2) = (s x) ^ (q - 1) * (s x)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hsx]; congr 1; ring
    have hs_m3 : (s x) ^ (q - 3) = (s x) ^ (q - 1) * ((s x)⁻¹) ^ 2 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hsx),
        ← Real.rpow_add hsx]; congr 1; ring
    have hr_val : r.toFun x v v = τ * hessian I s x v v + s x := by
      change τ * hessian I s x v v + s x * ⟪v, v⟫_ℝ = _
      rw [hv1, mul_one]
    have hident :
        hessian I f x v v - 2 * (f x)⁻¹ * (mvfderiv I f x v) ^ 2 - τ * f x =
        -(τ * q * u x + ((q + 1) / q) * (mvfderiv I u x v) ^ 2 / u x - hessian I u x v v) *
            (s x) ^ (q - 1) -
          ((q - 1) / q) * (mvfderiv I u x v / u x + q * mvfderiv I s x v / s x) ^ 2 * f x +
          τ * (q - 1) * f x * (s x)⁻¹ * r.toFun x v v := by
      rw [hd2f, hdf, hr_val, hs_m2, hs_m3]
      have hfx_eq : f x = u x * (s x) ^ (q - 1) := rfl
      rw [hfx_eq, mul_inv]
      have hpoly : ∀ (q0 uv sv uvv svv ux sx sqx : ℝ),
          q0 ≠ 0 → ux ≠ 0 → sx ≠ 0 → sqx ≠ 0 →
          ux * ((q0 - 1) * (sqx * sx⁻¹) * svv + (q0 - 1) * (q0 - 2) * (sqx * (sx⁻¹) ^ 2) * sv ^ 2) +
            2 * uv * ((q0 - 1) * (sqx * sx⁻¹) * sv) + sqx * uvv -
          2 * (ux⁻¹ * sqx⁻¹) * (uv * sqx + ux * ((q0 - 1) * (sqx * sx⁻¹) * sv)) ^ 2 -
          τ * (ux * sqx) =
          -(τ * q0 * ux + (q0 + 1) / q0 * uv ^ 2 / ux - uvv) * sqx -
            (q0 - 1) / q0 * (uv / ux + q0 * sv / sx) ^ 2 * (ux * sqx) +
          τ * (q0 - 1) * (ux * sqx) * sx⁻¹ * (τ * svv + sx) := by
        intro q0 uv sv uvv svv ux sx sqx hq0 hux0 hsx0 hsq0
        have htr : τ * (q0 - 1) * (ux * sqx) * sx⁻¹ * (τ * svv + sx) =
            τ ^ 2 * (q0 - 1) * ux * sqx * sx⁻¹ * svv + τ * (q0 - 1) * ux * sqx := by
          field_simp [hsx0]
        rw [htr, hτ_sq]
        field_simp [hq0, hux0, hsx0, hsq0]
        ring
      exact hpoly q (mvfderiv I u x v) (mvfderiv I s x v) (hessian I u x v v) (hessian I s x v v)
        (u x) (s x) ((s x) ^ (q - 1)) hq_ne hux_ne hsx_ne hsq_ne
    rw [hident]
    have ht1 : 0 ≤ (τ * q * u x + ((q + 1) / q) * (mvfderiv I u x v) ^ 2 / u x - hessian I u x v v) *
        (s x) ^ (q - 1) := mul_nonneg (hu_cond x v hv1) (le_of_lt hsq_pos)
    have ht2 : 0 ≤ ((q - 1) / q) *
        (mvfderiv I u x v / u x + q * mvfderiv I s x v / s x) ^ 2 * f x :=
      mul_nonneg (mul_nonneg hqm1_div_q_nn (sq_nonneg _)) (le_of_lt hfx)
    linarith
  -- Apply `theorem_homogeneous_crt_riemannian_of_omega_bound`!
  have hloc := smooth_homogeneous_local_bounds I hn Ψ r hadm
  refine theorem_homogeneous_crt_riemannian_of_omega_bound I hn Ψ r hcod hpsd hadm
    f hf_sm hf_pos hpde_f ?_
  intro x₀
  obtain ⟨U₁, hU₁o, hx₀₁, lamF, LamF, _, hlamF, hLamF, _, hU₁⟩ := hloc x₀
  let cfun : M → ℝ := fun x => τ * (q - 1) * f x * (s x)⁻¹
  have hcfun_cont : Continuous cfun :=
    (continuous_const.mul hf_sm.continuous).mul (hs_sm.continuous.inv₀ fun x => ne_of_gt (hs_pos x))
  let U₂ : Set M := {x : M | |cfun x - cfun x₀| < 1}
  have hU₂o : IsOpen U₂ := isOpen_Iio.preimage ((hcfun_cont.sub continuous_const).abs)
  have hx₀₂ : x₀ ∈ U₂ := by simp [U₂]
  let Mc : ℝ := |cfun x₀| + 1
  have hMc_nn : 0 ≤ Mc := by positivity
  let c₀ : ℝ := Mc + |τ| * ((n : ℝ) ^ 2 * LamF)
  have hc₀_nn : 0 ≤ c₀ := by positivity
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hx₀₁, hx₀₂⟩, c₀, hc₀_nn, ?_⟩
  intro x ⟨hx₁, hx₂⟩ Q lam hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _⟩ := hU₁ x hx₁
  have hcfun_le : cfun x ≤ Mc := by
    have h1 : |cfun x - cfun x₀| < 1 := hx₂
    have h2 := abs_sub_abs_le_abs_sub (cfun x) (cfun x₀)
    have h3 : cfun x ≤ |cfun x| := le_abs_self _
    linarith
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (matGrad Ψ.val (αT.val x)) i i ∧
      rotMat Q (matGrad Ψ.val (αT.val x)) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i :=
    posSemidef_diag_nonneg ((r.posSemidef_val_iff I hn x).mp (hpsd x)) hdiag
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  have hvm_unit : ⟪vQ m, vQ m⟫_ℝ = 1 := by simp
  have hRm_val : ∀ i : Fin n,
      (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i) =
        if i = m then 0 else τ := fun i => by
    change ⟪(leviCivitaConnection I M).curvatureTensor x (vQ i) (vQ m) (vQ m), vQ i⟫_ℝ = _
    rw [hcurv x (vQ i) (vQ m) (vQ m), real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
    by_cases him : i = m
    · subst him; simp
    · have h1 : ⟪vQ i, vQ i⟫_ℝ = 1 := by simp
      have h2 : ⟪vQ m, vQ m⟫_ℝ = 1 := by simp
      have h3 : ⟪vQ i, vQ m⟫_ℝ = 0 := by simp [him]
      rw [h1, h2, h3]
      simp [him]
  have heuler : ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i = f x := by
    rw [← hpde_f x]
    exact ΨH.euler_one_homog (αT.val x) Q lam hQ hQ' hdiag (αT.val_symm x) (hadm x)
  have hcurv_eq :
      ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i *
        (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i) =
      τ * f x - τ * rotMat Q (matGrad Ψ.val (αT.val x)) m m * lam m := by
    have hsum :
        (∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i *
          (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i)) =
        ∑ i : Fin n, if i = m then 0 else τ * (rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hRm_val i]
      by_cases him : i = m <;> simp [him]; ring
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
      ext i; simp [Finset.mem_erase]
    rw [hcompl, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ m), heuler]; ring
  have hr_vm : r.toFun x (vQ m) (vQ m) = lam m := by
    have h1 : r.toFun x (vQ m) (vQ m) = rotMat Q (αT.val x) m m := by
      simp only [vQ, rotateBasis_apply, rotMat_apply, αT, SmoothBilinSection.toSmoothSymTensor,
        Matrix.of_apply]
      have hsum : ∀ (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          (c : Fin n → ℝ) (u : Fin n → TangentSpace I x),
          B (∑ i, c i • u i) (∑ j, c j • u j) = ∑ i, ∑ j, c i * c j * B (u i) (u j) := by
        intro B c u
        have hL : B (∑ i, c i • u i) = ∑ i, c i • B (u i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul B (c i) (u i)
        rw [hL, sf_clm_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sf_clm_smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; ring
      exact hsum (r.toFun x) (fun p => Q p m) (fun p => tangentBasisAt I hn x p)
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
  have hf_m := hf_ineq x (vQ m) hvm_unit
  rw [hr_vm] at hf_m
  have htau_psi_bnd :
      -(|τ| * ((n : ℝ) ^ 2 * LamF)) * lam m ≤ -(τ * rotMat Q (matGrad Ψ.val (αT.val x)) m m * lam m) := by
    have h1 : τ ≤ |τ| := le_abs_self τ
    have h2 : rotMat Q (matGrad Ψ.val (αT.val x)) m m ≤ (n : ℝ) ^ 2 * LamF := (hF1_bnds m).2
    have h3 : 0 ≤ rotMat Q (matGrad Ψ.val (αT.val x)) m m := le_trans (le_of_lt hlamF) (hF1_bnds m).1
    have hprod : τ * rotMat Q (matGrad Ψ.val (αT.val x)) m m ≤ |τ| * ((n : ℝ) ^ 2 * LamF) := by
      by_cases hτnn : 0 ≤ τ
      · exact mul_le_mul h1 h2 h3 (abs_nonneg τ)
      · have hneg : τ * rotMat Q (matGrad Ψ.val (αT.val x)) m m ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hτnn) h3
        have hpos : 0 ≤ |τ| * ((n : ℝ) ^ 2 * LamF) := by positivity
        linarith
    nlinarith [hlam_nn m]
  have hcfun_bnd : -Mc * lam m ≤ -(cfun x * lam m) := by
    nlinarith [hcfun_le, hlam_nn m]
  have hsqrt_nn : 0 ≤ c₀ * Real.sqrt (∑ a : Fin n, (rotTensor3 Q (αT.deriv1 x) m m a) ^ 2) := by
    positivity
  change 2 * (f x)⁻¹ * (mvfderiv I f x (vQ m)) ^ 2 - hessian I f x (vQ m) (vQ m) +
      ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i *
        (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i) ≥ _
  rw [hcurv_eq]
  have hc₀_eq : c₀ = Mc + |τ| * ((n : ℝ) ^ 2 * LamF) := rfl
  have hcfun_def : cfun x = τ * (q - 1) * f x * (s x)⁻¹ := rfl
  linarith

/-- **Bryan–Ivaki–Scheuer Theorem 2.2 on Hyperbolic Space `ℍ^n`** (`TauCeti.UpperHalfSpace`):
for `n ≥ 1`, `k ≥ 1`, `p + k - 1 < 0`, any `Ψ : SmoothHomogeneousCurvatureFn n Γ`, and smooth
`s, φ > 0` on `ℍ^n` solving `s^{1-p} Ψ(r_{ℍ^n}[s])^k = φ` with `r_{ℍ^n}[s] ≥ 0` in `Γ` and
`r_{ℍ^n}[φ^{-1/(p+k-1)}] ≥ 0`, `r_{ℍ^n}[s] := -∇²s + s g` has **constant rank** on `ℍ^n`. -/
theorem theorem_2_2_lp_cm_hyperbolic {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ}
    (hpk : p + (k : ℝ) - 1 < 0)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    {s φ : HyperbolicSpace n → ℝ}
    (hs_sm : ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) 𝓘(ℝ) ∞ s)
    (hs_pos : ∀ x, 0 < s x)
    (hφ_sm : ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) 𝓘(ℝ) ∞ φ)
    (hφ_pos : ∀ x, 0 < φ x)
    (hpsd : ∀ (x : HyperbolicSpace n)
      (v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) x),
      0 ≤ (hessianAddMetricSection
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (-1) hs_sm).toFun x v v)
    (hadm : ∀ x : HyperbolicSpace n,
      sortedEig (((hessianAddMetricSection
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (-1) hs_sm).toSmoothSymTensor
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (hyperbolicSpace_finrank hn)).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x : HyperbolicSpace n,
      (s x) ^ (1 - p) * (Ψ.val (((hessianAddMetricSection
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (-1) hs_sm).toSmoothSymTensor
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (hyperbolicSpace_finrank hn)).val x)) ^ k = φ x)
    (hφ_cond : ∀ (x : HyperbolicSpace n)
      (v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) x),
      0 ≤ (-1 : ℝ) * hessian 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
            (fun y => (φ y) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1))) x v v +
        (φ x) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1)) * ⟪v, v⟫_ℝ) :
    ∀ x y : HyperbolicSpace n,
      Module.finrank ℝ (LinearMap.ker ((hessianAddMetricSection
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (-1) hs_sm).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((hessianAddMetricSection
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (-1) hs_sm).toFun y).toLinearMap) := by
  have : ConnectedSpace (HyperbolicSpace n) := connectedSpace_hyperbolicSpace n
  exact theorem_2_2_lp_cm_constant_curvature
    𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (hyperbolicSpace_finrank hn)
    (by norm_num) (fun x u v w => TauCeti.UpperHalfSpace.curvatureTensor_eq x u v w)
    Ψ hk (Or.inl ⟨rfl, hpk⟩) hs_sm hs_pos hφ_sm hφ_pos hpsd hadm hpde hφ_cond

/-- **Bryan–Ivaki–Scheuer Theorem 2.2 on the Round Unit Sphere `𝕊^n` (Constant Rank)**:
for `n ≥ 1`, `k ≥ 1`, `p ≥ 1`, any `Ψ : SmoothHomogeneousCurvatureFn n Γ`, and smooth `s, φ > 0`
on `𝕊^n` solving `s^{1-p} Ψ(r_{𝕊^n}[s])^k = φ` with `r_{𝕊^n}[s] ≥ 0` in `Γ` and
`r_{𝕊^n}[φ^{-1/(p+k-1)}] ≥ 0`, `r_{𝕊^n}[s] := ∇²s + s g` has **constant rank** on `𝕊^n`. -/
theorem theorem_2_2_lp_cm_sphere {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    {s φ : RoundSphere n → ℝ}
    (hs_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ s) (hs_pos : ∀ x, 0 < s x)
    (hφ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hpsd : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v)
    (hadm : ∀ x : RoundSphere n,
      sortedEig (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x : RoundSphere n,
      (s x) ^ (1 - p) * (Ψ.val (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val x)) ^ k = φ x)
    (hφ_cond : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ (1 : ℝ) * hessian (𝓡 n) (fun y => (φ y) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1))) x v v +
        (φ x) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1)) * ⟪v, v⟫_ℝ) :
    ∀ x y : RoundSphere n,
      Module.finrank ℝ (LinearMap.ker ((hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun y).toLinearMap) := by
  have : ConnectedSpace (RoundSphere n) := connectedSpace_roundSphere hn
  exact theorem_2_2_lp_cm_constant_curvature (𝓡 n) finrank_euclideanSpace_fin
    (by norm_num) (fun x u v w => by rw [TauCeti.curvatureTensor_sphere, one_smul])
    Ψ hk (Or.inr ⟨rfl, hp⟩) hs_sm hs_pos hφ_sm hφ_pos hpsd hadm hpde hφ_cond

/-- **Bryan–Ivaki–Scheuer Theorem 2.2 on the Round Unit Sphere `𝕊^n` (Full Rank)**:
under the hypotheses of `theorem_2_2_lp_cm_sphere`, `r_{𝕊^n}[s] = ∇²s + s g` is **strictly
positive definite everywhere** on `𝕊^n`. -/
theorem theorem_2_2_lp_cm_sphere_full_rank {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    {s φ : RoundSphere n → ℝ}
    (hs_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ s) (hs_pos : ∀ x, 0 < s x)
    (hφ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hpsd : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v)
    (hadm : ∀ x : RoundSphere n,
      sortedEig (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x : RoundSphere n,
      (s x) ^ (1 - p) * (Ψ.val (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val x)) ^ k = φ x)
    (hφ_cond : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ (1 : ℝ) * hessian (𝓡 n) (fun y => (φ y) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1))) x v v +
        (φ x) ^ (-(1 : ℝ) / (p + (k : ℝ) - 1)) * ⟪v, v⟫_ℝ) :
    ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
      0 < (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v := by
  let r := hessianAddMetricSection (𝓡 n) 1 hs_sm
  have hconst := theorem_2_2_lp_cm_sphere hn hk hp Ψ hs_sm hs_pos hφ_sm hφ_pos hpsd hadm hpde hφ_cond
  have hconst_mat : ∀ x y : RoundSphere n,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin
        ((r.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin
        ((r.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val y))) := fun x y => by
    rw [← r.finrank_ker_eq (𝓡 n) finrank_euclideanSpace_fin x,
      ← r.finrank_ker_eq (𝓡 n) finrank_euclideanSpace_fin y]
    exact hconst x y
  obtain ⟨y₀, hy₀⟩ := exists_posDef_hessianAddMetric_of_compact (𝓡 n) hs_sm hs_pos
  have hpd := posDef_everywhere_of_const_ker
    (fun z => (r.posSemidef_val_iff (𝓡 n) finrank_euclideanSpace_fin z).mp (hpsd z))
    hconst_mat ((r.posDef_val_iff (𝓡 n) finrank_euclideanSpace_fin y₀).mp hy₀)
  exact fun x => (r.posDef_val_iff (𝓡 n) finrank_euclideanSpace_fin x).mpr (hpd x)

/-! ## 5. Bryan–Ivaki–Scheuer Theorem 2.4 (Non-Homogeneous Sum of `σ_k` on `𝕊^n`) -/

/-- Monotonicity of Gårding cones: `Γ_ℓ ⊆ Γ_k` whenever `1 ≤ k ≤ ℓ ≤ n`. -/
lemma gardingCone_subset {n k ℓ : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ ℓ) (hℓn : ℓ ≤ n) :
    (gardingCone n ℓ (le_trans hk1 hkl) hℓn).carrier ⊆
      (gardingCone n k hk1 (le_trans hkl hℓn)).carrier := by
  intro x hx m hm1 hmk
  exact hx m hm1 (le_trans hmk hkl)

/-- Restrict `elemSymmRootCurvatureFn n k` from `Γ_k` to the smaller Gårding cone `Γ_ℓ` (`k ≤ ℓ`). -/
def elemSymmRootOnGarding {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (j : Fin ℓ) :
    SmoothHomogeneousCurvatureFn n (gardingCone n ℓ hℓ1 hℓn) where
  val := (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).val
  orth_inv := (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).orth_inv
  smooth A hA hadm :=
    (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).smooth A hA
      (gardingCone_subset (Nat.succ_pos _) (by omega) hℓn hadm)
  pos A hA hadm :=
    (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).pos A hA
      (gardingCone_subset (Nat.succ_pos _) (by omega) hℓn hadm)
  one_homog_nhds A hA hadm :=
    (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).one_homog_nhds A hA
      (gardingCone_subset (Nat.succ_pos _) (by omega) hℓn hadm)
  normalized := (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).normalized
  strictly_elliptic A hA hadm :=
    (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).strictly_elliptic A hA
      (gardingCone_subset (Nat.succ_pos _) (by omega) hℓn hadm)
  inverse_concave := (elemSymmRootCurvatureFn n (j.val + 1) (Nat.succ_pos _) (by omega)).inverse_concave

/-- Power identity: `(Ψ_j(A))^{j+1} = (elemSymmNormConst n (j+1))^{j+1} * elemSymmMatrix (j+1) A`
for every symmetric `Γ_ℓ`-admissible matrix `A`. -/
lemma elemSymmRootOnGarding_pow {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (j : Fin ℓ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hadm : sortedEig hA ∈ (gardingCone n ℓ hℓ1 hℓn).carrier) :
    (elemSymmRootOnGarding hℓ1 hℓn j).val A ^ (j.val + 1) =
      (elemSymmNormConst n (j.val + 1)) ^ (j.val + 1) * elemSymmMatrix (j.val + 1) A := by
  have hσpos : 0 < elemSymmMatrix (j.val + 1) A := by
    rw [elemSymmMatrix_eq_esymmFin_sortedEig hA (j.val + 1)]
    exact hadm (j.val + 1) (Nat.succ_pos _) (by omega)
  change (elemSymmNormConst n (j.val + 1) *
    (elemSymmMatrix (j.val + 1) A) ^ ((1 : ℝ) / ((j.val + 1 : ℕ) : ℝ))) ^ (j.val + 1) = _
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hσpos),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), Real.rpow_one]

/-- **Proved 2nd Geodesic PDE Differentiation for a Non-Homogeneous Sum Equation**
`∑ j, ψ j x * (Ψ j).val (α.val x) ^ (j.val + 1) = φ x` on any smooth Riemannian manifold `(M, g)`! -/
theorem nonhomog_sum_pde_deriv2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n ℓ : ℕ} (hn : Module.finrank ℝ E = n) {Γ : CurvatureCone n}
    (Ψ : Fin ℓ → SmoothHomogeneousCurvatureFn n Γ)
    (ψ : Fin ℓ → M → ℝ) (hψ_sm : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (ψ j))
    (φ : M → ℝ) (hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ)
    (α : SmoothBilinSection I M)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, ∑ j : Fin ℓ, ψ j x * (Ψ j).val ((α.toSmoothSymTensor I hn).val x) ^ (j.val + 1) = φ x)
    (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (m : Fin n) :
    let αT := α.toSmoothSymTensor I hn
    let RM := tauCetiRiemannianManifold (M := M) I hn
    let ΨH := fun j => (Ψ j).toHomogeneousCurvatureFn
    let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (ΨH j).val A ^ (j.val + 1)
    let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
      ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val A ^ j.val * (ΨH j).dA A a b
    let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
      ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val A ^ j.val * (ΨH j).d2A A a b c d +
      ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val A ^ (j.val - 1) *
        (ΨH j).dA A a b * (ΨH j).dA A c d
    (∑ i, ∑ r, ∑ u, ∑ v,
        rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (αT.val x) a b c d) i r u v *
          rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) +
    2 * (∑ i, ∑ r,
        rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, RM.grad (ψ j) x k * σ1 j (αT.val x) a b) m i r *
          rotTensor3 Q (αT.deriv1 x) i r m) +
    (∑ i, ∑ r,
        rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (αT.val x) a b) i r *
          rotTensor4 Q (αT.deriv2 x) i r m m) +
    rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, RM.hess (ψ j) x a b * σ j (αT.val x)) -
      RM.hess φ x a b) m m = 0 := by
  intro αT RM ΨH σ σ1 σ2
  let v := rotateBasis (tangentBasisAt I hn x) Q hQ m
  let γ : ℝ → M := fun s => riemannianExp I M x (s • v)
  obtain ⟨A, A', hA_conj, hA0, hA_d1, hA'0, hA''0⟩ :=
    α.exists_geodesic_matrix_derivs I hn x hQ m
  have hA0_sym : (A 0).IsHermitian := by
    rw [hA0]; exact rotMat_isHermitian Q (αT.val_symm x)
  have hA0_adm : sortedEig hA0_sym ∈ Γ.carrier := by
    have hrot := sortedEig_rotMat (αT.val_symm x) hQ hQ'
    have heq : sortedEig hA0_sym = sortedEig (αT.val_symm x) :=
      (sortedEig_congr hA0_sym (rotMat_isHermitian Q (αT.val_symm x)) hA0).trans hrot
    rw [heq]; exact hadm x
  have hA'0_sym : (A' 0).IsHermitian := by
    rw [hA'0, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, rotTensor3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by rw [αT.deriv1_symm12 x q p r]; ring
  let A''0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => rotTensor4 Q (αT.deriv2 x) a b m m
  have hA''0_sym : A''0.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [A''0, Matrix.transpose_apply, Matrix.of_apply, rotTensor4]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s' _ => by
        rw [αT.deriv2_symm12 x q p r s']; ring
  -- Along `γ`, the PDE `∑ j, ψ j (γ s) * (Ψ j).val (A s) ^ (j+1) - φ (γ s) = 0` holds near `0`!
  have hpde_γ : (fun s => (∑ j : Fin ℓ, ψ j (γ s) * (Ψ j).val (A s) ^ (j.val + 1)) - φ (γ s)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => (0 : ℝ) := by
    filter_upwards [hA_conj] with s ⟨O, hO, hO', hAs⟩
    have hsum : (∑ j : Fin ℓ, ψ j (γ s) * (Ψ j).val (A s) ^ (j.val + 1)) = φ (γ s) := by
      have : (∑ j : Fin ℓ, ψ j (γ s) * (Ψ j).val (A s) ^ (j.val + 1)) =
          ∑ j : Fin ℓ, ψ j (γ s) * (Ψ j).val (αT.val (γ s)) ^ (j.val + 1) :=
        Finset.sum_congr rfl fun j _ => by rw [hAs, (Ψ j).orth_inv _ O hO hO']
      rw [this, hpde (γ s)]
    linarith
  -- Compute 1st & 2nd derivatives of each `s ↦ (Ψ j).val (A s) ^ (j+1)` near `0` and at `0`!
  have hterm_derivs : ∀ j : Fin ℓ,
      let g : ℝ → ℝ := fun s => (Ψ j).val (A s)
      let g' : ℝ → ℝ := fun s => fderiv ℝ (Ψ j).val (A s) (A' s)
      let g''0 : ℝ := fderiv ℝ (fderiv ℝ (Ψ j).val) (A 0) (A' 0) (A' 0) + fderiv ℝ (Ψ j).val (A 0) A''0
      let h : ℝ → ℝ := fun s => g s ^ (j.val + 1)
      let h' : ℝ → ℝ := fun s => ((j.val + 1 : ℕ) : ℝ) * g s ^ j.val * g' s
      let h''0 : ℝ := ((j.val + 1 : ℕ) : ℝ) * g 0 ^ j.val * g''0 +
        ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * g 0 ^ (j.val - 1) * (g' 0) ^ 2
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h' s) s) ∧ HasDerivAt h' h''0 0 := by
    intro j g g' g''0 h h' h''0
    have hΨ_c2 : ContDiffAt ℝ 2 (Ψ j).val (A 0) := (Ψ j).smooth (A 0) hA0_sym hA0_adm
    have hΨ_diff_ev : ∀ᶠ X in 𝓝 (A 0), DifferentiableAt ℝ (Ψ j).val X :=
      (hΨ_c2.eventually (by norm_num)).mono fun X hX => hX.differentiableAt (by norm_num)
    have hg_d1_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g' s) s := by
      filter_upwards [hA_d1, hA_d1.self_of_nhds.continuousAt.tendsto.eventually hΨ_diff_ev] with s hs hΨs
      exact hΨs.hasFDerivAt.comp_hasDerivAt s hs
    have hFD_diff : DifferentiableAt ℝ (fderiv ℝ (Ψ j).val) (A 0) :=
      (hΨ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hg_d2 : HasDerivAt g' g''0 0 :=
      (hFD_diff.hasFDerivAt.comp_hasDerivAt 0 hA_d1.self_of_nhds).clm_apply hA''0
    refine ⟨hg_d1_ev.mono fun s hs => (hs.pow (j.val + 1)).congr_deriv (by dsimp only [h']; push_cast; ring), ?_⟩
    have hpow : HasDerivAt (fun s => ((j.val + 1 : ℕ) : ℝ) * g s ^ j.val)
        (((j.val + 1 : ℕ) : ℝ) * ((j.val : ℝ) * g 0 ^ (j.val - 1) * g' 0)) 0 :=
      (hg_d1_ev.self_of_nhds.pow j.val).const_mul _
    exact (hpow.mul hg_d2).congr_deriv (by ring)
  -- For any smooth scalar `u : M → ℝ`, `s ↦ u (γ s)` has 1st deriv `deriv (u ∘ γ)` near `0` and 2nd deriv `hessian I u x v v` at `0`!
  have hscalar_d2 : ∀ (u : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => u (γ t)) (deriv (fun t => u (γ t)) s) s) ∧
      deriv (fun t => u (γ t)) 0 = rotVec Q (RM.grad u x) m ∧
      HasDerivAt (fun s => deriv (fun t => u (γ t)) s) (rotMat Q (RM.hess u x) m m) 0 := by
    intro u hu
    obtain ⟨Rx, hRx_pos, hNx⟩ := exists_isNormalDomain_ball (I := I) (M := M) x
    have hlin : ContDiff ℝ ∞ (fun s : ℝ => s • v) := contDiff_id.smul contDiff_const
    have h0mem : (0 : ℝ) • v ∈ Metric.ball (0 : TangentSpace I x) Rx := by
      rw [zero_smul]; exact Metric.mem_ball_self hRx_pos
    have hball_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), s • v ∈ Metric.ball (0 : TangentSpace I x) Rx :=
      (hlin.continuous.continuousAt).tendsto.eventually (Metric.isOpen_ball.mem_nhds h0mem)
    have hdiff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => u (γ t)) s := by
      filter_upwards [hball_nhds] with s hs
      have hγs : ContMDiffAt 𝓘(ℝ) I ∞ γ s :=
        (contMDiffAt_riemannianExp (I := I) (hNx.subset_expDomain hs)).comp
          (f := fun r : ℝ => r • v) s hlin.contMDiff.contMDiffAt
      exact ((hu (γ s)).comp s hγs).mdifferentiableAt (by simp) |>.differentiableAt
    have hd1_0 : HasDerivAt (fun t => u (γ t)) (mvfderiv I u x v) 0 :=
      TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul ((hu x).mdifferentiableAt (by simp)) v
    have hd2_0 : HasDerivAt (fun s => deriv (fun t => u (γ t)) s) (hessian I u x v v) 0 :=
      TauCeti.Manifold.hasDerivAt_deriv_comp_riemannianExp ((hu x).of_le (by simp)) v
    refine ⟨hdiff_ev.mono fun s hs => hs.hasDerivAt, ?_, ?_⟩
    · rw [hd1_0.deriv, ← rotVec_grad_eq_mvfderiv I hn hQ m]
    · rwa [← rotMat_hess_eq_hessian I hn hQ m] at hd2_0
  -- Differentiate the full sum `F(γ s)` twice at `s = 0` and equate to `0`!
  have hprod_d2 : ∀ j : Fin ℓ,
      let g0 := (Ψ j).val (A 0)
      let g'0 := fderiv ℝ (Ψ j).val (A 0) (A' 0)
      let g''0 := fderiv ℝ (fderiv ℝ (Ψ j).val) (A 0) (A' 0) (A' 0) + fderiv ℝ (Ψ j).val (A 0) A''0
      let h0 := g0 ^ (j.val + 1)
      let h'0 := ((j.val + 1 : ℕ) : ℝ) * g0 ^ j.val * g'0
      let h''0 := ((j.val + 1 : ℕ) : ℝ) * g0 ^ j.val * g''0 +
        ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * g0 ^ (j.val - 1) * (g'0) ^ 2
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => ψ j (γ t) * (Ψ j).val (A t) ^ (j.val + 1))
        (deriv (fun t => ψ j (γ t)) s * (Ψ j).val (A s) ^ (j.val + 1) +
          ψ j (γ s) * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A s) ^ j.val *
            fderiv ℝ (Ψ j).val (A s) (A' s))) s) ∧
      HasDerivAt (fun s => deriv (fun t => ψ j (γ t)) s * (Ψ j).val (A s) ^ (j.val + 1) +
          ψ j (γ s) * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A s) ^ j.val *
            fderiv ℝ (Ψ j).val (A s) (A' s)))
        (rotMat Q (RM.hess (ψ j) x) m m * h0 + 2 * rotVec Q (RM.grad (ψ j) x) m * h'0 +
          ψ j x * h''0) 0 := by
    intro j g0 g'0 g''0 h0 h'0 h''0
    obtain ⟨hh_ev, hh_d2⟩ := hterm_derivs j
    obtain ⟨hψ_ev, hψ_d1_0, hψ_d2_0⟩ := hscalar_d2 (ψ j) (hψ_sm j)
    refine ⟨?_, ?_⟩
    · filter_upwards [hψ_ev, hh_ev] with s h1 h2
      exact h1.mul h2
    · have h1 := hψ_d2_0.mul hh_ev.self_of_nhds
      have h2 := hψ_ev.self_of_nhds.mul hh_d2
      have hγ0 : γ 0 = x := by simp [γ]
      refine (h1.add h2).congr_deriv ?_
      rw [hψ_d1_0, hγ0]; ring
  obtain ⟨hφ_ev, _, hφ_d2_0⟩ := hscalar_d2 φ hφ_sm
  -- Assemble the 1st derivative near `0` and 2nd derivative at `0` of the entire PDE!
  have hF_d1_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => (∑ j : Fin ℓ, ψ j (γ t) * (Ψ j).val (A t) ^ (j.val + 1)) - φ (γ t))
        ((∑ j : Fin ℓ, (deriv (fun t => ψ j (γ t)) s * (Ψ j).val (A s) ^ (j.val + 1) +
          ψ j (γ s) * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A s) ^ j.val *
            fderiv ℝ (Ψ j).val (A s) (A' s)))) - deriv (fun t => φ (γ t)) s) s := by
    have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j ∈ (Finset.univ : Finset (Fin ℓ)),
        HasDerivAt (fun t => ψ j (γ t) * (Ψ j).val (A t) ^ (j.val + 1))
          (deriv (fun t => ψ j (γ t)) s * (Ψ j).val (A s) ^ (j.val + 1) +
            ψ j (γ s) * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A s) ^ j.val *
              fderiv ℝ (Ψ j).val (A s) (A' s))) s :=
      Filter.eventually_all.mpr fun j => (hprod_d2 j).1.mono fun s hs _ => hs
    filter_upwards [hall, hφ_ev] with s hs hφs
    exact (HasDerivAt.fun_sum hs).sub hφs
  have hF_d2_0 :
      (∑ j : Fin ℓ,
        (rotMat Q (RM.hess (ψ j) x) m m * (Ψ j).val (A 0) ^ (j.val + 1) +
          2 * rotVec Q (RM.grad (ψ j) x) m *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A 0) ^ j.val * fderiv ℝ (Ψ j).val (A 0) (A' 0)) +
          ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A 0) ^ j.val *
              (fderiv ℝ (fderiv ℝ (Ψ j).val) (A 0) (A' 0) (A' 0) + fderiv ℝ (Ψ j).val (A 0) A''0) +
            ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val (A 0) ^ (j.val - 1) *
              (fderiv ℝ (Ψ j).val (A 0) (A' 0)) ^ 2))) -
        rotMat Q (RM.hess φ x) m m = 0 := by
    have hsum_d2 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hprod_d2 j).2).sub hφ_d2_0
    have hev_d1 : (fun s => (∑ j : Fin ℓ, (deriv (fun t => ψ j (γ t)) s * (Ψ j).val (A s) ^ (j.val + 1) +
        ψ j (γ s) * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A s) ^ j.val *
          fderiv ℝ (Ψ j).val (A s) (A' s)))) - deriv (fun t => φ (γ t)) s) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => (0 : ℝ) := by
      filter_upwards [hF_d1_ev, hpde_γ.eventuallyEq_nhds] with s hd1 heq
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
      exact (hd1.congr_of_eventuallyEq heq.symm).unique h0
    exact (hsum_d2.congr_of_eventuallyEq hev_d1.symm).unique (hasDerivAt_const 0 0)
  -- Express `g0, g'0, g''0` in `rotMat` and `rotTensor4` and match the target 4-term sum!
  have hΨ_val_eq : ∀ j : Fin ℓ, (Ψ j).val (A 0) = (ΨH j).val (αT.val x) := fun j => by
    rw [hA0, (Ψ j).orth_inv _ Q hQ hQ']; rfl
  have hgrad_rot : ∀ (j : Fin ℓ) (i r : Fin n),
      matGrad (Ψ j).val (A 0) i r = rotMat Q ((ΨH j).dA (αT.val x)) i r := fun j i r => by
    rw [hA0]
    exact matGrad_rotMat (Ψ j).orth_inv hQ hQ'
      (by rw [← hA0]; exact ((Ψ j).smooth (A 0) hA0_sym hA0_adm).differentiableAt (by norm_num)) i r
  have hhess_rot : ∀ (j : Fin ℓ) (i r u v : Fin n),
      matHess (Ψ j).val (A 0) i r u v = rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v := fun j i r u v => by
    rw [hA0]
    exact matHess_rotMat (Ψ j).orth_inv hQ hQ'
      (by rw [← hA0]; exact (Ψ j).smooth (A 0) hA0_sym hA0_adm) i r u v
  have hg'0_eq : ∀ j : Fin ℓ, fderiv ℝ (Ψ j).val (A 0) (A' 0) =
      ∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor3 Q (αT.deriv1 x) i r m := fun j => by
    rw [fderiv_apply_hermitian (Ψ j).val (A 0) hA'0_sym]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
      rw [hgrad_rot j i r, hA'0, Matrix.of_apply]
  have hg''0_eq : ∀ j : Fin ℓ,
      fderiv ℝ (fderiv ℝ (Ψ j).val) (A 0) (A' 0) (A' 0) + fderiv ℝ (Ψ j).val (A 0) A''0 =
      (∑ i, ∑ r, ∑ u, ∑ v, rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v *
          rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) +
        (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor4 Q (αT.deriv2 x) i r m m) := fun j => by
    rw [fderiv2_apply_hermitian (Ψ j).val (A 0) hA'0_sym hA'0_sym,
      fderiv_apply_hermitian (Ψ j).val (A 0) hA''0_sym]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          rw [hhess_rot j i r u v, hA'0, Matrix.of_apply, Matrix.of_apply]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
        rw [hgrad_rot j i r]; rfl
  -- Match the 4 sums of the goal against `hF_d2_0`!
  have hT1 :
      (∑ i, ∑ r, ∑ u, ∑ v,
        rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (αT.val x) a b c d) i r u v *
          rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) =
      ∑ j : Fin ℓ, ψ j x *
        (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val *
            (∑ i, ∑ r, ∑ u, ∑ v, rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v *
              rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val (αT.val x) ^ (j.val - 1) *
            (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor3 Q (αT.deriv1 x) i r m) ^ 2) := by
    have hrot : ∀ i r u v,
        rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (αT.val x) a b c d) i r u v =
        ∑ j : Fin ℓ,
          ((ψ j x * ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) *
              rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v +
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val (αT.val x) ^ (j.val - 1)) *
              rotMat Q ((ΨH j).dA (αT.val x)) i r * rotMat Q ((ΨH j).dA (αT.val x)) u v) := fun i r u v => by
      rw [rotTensor4_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun a b c d => ψ j x * σ2 j (αT.val x) a b c d) =
          (fun a b c d =>
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) * (ΨH j).d2A (αT.val x) a b c d +
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val (αT.val x) ^ (j.val - 1)) *
              (ΨH j).dA (αT.val x) a b * (ΨH j).dA (αT.val x) c d) := by
        funext a b c d; simp only [σ2]; ring
      rw [hrew, rotTensor4_add, rotTensor4_const_mul, rotTensor4_outer_sq]
    simp_rw [hrot, Finset.sum_mul]
    rw [sum4_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hp1 :
        (∑ i, ∑ r, ∑ u, ∑ v,
          (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) *
            rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v *
            rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) =
        (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) *
          (∑ i, ∑ r, ∑ u, ∑ v, rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v *
            rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hp2 := sum4_outer_sq (rotMat Q ((ΨH j).dA (αT.val x)))
      (fun i r => rotTensor3 Q (αT.deriv1 x) i r m)
      (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val (αT.val x) ^ (j.val - 1))
    rw [hp1, hp2]; ring
  have hT2 :
      (∑ i, ∑ r,
        rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, RM.grad (ψ j) x k * σ1 j (αT.val x) a b) m i r *
          rotTensor3 Q (αT.deriv1 x) i r m) =
      ∑ j : Fin ℓ, rotVec Q (RM.grad (ψ j) x) m *
        (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val *
          (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor3 Q (αT.deriv1 x) i r m)) := by
    have hrot : ∀ i r,
        rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, RM.grad (ψ j) x k * σ1 j (αT.val x) a b) m i r =
        ∑ j : Fin ℓ, rotVec Q (RM.grad (ψ j) x) m *
          ((((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) *
            rotMat Q ((ΨH j).dA (αT.val x)) i r) := fun i r => by
      rw [rotTensor3_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun k a b => RM.grad (ψ j) x k * σ1 j (αT.val x) a b) =
          (fun k a b => RM.grad (ψ j) x k *
            ((((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) * (ΨH j).dA (αT.val x) a b)) := by
        funext k a b; simp only [σ1]
      rw [hrew, rotTensor3_outer]
    simp_rw [hrot, Finset.sum_mul]
    rw [sum2_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  have hT3 :
      (∑ i, ∑ r,
        rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (αT.val x) a b) i r *
          rotTensor4 Q (αT.deriv2 x) i r m m) =
      ∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val *
        (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor4 Q (αT.deriv2 x) i r m m)) := by
    have hrot : ∀ i r,
        rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (αT.val x) a b) i r =
        ∑ j : Fin ℓ, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) *
          rotMat Q ((ΨH j).dA (αT.val x)) i r := fun i r => by
      have hrew : (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (αT.val x) a b) =
          Matrix.of fun a b => ∑ j : Fin ℓ,
            (Matrix.of fun u v =>
              (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val) * (ΨH j).dA (αT.val x) u v) a b := by
        ext a b; simp only [Matrix.of_apply, σ1]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, rotMat_finset_sum]
      refine Finset.sum_congr rfl fun j _ => rotMat_const_mul Q ((ΨH j).dA (αT.val x)) _ i r
    simp_rw [hrot, Finset.sum_mul]
    rw [sum2_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  have hT4 :
      rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, RM.hess (ψ j) x a b * σ j (αT.val x)) -
        RM.hess φ x a b) m m =
      (∑ j : Fin ℓ, rotMat Q (RM.hess (ψ j) x) m m * (ΨH j).val (αT.val x) ^ (j.val + 1)) -
        rotMat Q (RM.hess φ x) m m := by
    have hsplit : rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, RM.hess (ψ j) x a b * σ j (αT.val x)) -
        RM.hess φ x a b) m m =
        rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ,
          (Matrix.of fun u v => (ΨH j).val (αT.val x) ^ (j.val + 1) * RM.hess (ψ j) x u v) a b) m m -
        rotMat Q (RM.hess φ x) m m := by
      simp only [rotMat_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, σ]
      refine congrArg (· - _) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, rotMat_finset_sum]
    refine congrArg (· - _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [rotMat_const_mul Q (RM.hess (ψ j) x) _ m m]; ring
  rw [hT1, hT2, hT3, hT4]
  have hsum_combine :
      (∑ j : Fin ℓ, ψ j x *
        (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val *
            (∑ i, ∑ r, ∑ u, ∑ v, rotTensor4 Q ((ΨH j).d2A (αT.val x)) i r u v *
              rotTensor3 Q (αT.deriv1 x) i r m * rotTensor3 Q (αT.deriv1 x) u v m) +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val (αT.val x) ^ (j.val - 1) *
            (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor3 Q (αT.deriv1 x) i r m) ^ 2)) +
      2 * (∑ j : Fin ℓ, rotVec Q (RM.grad (ψ j) x) m *
        (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val *
          (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor3 Q (αT.deriv1 x) i r m))) +
      (∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val *
        (∑ i, ∑ r, rotMat Q ((ΨH j).dA (αT.val x)) i r * rotTensor4 Q (αT.deriv2 x) i r m m))) +
      ((∑ j : Fin ℓ, rotMat Q (RM.hess (ψ j) x) m m * (ΨH j).val (αT.val x) ^ (j.val + 1)) -
        rotMat Q (RM.hess φ x) m m) =
      (∑ j : Fin ℓ,
        (rotMat Q (RM.hess (ψ j) x) m m * (Ψ j).val (A 0) ^ (j.val + 1) +
          2 * rotVec Q (RM.grad (ψ j) x) m *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A 0) ^ j.val * fderiv ℝ (Ψ j).val (A 0) (A' 0)) +
          ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A 0) ^ j.val *
              (fderiv ℝ (fderiv ℝ (Ψ j).val) (A 0) (A' 0) (A' 0) + fderiv ℝ (Ψ j).val (A 0) A''0) +
            ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val (A 0) ^ (j.val - 1) *
              (fderiv ℝ (Ψ j).val (A 0) (A' 0)) ^ 2))) -
        rotMat Q (RM.hess φ x) m m := by
    rw [Finset.mul_sum, ← add_sub_assoc]
    refine congrArg (· - rotMat Q (RM.hess φ x) m m) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hΨ_val_eq j, hg'0_eq j, hg''0_eq j]; ring
  rw [hsum_combine]
  exact hF_d2_0

/-- **Proved Local Uniform Bounds for a Non-Homogeneous Sum Equation**
`∑ j, ψ j x * (Ψ j).val (α.val x) ^ (j.val + 1) = φ x` on any smooth Riemannian manifold `(M, g)`,
assembled cleanly from `smooth_homogeneous_local_bounds`! -/
theorem nonhomog_sum_local_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : Module.finrank ℝ E = n) {Γ : CurvatureCone n}
    (Ψ : Fin ℓ → SmoothHomogeneousCurvatureFn n Γ)
    (ψ : Fin ℓ → M → ℝ) (hψ_sm : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (ψ j)) (hψ_pos : ∀ j x, 0 < ψ j x)
    (α : SmoothBilinSection I M)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (x₀ : M) :
    let αT := α.toSmoothSymTensor I hn
    let RM := tauCetiRiemannianManifold (M := M) I hn
    let ΨH := fun j => (Ψ j).toHomogeneousCurvatureFn
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (ΨH j).val A ^ (j.val + 1)
          let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
            ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val A ^ j.val * (ΨH j).dA A a b
          let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
            ((j.val + 1 : ℕ) : ℝ) * (ΨH j).val A ^ j.val * (ΨH j).d2A A a b c d +
            ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val A ^ (j.val - 1) *
              (ΨH j).dA A a b * (ΨH j).dA A c d
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
            ∑ i, ∑ r, (∑ j : Fin ℓ, ψ j x * σ1 j (αT.val x) i r) * v i * v r) ∧
          (∀ i r, |∑ j : Fin ℓ, ψ j x * σ1 j (αT.val x) i r| ≤ LamF) ∧
          (∀ i r u v, |∑ j : Fin ℓ, ψ j x * σ2 j (αT.val x) i r u v| ≤ Mbound) ∧
          (∀ i r u v, |∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
            ψ j x * (σ1 j (αT.val x) i r * σ1 j (αT.val x) u v / σ j (αT.val x))| ≤ Mbound) ∧
          (∀ m i r, |∑ j : Fin ℓ, RM.grad (ψ j) x m * σ1 j (αT.val x) i r| ≤ Mbound) ∧
          (∀ i r u v, |RM.Rm x i r u v| ≤ Mbound) ∧
          (∀ a b c, |αT.deriv1 x a b c| ≤ Mbound) := by
  intro αT RM ΨH
  -- Combine per-term local bounds from `smooth_homogeneous_local_bounds`!
  have hper : ∀ j : Fin ℓ, ∃ Uj : Set M, IsOpen Uj ∧ x₀ ∈ Uj ∧
      ∃ (lj Lj Mj : ℝ), 0 < lj ∧ 0 ≤ Lj ∧ 0 ≤ Mj ∧
        ∀ x ∈ Uj,
          (∀ v : Fin n → ℝ, lj * (∑ i, (v i) ^ 2) ≤
            ∑ i, ∑ r, matGrad (Ψ j).val (αT.val x) i r * v i * v r) ∧
          (∀ i r, |matGrad (Ψ j).val (αT.val x) i r| ≤ Lj) ∧
          (∀ i r u v, |matHess (Ψ j).val (αT.val x) i r u v| ≤ Mj) ∧
          (∀ i r u v, |(2 / (Ψ j).val (αT.val x)) *
            matGrad (Ψ j).val (αT.val x) i r * matGrad (Ψ j).val (αT.val x) u v| ≤ Mj) ∧
          (∀ i r u v, |RM.Rm x i r u v| ≤ Mj) ∧
          (∀ a b c, |αT.deriv1 x a b c| ≤ Mj) := fun j =>
    smooth_homogeneous_local_bounds I hn (Ψ j) α hadm x₀
  choose Uj hUj_o hx₀j lj Lj Mj hlj hLj hMj hUj using hper
  -- Also bound `ψ j x` from below and above, `‖mgradient I (ψ j) x‖` from above, and `(Ψ j).val (αT.val x)` from below and above near `x₀`!
  have hψ_loc : ∀ j : Fin ℓ, ∃ Vj : Set M, IsOpen Vj ∧ x₀ ∈ Vj ∧
      ∃ (cmin cmax dgmax : ℝ), 0 < cmin ∧ 0 ≤ cmax ∧ 0 ≤ dgmax ∧
        ∀ x ∈ Vj, cmin ≤ ψ j x ∧ ψ j x ≤ cmax ∧ ‖mgradient I (ψ j) x‖ ≤ dgmax := by
    intro j
    have hcψ : Continuous (ψ j) := (hψ_sm j).continuous
    have hng : Continuous (fun x => ‖mgradient I (ψ j) x‖) := by
      have hgrad_sm : ContMDiff I I.tangent ∞ (T% (mgradient I (ψ j))) :=
        TauCeti.Manifold.contMDiff_mgradient (hψ_sm j)
      have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun x => ⟪mgradient I (ψ j) x, mgradient I (ψ j) x⟫_ℝ) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
          hgrad_sm hgrad_sm
      have heq : (fun x => ‖mgradient I (ψ j) x‖) =
          fun x => Real.sqrt ⟪mgradient I (ψ j) x, mgradient I (ψ j) x⟫_ℝ :=
        funext fun x => norm_eq_sqrt_real_inner _
      rw [heq]
      exact Real.continuous_sqrt.comp hsq.continuous
    let Vj : Set M := {x | ψ j x₀ / 2 < ψ j x} ∩ {x | ψ j x < ψ j x₀ + 1} ∩
      {x | ‖mgradient I (ψ j) x‖ < ‖mgradient I (ψ j) x₀‖ + 1}
    refine ⟨Vj, ((isOpen_Ioi.preimage hcψ).inter (isOpen_Iio.preimage hcψ)).inter
      (isOpen_Iio.preimage hng),
      ⟨⟨show ψ j x₀ / 2 < ψ j x₀ by linarith [hψ_pos j x₀],
        show ψ j x₀ < ψ j x₀ + 1 by linarith⟩,
        show ‖mgradient I (ψ j) x₀‖ < ‖mgradient I (ψ j) x₀‖ + 1 by linarith⟩,
      ψ j x₀ / 2, ψ j x₀ + 1, ‖mgradient I (ψ j) x₀‖ + 1,
      half_pos (hψ_pos j x₀), by linarith [hψ_pos j x₀], by positivity,
      fun x ⟨⟨h1, h2⟩, h3⟩ => ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩⟩
  choose Vj hVj_o hx₀V cmin cmax dgmax hcmin hcmax hdgmax hVj using hψ_loc
  -- Continuity of `x ↦ (Ψ j).val (αT.val x)` near `x₀` via `αT.local_frame_cont`!
  have hΨval_loc : ∀ j : Fin ℓ, ∃ Wj : Set M, IsOpen Wj ∧ x₀ ∈ Wj ∧
      ∃ (vmin vmax : ℝ), 0 < vmin ∧ 0 ≤ vmax ∧
        ∀ x ∈ Wj, vmin ≤ (Ψ j).val (αT.val x) ∧ (Ψ j).val (αT.val x) ≤ vmax := by
    intro j
    obtain ⟨U₀, hU₀_o, hx₀U₀, Qloc, hQloc, hQcont⟩ := αT.local_frame_cont x₀
    have hcont : ContinuousAt (fun x => (Ψ j).val (αT.val x)) x₀ := by
      have heq : (fun x => (Ψ j).val (αT.val x)) =ᶠ[𝓝 x₀]
          fun x => (Ψ j).val (rotMat (Qloc x) (αT.val x)) := by
        filter_upwards [hU₀_o.mem_nhds hx₀U₀] with x hx
        exact ((Ψ j).orth_inv (αT.val x) (Qloc x) (hQloc x hx).1 (hQloc x hx).2).symm
      have hsym0 : (rotMat (Qloc x₀) (αT.val x₀)).IsHermitian :=
        rotMat_isHermitian (Qloc x₀) (αT.val_symm x₀)
      have hadm0 : sortedEig hsym0 ∈ Γ.carrier := by
        rw [sortedEig_rotMat (αT.val_symm x₀) (hQloc x₀ hx₀U₀).1 (hQloc x₀ hx₀U₀).2]
        exact hadm x₀
      have hΨcont := ((Ψ j).smooth _ hsym0 hadm0).continuousAt
      exact (ContinuousAt.comp (g := (Ψ j).val) (f := fun x => rotMat (Qloc x) (αT.val x))
        hΨcont (hQcont.continuousAt (hU₀_o.mem_nhds hx₀U₀))).congr heq.symm
    have hv0 : 0 < (Ψ j).val (αT.val x₀) := (Ψ j).pos _ (αT.val_symm x₀) (hadm x₀)
    have hnhds : ∀ᶠ x in 𝓝 x₀, (Ψ j).val (αT.val x₀) / 2 < (Ψ j).val (αT.val x) ∧
        (Ψ j).val (αT.val x) < (Ψ j).val (αT.val x₀) + 1 :=
      (hcont.eventually (isOpen_Ioi.mem_nhds (show (Ψ j).val (αT.val x₀) / 2 < (Ψ j).val (αT.val x₀) by linarith))).and
        (hcont.eventually (isOpen_Iio.mem_nhds (show (Ψ j).val (αT.val x₀) < (Ψ j).val (αT.val x₀) + 1 by linarith)))
    obtain ⟨Wj, hWj_sub, hWj_o, hx₀W⟩ := mem_nhds_iff.mp hnhds
    exact ⟨Wj, hWj_o, hx₀W, (Ψ j).val (αT.val x₀) / 2, (Ψ j).val (αT.val x₀) + 1,
      half_pos hv0, by linarith, fun x hx => ⟨le_of_lt (hWj_sub hx).1, le_of_lt (hWj_sub hx).2⟩⟩
  choose Wj hWj_o hx₀W vmin vmax hvmin hvmax hWj using hΨval_loc
  -- Intersect all finitely many open neighborhoods!
  let U : Set M := ⋂ j : Fin ℓ, (Uj j ∩ Vj j ∩ Wj j)
  have hU_o : IsOpen U := isOpen_iInter_of_finite fun j => ((hUj_o j).inter (hVj_o j)).inter (hWj_o j)
  have hx₀U : x₀ ∈ U := Set.mem_iInter.mpr fun j => ⟨⟨hx₀j j, hx₀V j⟩, hx₀W j⟩
  -- Construct uniform constants `lamF > 0`, `LamF ≥ 0`, `Mbound ≥ 0`!
  let lamF : ℝ := ∑ j : Fin ℓ, cmin j * ((j.val + 1 : ℕ) : ℝ) * (vmin j) ^ j.val * lj j
  have hlamF_pos : 0 < lamF := by
    let j0 : Fin ℓ := ⟨0, by omega⟩
    refine Finset.sum_pos' (fun j _ => by
      have := hlj j; have := hcmin j; have := hvmin j; positivity)
      ⟨j0, Finset.mem_univ j0, by
        have := hlj j0; have := hcmin j0; have := hvmin j0; positivity⟩
  let S1 : Fin ℓ → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) * (vmax j) ^ j.val * Lj j
  have hS1_nn : ∀ j, 0 ≤ S1 j := fun j => by
    have := hvmax j; have := hLj j; positivity
  let LamF : ℝ := ∑ j : Fin ℓ, cmax j * S1 j
  have hLamF_nn : 0 ≤ LamF := Finset.sum_nonneg fun j _ => mul_nonneg (hcmax j) (hS1_nn j)
  let B_d2A : ℝ := ∑ j : Fin ℓ, cmax j *
    (((j.val + 1 : ℕ) : ℝ) * (vmax j) ^ j.val * Mj j +
      ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (vmax j) ^ (j.val - 1) * (Lj j) ^ 2)
  let B_Phi : ℝ := ∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
    cmax j * ((S1 j) ^ 2 / (vmin j) ^ (j.val + 1))
  let B_dxdA : ℝ := ∑ j : Fin ℓ, dgmax j * S1 j
  let j0 : Fin ℓ := ⟨0, by omega⟩
  let Mbound : ℝ := max (max B_d2A B_Phi) (max B_dxdA (Mj j0))
  have hMb_nn : 0 ≤ Mbound :=
    le_trans (hMj j0) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨U, hU_o, hx₀U, lamF, LamF, Mbound, hlamF_pos, hLamF_nn, hMb_nn, fun x hxU => ?_⟩
  have hx_all : ∀ j : Fin ℓ, x ∈ Uj j ∧ x ∈ Vj j ∧ x ∈ Wj j := fun j => by
    have h := Set.mem_iInter.mp hxU j; exact ⟨h.1.1, h.1.2, h.2⟩
  have hσ1_bnd : ∀ (j : Fin ℓ) (i r : Fin n),
      |((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).dA (αT.val x) i r| ≤ S1 j := by
    intro j i r
    have h1 := (hUj j x (hx_all j).1).2.1 i r
    have h2 := (hWj j x (hx_all j).2.2).2
    have h3 : 0 ≤ (Ψ j).val (αT.val x) := le_trans (le_of_lt (hvmin j)) (hWj j x (hx_all j).2.2).1
    change |((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val * matGrad (Ψ j).val (αT.val x) i r| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg h3 _)]
    have hpow : (Ψ j).val (αT.val x) ^ j.val ≤ (vmax j) ^ j.val := pow_le_pow_left₀ h3 h2 _
    have hp1 : ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val ≤
        ((j.val + 1 : ℕ) : ℝ) * (vmax j) ^ j.val := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    exact mul_le_mul hp1 h1 (abs_nonneg _) (by have := hvmax j; positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_,
    fun i r u v => le_trans ((hUj j0 x (hx_all j0).1).2.2.2.2.1 i r u v)
      (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun a b c => le_trans ((hUj j0 x (hx_all j0).1).2.2.2.2.2 a b c)
      (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  · -- Uniform ellipticity!
    intro v
    have hrew : (∑ i, ∑ r, (∑ j : Fin ℓ, ψ j x *
          (((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).dA (αT.val x) i r)) * v i * v r) =
        ∑ j : Fin ℓ, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val) *
          (∑ i, ∑ r, matGrad (Ψ j).val (αT.val x) i r * v i * v r) := by
      simp_rw [Finset.sum_mul]
      rw [sum2_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
        change ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val *
          matGrad (Ψ j).val (αT.val x) i r) * v i * v r = _; ring
    rw [hrew, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcoeff : cmin j * ((j.val + 1 : ℕ) : ℝ) * (vmin j) ^ j.val ≤
        ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val := by
      have hc := (hVj j x (hx_all j).2.1).1
      have hv := (hWj j x (hx_all j).2.2).1
      have hpow : (vmin j) ^ j.val ≤ (Ψ j).val (αT.val x) ^ j.val :=
        pow_le_pow_left₀ (le_of_lt (hvmin j)) hv _
      have h1 : cmin j * ((j.val + 1 : ℕ) : ℝ) ≤ ψ j x * ((j.val + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      exact mul_le_mul h1 hpow (pow_nonneg (le_of_lt (hvmin j)) _)
        (mul_nonneg (le_of_lt (hψ_pos j x)) (Nat.cast_nonneg _))
    have hell := (hUj j x (hx_all j).1).1 v
    have hnn_sum : 0 ≤ lj j * ∑ i, (v i) ^ 2 :=
      mul_nonneg (le_of_lt (hlj j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      cmin j * ((j.val + 1 : ℕ) : ℝ) * (vmin j) ^ j.val * lj j * ∑ i, (v i) ^ 2
          = (cmin j * ((j.val + 1 : ℕ) : ℝ) * (vmin j) ^ j.val) * (lj j * ∑ i, (v i) ^ 2) := by ring
      _ ≤ (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val) *
            (∑ i, ∑ r, matGrad (Ψ j).val (αT.val x) i r * v i * v r) :=
          mul_le_mul hcoeff hell hnn_sum (by
            have := hψ_pos j x
            have hΨnn : 0 ≤ (Ψ j).val (αT.val x) := le_trans (le_of_lt (hvmin j)) (hWj j x (hx_all j).2.2).1
            positivity)
  · -- `|dA| ≤ LamF`!
    intro i r
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_pos (hψ_pos j x)]
    exact mul_le_mul (hVj j x (hx_all j).2.1).2.1 (hσ1_bnd j i r) (abs_nonneg _) (hcmax j)
  · -- `|d2A| ≤ Mbound`!
    intro i r u v
    refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_))
      (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [abs_mul, abs_of_pos (hψ_pos j x)]
    have h3 : 0 ≤ (Ψ j).val (αT.val x) := le_trans (le_of_lt (hvmin j)) (hWj j x (hx_all j).2.2).1
    have h2 := (hWj j x (hx_all j).2.2).2
    have hM := (hUj j x (hx_all j).1).2.2.1 i r u v
    have hL1 := (hUj j x (hx_all j).1).2.1 i r
    have hL2 := (hUj j x (hx_all j).1).2.1 u v
    have hbr : |((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).d2A (αT.val x) i r u v +
        ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (ΨH j).val (αT.val x) ^ (j.val - 1) *
          (ΨH j).dA (αT.val x) i r * (ΨH j).dA (αT.val x) u v| ≤
        ((j.val + 1 : ℕ) : ℝ) * (vmax j) ^ j.val * Mj j +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (vmax j) ^ (j.val - 1) * (Lj j) ^ 2 := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · change |((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (αT.val x) ^ j.val *
            matHess (Ψ j).val (αT.val x) i r u v| ≤ _
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg h3 _)]
        have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 j.val)
          (Nat.cast_nonneg (j.val + 1))
        exact mul_le_mul hp hM (abs_nonneg _) (by have := hvmax j; positivity)
      · change |((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val (αT.val x) ^ (j.val - 1) *
            matGrad (Ψ j).val (αT.val x) i r * matGrad (Ψ j).val (αT.val x) u v| ≤ _
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg h3 _)]
        have hp1 : ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val (αT.val x) ^ (j.val - 1) ≤
            ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (vmax j) ^ (j.val - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 (j.val - 1)) (by positivity)
        have hp2 : |matGrad (Ψ j).val (αT.val x) i r| * |matGrad (Ψ j).val (αT.val x) u v| ≤ (Lj j) ^ 2 := by
          rw [sq]; exact mul_le_mul hL1 hL2 (abs_nonneg _) (hLj j)
        calc
          _ = (((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val (αT.val x) ^ (j.val - 1)) *
                (|matGrad (Ψ j).val (αT.val x) i r| * |matGrad (Ψ j).val (αT.val x) u v|) := by ring
          _ ≤ _ := mul_le_mul hp1 hp2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (by have := hvmax j; positivity)
    exact mul_le_mul (hVj j x (hx_all j).2.1).2.1 hbr (abs_nonneg _) (hcmax j)
  · -- `|Phi| ≤ Mbound`!
    intro i r u v
    refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_))
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have hc1 : 0 ≤ (((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ) := by positivity
    have hσpos : 0 < (ΨH j).val (αT.val x) ^ (j.val + 1) :=
      pow_pos (lt_of_lt_of_le (hvmin j) (hWj j x (hx_all j).2.2).1) _
    dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_pos (hψ_pos j x), abs_div, abs_mul,
      abs_of_pos hσpos]
    have hnum : |((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).dA (αT.val x) i r| *
        |((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).dA (αT.val x) u v| ≤
        (S1 j) ^ 2 := by
      rw [sq]; exact mul_le_mul (hσ1_bnd j i r) (hσ1_bnd j u v) (abs_nonneg _) (hS1_nn j)
    have hden : (vmin j) ^ (j.val + 1) ≤ (ΨH j).val (αT.val x) ^ (j.val + 1) :=
      pow_le_pow_left₀ (le_of_lt (hvmin j)) (hWj j x (hx_all j).2.2).1 _
    have hquot : (|((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).dA (αT.val x) i r| *
        |((j.val + 1 : ℕ) : ℝ) * (ΨH j).val (αT.val x) ^ j.val * (ΨH j).dA (αT.val x) u v|) /
        ((ΨH j).val (αT.val x) ^ (j.val + 1)) ≤ (S1 j) ^ 2 / (vmin j) ^ (j.val + 1) := by
      have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hσpos)
      have h2 := div_le_div_of_nonneg_left (sq_nonneg (S1 j)) (pow_pos (hvmin j) (j.val + 1)) hden
      exact le_trans h1 h2
    have hleft : ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x ≤
        ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * cmax j :=
      mul_le_mul_of_nonneg_left (hVj j x (hx_all j).2.1).2.1 hc1
    exact mul_le_mul hleft hquot (by positivity) (mul_nonneg hc1 (hcmax j))
  · -- `|dxdA| ≤ Mbound`!
    intro m i r
    refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [abs_mul]
    have hgrad_le : |RM.grad (ψ j) x m| ≤ dgmax j := by
      have h1 : RM.grad (ψ j) x m = ⟪mgradient I (ψ j) x, tangentBasisAt I hn x m⟫_ℝ := by
        simp only [RM, tauCetiRiemannianManifold, inner_mgradient]
      rw [h1]
      have hcs := abs_real_inner_le_norm (mgradient I (ψ j) x) (tangentBasisAt I hn x m)
      rw [(tangentBasisAt I hn x).orthonormal.1 m, mul_one] at hcs
      exact le_trans hcs (hVj j x (hx_all j).2.1).2.2
    exact mul_le_mul hgrad_le (hσ1_bnd j i r) (abs_nonneg _) (hdgmax j)

/-- **Bryan–Ivaki–Scheuer Theorem 2.4 (`non-homogeneous-appl`) on the Genuine Round Unit Sphere `𝕊^n`**:

For `1 ≤ ℓ ≤ n`, let `0 < φ ∈ C^∞(𝕊^n)` satisfy `φ g - ∇²φ ≥ 0`, and let `0 < ψ_k ∈ C^∞(𝕊^n)`
(`1 ≤ k ≤ ℓ`) satisfy `ψ_ℓ ≡ 1` and
`∇²ψ_k - (k / (k + 1)) (∇ψ_k ⊗ ∇ψ_k) / ψ_k + (k - 1) ψ_k g ≥ 0` for `1 ≤ k ≤ ℓ - 1`.
If `α` is a genuine Levi-Civita Codazzi, non-negative, `Γ_ℓ`-admissible symmetric `(0,2)`-tensor
on `𝕊^n` solving `∑_{k=1}^ℓ ψ_k(x) σ_k(α) = φ(x)` (with genuine `elemSymmMatrix`), then `α` has
**constant rank** on `𝕊^n`. Zero postulated interfaces! -/
theorem theorem_2_4_nonhomogeneous_sphere {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {ψ : Fin ℓ → RoundSphere n → ℝ}
    (hψ_sm : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (ψ j)) (hψ_pos : ∀ j x, 0 < ψ j x)
    (hψ_last : ∀ x, ψ ⟨ℓ - 1, by omega⟩ x = 1)
    (hψ_cond : ∀ (j : Fin ℓ), j.val < ℓ - 1 →
      ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
        0 ≤ hessian (𝓡 n) (ψ j) x v v -
          (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
            ((mvfderiv (𝓡 n) (ψ j) x v) ^ 2 / ψ j x) +
          (j.val : ℝ) * ψ j x * ⟪v, v⟫_ℝ)
    {φ : RoundSphere n → ℝ} (hφ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ)
    (hφ_cond : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ φ x * ⟪v, v⟫_ℝ - hessian (𝓡 n) φ x v v)
    (α : SmoothBilinSection (𝓡 n) (RoundSphere n))
    (hcod : IsLeviCivitaCodazzi (𝓡 n) α)
    (hpsd : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x), 0 ≤ α.toFun x v v)
    (hadm : ∀ x : RoundSphere n,
      sortedEig ((α.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val_symm x) ∈
        (gardingCone n ℓ hℓ1 hℓn).carrier)
    (hpde : ∀ x : RoundSphere n,
      ∑ j : Fin ℓ, ψ j x * elemSymmMatrix (j.val + 1)
        ((α.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val x) = φ x) :
    ∀ x y : RoundSphere n,
      Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (α.toFun y).toLinearMap) := by
  have : ConnectedSpace (RoundSphere n) := connectedSpace_roundSphere (by omega)
  have : IsManifold (𝓡 n) 2 (RoundSphere n) := isManifold_two_of_inf (𝓡 n)
  have : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : RoundSphere n ↦ TangentSpace (𝓡 n) x) :=
    isContMDiffRiemannianBundle_one_of_inf (𝓡 n)
  let RM := tauCetiRiemannianManifold (M := RoundSphere n) (𝓡 n) finrank_euclideanSpace_fin
  let αT := α.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin
  let Ψ : Fin ℓ → SmoothHomogeneousCurvatureFn n (gardingCone n ℓ hℓ1 hℓn) :=
    elemSymmRootOnGarding hℓ1 hℓn
  let c : Fin ℓ → ℝ := fun j => (elemSymmNormConst n (j.val + 1)) ^ (j.val + 1)
  have hc_pos : ∀ j : Fin ℓ, 0 < c j := fun j =>
    pow_pos (elemSymmNormConst_pos (Nat.succ_pos _) (by omega)) _
  let jlast : Fin ℓ := ⟨ℓ - 1, by omega⟩
  -- Constant rescaling `ψs_j = (c_{ℓ-1} / c_j) ψ_j`, `φs = c_{ℓ-1} φ` preserves all hypotheses!
  let a : Fin ℓ → ℝ := fun j => c jlast / c j
  have ha_pos : ∀ j : Fin ℓ, 0 < a j := fun j => div_pos (hc_pos jlast) (hc_pos j)
  let ψs : Fin ℓ → RoundSphere n → ℝ := fun j x => a j * ψ j x
  let φs : RoundSphere n → ℝ := fun x => c jlast * φ x
  have hψs_sm : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (ψs j) := fun j => contMDiff_const.mul (hψ_sm j)
  have hψs_pos : ∀ j x, 0 < ψs j x := fun j x => mul_pos (ha_pos j) (hψ_pos j x)
  have hφs_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φs := contMDiff_const.mul hφ_sm
  have hψs_last : ∀ x, ψs jlast x = 1 := fun x => by
    simp only [ψs, a, jlast, hψ_last x, mul_one, div_self (ne_of_gt (hc_pos jlast))]
  have hdψs_last : ∀ x m, RM.grad (ψs jlast) x m = 0 := fun x m => by
    have heq : ψs jlast = fun _ => (1 : ℝ) := funext hψs_last
    dsimp only [RM, tauCetiRiemannianManifold]
    rw [heq, mvfderiv_const]; rfl
  have hd2ψs_last : ∀ x p q, RM.hess (ψs jlast) x p q = 0 := fun x p q => by
    have heq : ψs jlast = fun _ => (1 : ℝ) := funext hψs_last
    have h0 : ∀ u w : TangentSpace (𝓡 n) x, hessian (𝓡 n) (fun _ : RoundSphere n => (1 : ℝ)) x u w = 0 := by
      intro u w
      have h1 := TauCeti.Manifold.hessian_add_const (I := 𝓡 n) (fun _ : RoundSphere n => (0 : ℝ)) 1 x u w
      simp only [zero_add] at h1
      rw [h1, (𝓡 n).hessian_eq_inner_leviCivitaConnection_mgradient]
      have hgm : mgradient (𝓡 n) (fun _ : RoundSphere n => (0 : ℝ)) = 0 := by
        funext y; exact ext_inner_right ℝ fun v => by simp
      rw [hgm, (leviCivitaConnection (𝓡 n) (RoundSphere n)).zero]
      simp
    simp only [RM, tauCetiRiemannianManifold, Matrix.of_apply, heq, h0]; norm_num
  have hpde_scaled : ∀ x, ∑ j : Fin ℓ, ψs j x * ((Ψ j).toHomogeneousCurvatureFn).val (αT.val x) ^ (j.val + 1) = φs x := by
    intro x
    have hsum : (∑ j : Fin ℓ, ψs j x * (Ψ j).val (αT.val x) ^ (j.val + 1)) =
        c jlast * ∑ j : Fin ℓ, ψ j x * elemSymmMatrix (j.val + 1) (αT.val x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [elemSymmRootOnGarding_pow hℓ1 hℓn j (αT.val_symm x) (hadm x)]
      simp only [ψs, a, c]
      have hne : (elemSymmNormConst n (j.val + 1)) ^ (j.val + 1) ≠ 0 := ne_of_gt (hc_pos j)
      field_simp [hne]
    exact hsum.trans (by rw [hpde x])
  have hsec_sphere : ∀ (x : RoundSphere n) (Q : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ i m : Fin n, i ≠ m →
      (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m := fun x Q hQ _ i m him => by
    rw [rotTensor4_Rm_eq_riemannCurvatureTensor (𝓡 n) finrank_euclideanSpace_fin hQ i m]
    let vQ := rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ
    exact le_of_eq (roundSphere_riemannCurvatureTensor x (vQ i) (vQ m) (by simp) (by simp) (by simp [him])).symm
  have hψs_cond_rot : ∀ (j : Fin ℓ), j.val < ℓ - 1 →
      ∀ (x : RoundSphere n) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        0 ≤ rotMat Q (Matrix.of (RM.hess (ψs j) x)) m m -
            (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
              ((rotVec Q (RM.grad (ψs j) x) m) ^ 2 / ψs j x) +
            (j.val : ℝ) * ψs j x := by
    intro j hj x Q hQ _ m
    let vm := rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ m
    have hvm_unit : ⟪vm, vm⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        (rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ).orthonormal.1 m,
        one_pow]
    rw [show Matrix.of (RM.hess (ψs j) x) = RM.hess (ψs j) x from rfl,
      rotMat_hess_eq_hessian (𝓡 n) finrank_euclideanSpace_fin hQ m,
      rotVec_grad_eq_mvfderiv (𝓡 n) finrank_euclideanSpace_fin hQ m]
    have hgrad_smul : mvfderiv (𝓡 n) (ψs j) x vm = a j * mvfderiv (𝓡 n) (ψ j) x vm := by
      change mvfderiv (𝓡 n) (fun y => a j * ψ j y) x vm = _
      have := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L vm)
        (mvfderiv_fun_mul (mdifferentiableAt_const (c := a j)) ((hψ_sm j x).mdifferentiableAt (by simp)))
      simp only [mvfderiv_const, sf_clm_add_apply, sf_clm_smul_apply, smul_eq_mul] at this
      have hz0 : (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ) vm = 0 := rfl
      simpa only [hz0, mul_zero, add_zero] using this
    have hhess_smul : hessian (𝓡 n) (ψs j) x vm vm = a j * hessian (𝓡 n) (ψ j) x vm vm :=
      (𝓡 n).hessian_smul_of_mdifferentiableAt_mgradient (a j)
        (mdifferentiableAt_mgradient ((hψ_sm j x).of_le (by simp))) vm vm
    change 0 ≤ hessian (𝓡 n) (ψs j) x vm vm - _ + _
    rw [hhess_smul, hgrad_smul]
    have hcond := hψ_cond j hj x vm
    rw [hvm_unit, mul_one] at hcond
    have halg : a j * hessian (𝓡 n) (ψ j) x vm vm -
        (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
          ((a j * mvfderiv (𝓡 n) (ψ j) x vm) ^ 2 / (a j * ψ j x)) +
        (j.val : ℝ) * (a j * ψ j x) =
        a j * (hessian (𝓡 n) (ψ j) x vm vm -
          (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
            ((mvfderiv (𝓡 n) (ψ j) x vm) ^ 2 / ψ j x) +
          (j.val : ℝ) * ψ j x) := by
      have ha_ne : a j ≠ 0 := ne_of_gt (ha_pos j)
      have hψ_ne : ψ j x ≠ 0 := ne_of_gt (hψ_pos j x)
      field_simp [ha_ne, hψ_ne]
    rw [show ψs j x = a j * ψ j x from rfl, halg]
    exact mul_nonneg (le_of_lt (ha_pos j)) hcond
  have hφs_cond_rot : ∀ (x : RoundSphere n) (Q : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        0 ≤ φs x - rotMat Q (Matrix.of (RM.hess φs x)) m m := by
    intro x Q hQ _ m
    let vm := rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ m
    have hvm_unit : ⟪vm, vm⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        (rotateBasis (tangentBasisAt (𝓡 n) finrank_euclideanSpace_fin x) Q hQ).orthonormal.1 m,
        one_pow]
    rw [show Matrix.of (RM.hess φs x) = RM.hess φs x from rfl,
      rotMat_hess_eq_hessian (𝓡 n) finrank_euclideanSpace_fin hQ m]
    have hhess_smul : hessian (𝓡 n) φs x vm vm = c jlast * hessian (𝓡 n) φ x vm vm :=
      (𝓡 n).hessian_smul_of_mdifferentiableAt_mgradient (c jlast)
        (mdifferentiableAt_mgradient ((hφ_sm x).of_le (by simp))) vm vm
    change 0 ≤ c jlast * φ x - hessian (𝓡 n) φs x vm vm
    rw [hhess_smul, ← mul_sub]
    have hc := hφ_cond x vm
    rw [hvm_unit, mul_one] at hc
    exact mul_nonneg (le_of_lt (hc_pos jlast)) hc
  have hloc := nonhomog_sum_local_bounds (𝓡 n) hℓ1 finrank_euclideanSpace_fin Ψ ψs hψs_sm hψs_pos α hadm
  have hd2 := nonhomog_sum_pde_deriv2 (𝓡 n) finrank_euclideanSpace_fin Ψ ψs hψs_sm φs hφs_sm α hadm hpde_scaled
  intro x y
  rw [α.finrank_ker_eq (𝓡 n) finrank_euclideanSpace_fin x,
    α.finrank_ker_eq (𝓡 n) finrank_euclideanSpace_fin y]
  exact theorem_2_4_nonhomogeneous_curvature_core hℓ1
    (fun j => (Ψ j).toHomogeneousCurvatureFn) hsec_sphere
    ψs hψs_pos (fun j => RM.grad (ψs j)) (fun j => RM.hess (ψs j))
    hψs_last hdψs_last hd2ψs_last hψs_cond_rot
    φs (RM.grad φs) (RM.hess φs) hφs_cond_rot
    αT (hcod.toIsCodazzi (𝓡 n) finrank_euclideanSpace_fin)
    (fun z => (α.posSemidef_val_iff (𝓡 n) finrank_euclideanSpace_fin z).mp (hpsd z))
    hadm hpde_scaled hloc hd2 x y

/-- **Full-Rank Corollary of Bryan–Ivaki–Scheuer Theorem 2.4 on the Genuine Round Unit Sphere `𝕊^n`**:
when `α = r_{𝕊^n}[s] = ∇²s + s g ≥ 0` for some smooth positive `s : 𝕊^n → ℝ`, `r_{𝕊^n}[s]` is
**strictly positive definite everywhere** on `𝕊^n`! -/
theorem theorem_2_4_nonhomogeneous_sphere_full_rank {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {ψ : Fin ℓ → RoundSphere n → ℝ}
    (hψ_sm : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (ψ j)) (hψ_pos : ∀ j x, 0 < ψ j x)
    (hψ_last : ∀ x, ψ ⟨ℓ - 1, by omega⟩ x = 1)
    (hψ_cond : ∀ (j : Fin ℓ), j.val < ℓ - 1 →
      ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
        0 ≤ hessian (𝓡 n) (ψ j) x v v -
          (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
            ((mvfderiv (𝓡 n) (ψ j) x v) ^ 2 / ψ j x) +
          (j.val : ℝ) * ψ j x * ⟪v, v⟫_ℝ)
    {φ : RoundSphere n → ℝ} (hφ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ)
    (hφ_cond : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ φ x * ⟪v, v⟫_ℝ - hessian (𝓡 n) φ x v v)
    {s : RoundSphere n → ℝ} (hs_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ s) (hs_pos : ∀ x, 0 < s x)
    (hpsd : ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x),
      0 ≤ (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v)
    (hadm : ∀ x : RoundSphere n,
      sortedEig (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
        (𝓡 n) finrank_euclideanSpace_fin).val_symm x) ∈ (gardingCone n ℓ hℓ1 hℓn).carrier)
    (hpde : ∀ x : RoundSphere n,
      ∑ j : Fin ℓ, ψ j x * elemSymmMatrix (j.val + 1)
        (((hessianAddMetricSection (𝓡 n) 1 hs_sm).toSmoothSymTensor
          (𝓡 n) finrank_euclideanSpace_fin).val x) = φ x) :
    ∀ (x : RoundSphere n) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
      0 < (hessianAddMetricSection (𝓡 n) 1 hs_sm).toFun x v v := by
  let r := hessianAddMetricSection (𝓡 n) 1 hs_sm
  have hcod : IsLeviCivitaCodazzi (𝓡 n) r :=
    isLeviCivitaCodazzi_hessianAddMetric (𝓡 n) (by norm_num)
      (fun p u v w => by rw [TauCeti.curvatureTensor_sphere, one_smul]) hs_sm
  have hconst := theorem_2_4_nonhomogeneous_sphere hℓ1 hℓn hψ_sm hψ_pos hψ_last hψ_cond
    hφ_sm hφ_cond r hcod hpsd hadm hpde
  have hconst_mat : ∀ x y : RoundSphere n,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin
        ((r.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin
        ((r.toSmoothSymTensor (𝓡 n) finrank_euclideanSpace_fin).val y))) := fun x y => by
    rw [← r.finrank_ker_eq (𝓡 n) finrank_euclideanSpace_fin x,
      ← r.finrank_ker_eq (𝓡 n) finrank_euclideanSpace_fin y]
    exact hconst x y
  obtain ⟨y₀, hy₀⟩ := exists_posDef_hessianAddMetric_of_compact (𝓡 n) hs_sm hs_pos
  have hpd := posDef_everywhere_of_const_ker
    (fun z => (r.posSemidef_val_iff (𝓡 n) finrank_euclideanSpace_fin z).mp (hpsd z))
    hconst_mat ((r.posDef_val_iff (𝓡 n) finrank_euclideanSpace_fin y₀).mp hy₀)
  exact fun x => (r.posDef_val_iff (𝓡 n) finrank_euclideanSpace_fin x).mpr (hpd x)

end CrtViscosity
