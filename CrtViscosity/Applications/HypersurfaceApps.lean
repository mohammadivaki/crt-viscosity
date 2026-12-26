import CrtViscosity.CRT.IntrinsicCRT
import CrtViscosity.Applications.SpaceformApps
import PaperLib.Geometry.PseudoRiemannian.SubmanifoldCurvature
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest
import Mathlib.Analysis.Convex.Deriv

/-!
# Spaceform Hypersurface Constant Rank Theorems (Bryan–Ivaki–Scheuer Theorem 2.5 & Corollary 2.6)

This module formalizes genuine extrinsic hypersurface geometry in constant-curvature Riemannian
and Lorentzian spaceforms `(N^{n+1}, g_N, ∇_N)` via Mathlib, `TauCeti`, and `PaperLib`
(`IsPseudoIsometricImmersion`, `secondFundForm`, `submanifoldShapeOp`, `normalConn`,
`covDerivSFF`, `tanPull_curvatureTensor_eq`, `norProj_curvatureTensor_eq_covDerivSFF_sub`),
and proves **Bryan–Ivaki–Scheuer Theorem 2.5** and **Corollary 2.6** with zero postulated
bridges, zero `sorry`s, and zero custom axioms:

1. **Section 1 — Genuine Codimension-1 Spacelike Hypersurface Geometry**:
   - `inducedConn_eq_leviCivitaConnection`, `inducedConn_curvatureTensor_eq`:
     identifying PaperLib's `inducedConn gN.leviCivitaConnection` with TauCeti's
     `leviCivitaConnection I M`.
   - `normal_eq_smul_unitNormal`: codimension-1 normal splitting for unit normal `ν` with
     `g_N(ν, ν) = σ`, `σ^2 = 1` (covering both Riemannian `σ = +1` and Lorentzian `σ = -1`).
   - `normalConn_unitNormal_eq_zero`: vanishing normal connection `∇^⊥ ν = 0` for a unit normal.
   - `scalarSFFSection`: genuine smooth symmetric `(0, 2)`-tensor `h : SmoothBilinSection I M`
     defined by `h(u, v) = -g_N(secondFundForm(u, v), ν)` so that
     `bar D_X Y = ∇_X Y - σ h(X, Y) ν` (matching Bryan–Ivaki–Scheuer Eq. (518)).
   - `isLeviCivitaCodazzi_scalarSFF`: genuine Levi-Civita Codazzi equation for `h` in any
     constant-curvature spaceform `(N^{n+1}, g_N)`, proved directly from
     `norProj_curvatureTensor_eq_covDerivSFF_sub`.
   - `riemannCurvatureTensor_eq_gauss`: genuine Gauss equation
     `R(u, v, w, z) = σ (h(u, z) h(v, w) - h(u, w) h(v, z)) + τ_N (⟪u, z⟫ ⟪v, w⟫ - ⟪u, w⟫ ⟪v, z⟫)`,
     proved directly from `tanPull_curvatureTensor_eq`.

2. **Section 2 — Bryan–Ivaki–Scheuer Theorem 2.5 (General Riemannian/Lorentzian Spaceforms)**:
   - `theorem_2_5_spaceform_hypersurface`: for any connected smooth spacelike codimension-1
     hypersurface `f : M^n ↪ (N^{n+1}, g_N)` in a constant-curvature Riemannian/Lorentzian
     spaceform (`τ_N ∈ ℝ`, `σ^2 = 1`), solving `Ψ(h) = f_M` with the ambient principal-direction
     differential inequality, proves `h` has **constant rank** on `M`.

3. **Section 3 — Concrete Euclidean Hypersurfaces `M^n ↪ ℝ^{n+1}` (Proved `[BIS6, p. 15]` +
   Theorem 2.5 + Corollary 2.6)**:
   - `euclideanAmbientMetric`: genuine constant Euclidean metric on `ℝ^{n+1}` with proved
     `leviCivitaConnection = fderiv` and `curvatureTensor = 0`.
   - Proved Euclidean Gauss, Weingarten, coordinate-Hessian, Gauss-map-Hessian, support-function
     Hessian, and half-radius-squared Hessian identities along principal directions.
   - `theorem_2_5_euclidean_hypersurface`: **zero postulated `[BIS6, p. 15]`** — proves the
     ambient chain-rule inequality directly from convexity of `y ↦ (F_amb (y, s x, ν x))⁻¹`
     and concludes constant rank of `h`.
   - `euclidean_exists_posDef_of_compact`: **zero postulated elliptic point** — proves strict
     convexity of `h` at a global maximizer of `(1/2) ‖f x‖^2` on any compact hypersurface
     enclosing the origin (`⟪f, ν⟫ > 0`), via `hessian_self_nonpos_of_isLocalMax`.
   - `corollary_2_6_curvature_measures`: for a compact connected nonempty smooth locally convex
     `Γ`-admissible hypersurface `M^n ↪ ℝ^{n+1}` enclosing the origin solving
     `Ψ(h) = ⟪f x, ν x⟫^p ‖f x‖^{-(n+1)/k} φ(‖f x‖⁻¹ • f x)^{1/k}` with
     `‖y‖^{(n+1)/k} φ(‖y‖⁻¹ • y)^{-1/k}` locally convex on `ℝ^{n+1} \ {0}`, proves that
     **`M` is strictly convex everywhere** (`∀ x v, v ≠ 0 → 0 < h x v v`).
-/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity

noncomputable section

private lemma hs_clm_add_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (f g : V →L[ℝ] W) (x : V) : (f + g) x = f x + g x := rfl

private lemma hs_clm_sub_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (f g : V →L[ℝ] W) (x : V) : (f - g) x = f x - g x := rfl

private lemma hs_clm_neg_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (f : V →L[ℝ] W) (x : V) : (-f) x = -(f x) := rfl

private lemma hs_clm_zero_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (x : V) : (0 : V →L[ℝ] W) x = 0 := rfl

private lemma hs_clm_smul_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousConstSMul ℝ W]
    (c : ℝ) (f : V →L[ℝ] W) (x : V) : (c • f) x = c • f x := rfl

private lemma hs_deriv_diff_of_contDiffAt2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ → F} {t₀ : ℝ} (hc : ContDiffAt ℝ 2 c t₀) : DifferentiableAt ℝ (deriv c) t₀ := by
  have h1 : ContDiffAt ℝ 1 (fun t => fderiv ℝ c t (1 : ℝ)) t₀ :=
    (hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have h2 : (fun t => fderiv ℝ c t (1 : ℝ)) = deriv c := funext fun _ => fderiv_apply_one_eq_deriv
  rw [h2] at h1
  exact h1.differentiableAt one_ne_zero

private lemma hs_continuousOn_sum {X ι : Type*} [TopologicalSpace X] {u : Set X}
    (s : Finset ι) (F : ι → X → ℝ) (hF : ∀ i ∈ s, ContinuousOn (F i) u) :
    ContinuousOn (fun x => ∑ i ∈ s, F i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

local instance instContMDiffLeviCivitaNondegenerate {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
    (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) :
    ContMDiffCovariantDerivative gN.leviCivitaConnection ∞ :=
  gN.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

private lemma hs_clm_sum_apply {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (s : Finset ι) (f : ι → V →L[ℝ] W) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hs_clm_add_apply, ih]

private lemma hs_bilin_sum_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (B : V →L[ℝ] V →L[ℝ] ℝ) (c d : Fin n → ℝ) (u v : Fin n → V) :
    B (∑ i, c i • u i) (∑ j, d j • v j) = ∑ i, ∑ j, c i * d j * B (u i) (v j) := by
  have hL : B (∑ i, c i • u i) = ∑ i, c i • B (u i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul B (c i) (u i)
  rw [hL, hs_clm_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs_clm_smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; ring

/-!
### Section 1: Genuine Codimension-1 Spacelike Hypersurface Geometry
-/

section HypersurfaceGeometry

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

omit [T2Space M] [T2Space N] in
/-- The induced connection from the ambient Levi-Civita connection `gN.leviCivitaConnection`
along a spacelike pseudo-isometric immersion `f : M → N` coincides with TauCeti's intrinsic
Levi-Civita connection `leviCivitaConnection I M` on every differentiable vector field. -/
theorem inducedConn_eq_leviCivitaConnection
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    inducedConn gN.leviCivitaConnection (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      gN f hf Y x u = leviCivitaConnection I M Y x u := by
  rw [inducedConn_leviCivitaConnection_eq (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
    gN f hf hY u]
  exact (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    hY u

/-- The curvature tensor of `inducedConn gN.leviCivitaConnection` equals the curvature tensor
of TauCeti's intrinsic `leviCivitaConnection I M`. -/
theorem inducedConn_curvatureTensor_eq
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    (x : M) (u v w : TangentSpace I x) :
    (inducedConn gN.leviCivitaConnection (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      gN f hf).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w := by
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, hZx⟩ := exists_contMDiff_section_eq I EM ∞ w
  subst hXx; subst hYx; subst hZx
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let ind := inducedConn gN.leviCivitaConnection gM gN f hf
  let covM := leviCivitaConnection I M
  have hZ_md : ∀ y, MDiffAt (T% Z) y := fun y => hZ.mdifferentiable (by simp) y
  have hDZ_Y : (fun y => ind Z y (Y y)) = fun y => covM Z y (Y y) :=
    funext fun y => inducedConn_eq_leviCivitaConnection I J hf (hZ_md y) (Y y)
  have hDZ_X : (fun y => ind Z y (X y)) = fun y => covM Z y (X y) :=
    funext fun y => inducedConn_eq_leviCivitaConnection I J hf (hZ_md y) (X y)
  have hZ' : CMDiff (∞ + 1) (T% Z) := by
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hZ
  have h1_md : MDiffAt (T% (fun y => covM Z y (Y y))) x :=
    (covM.contMDiff_apply hY hZ').mdifferentiable (by simp) x
  have h2_md : MDiffAt (T% (fun y => covM Z y (X y))) x :=
    (covM.contMDiff_apply hX hZ').mdifferentiable (by simp) x
  rw [ind.curvatureTensor_apply x hX hY hZ, covM.curvatureTensor_apply x hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply, hDZ_Y, hDZ_X,
    inducedConn_eq_leviCivitaConnection I J hf h1_md (X x),
    inducedConn_eq_leviCivitaConnection I J hf h2_md (Y x),
    inducedConn_eq_leviCivitaConnection I J hf (hZ_md x) (VectorField.mlieBracket I X Y x)]

omit [T2Space M] [T2Space N] in
/-- **Codimension-1 normal splitting**: if `dim M = n`, `dim N = n + 1`, `f : M → N` is a
pseudo-isometric immersion, and `ν_x ∈ T_{f x} N` is a unit normal (`g_N(ν_x, ν_x) = σ`,
`σ^2 = 1`), then every normal vector `w ∈ T_{f x} N` is a scalar multiple of `ν_x`:
`w = (σ * g_N(w, ν_x)) • ν_x`. -/
theorem normal_eq_smul_unitNormal {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1)
    {x : M} {νx : TangentSpace J (f x)}
    (hν_nor : IsNormalAt gN f x νx) (hν_unit : gN (f x) νx νx = σ)
    {w : TangentSpace J (f x)} (hw : IsNormalAt gN f x w) :
    w = (σ * gN (f x) w νx) • νx := by
  have hσ_ne : σ ≠ 0 := by
    intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
  have hν_ne : νx ≠ 0 := by
    intro h0; rw [h0, map_zero] at hν_unit; exact hσ_ne hν_unit.symm
  let df : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x) := (mfderiv I J f x).toLinearMap
  let T : Submodule ℝ (TangentSpace J (f x)) := LinearMap.range df
  let L : Submodule ℝ (TangentSpace J (f x)) := ℝ ∙ νx
  have hdim_TM : Module.finrank ℝ (TangentSpace I x) = n := by
    have h1 : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ EM :=
      LinearEquiv.finrank_eq
        ((trivializationAt EM (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x
          (FiberBundle.mem_baseSet_trivializationAt EM (TangentSpace I) x)).toLinearEquiv
    exact h1.trans hn
  have hdim_TN : Module.finrank ℝ (TangentSpace J (f x)) = n + 1 := by
    have h1 : Module.finrank ℝ (TangentSpace J (f x)) = Module.finrank ℝ EN :=
      LinearEquiv.finrank_eq
        ((trivializationAt EN (TangentSpace J : N → Type _) (f x)).continuousLinearEquivAt ℝ (f x)
          (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x))).toLinearEquiv
    exact h1.trans hNdim
  have hdim_T : Module.finrank ℝ T = n := by
    rw [LinearMap.finrank_range_of_inj (hf.injective_mfderiv x), hdim_TM]
  have hdim_L : Module.finrank ℝ L = 1 := finrank_span_singleton hν_ne
  have hinf : T ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyT, hyL⟩
    rw [Submodule.mem_bot]
    rcases hyT with ⟨v, hv⟩
    rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hc⟩
    have hpair : gN (f x) νx y = 0 := by
      rw [← hv]; exact hν_nor v
    rw [← hc, map_smul, smul_eq_mul, hν_unit] at hpair
    have hc0 : c = 0 := (mul_eq_zero.mp hpair).resolve_right hσ_ne
    rw [← hc, hc0, zero_smul]
  have hsup_top : T ⊔ L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq T L
    rw [hinf, finrank_bot, add_zero, hdim_T, hdim_L] at hadd
    omega
  have hw_mem : w ∈ T ⊔ L := by rw [hsup_top]; trivial
  rcases Submodule.mem_sup.mp hw_mem with ⟨t, ⟨v, rfl⟩, l, hl, htl⟩
  rcases Submodule.mem_span_singleton.mp hl with ⟨c, rfl⟩
  -- `v = 0` since `w` and `νx` are normal and `gM` is positive definite.
  have hv0 : v = 0 := by
    have hinner : ⟪v, v⟫_ℝ = 0 := by
      have h0 : gN (f x) w (mfderiv I J f x v) = 0 := hw v
      rw [← htl, map_add, hs_clm_add_apply, map_smul, hs_clm_smul_apply, smul_eq_mul] at h0
      have h1 : gN (f x) (df v) (mfderiv I J f x v) = ⟪v, v⟫_ℝ := by
        simpa [df, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using hf x v v
      have h2 : gN (f x) νx (mfderiv I J f x v) = 0 := hν_nor v
      rw [h1, h2, mul_zero, add_zero] at h0
      exact h0
    exact inner_self_eq_zero.mp hinner
  have hw_eq : w = c • νx := by
    rw [← htl, hv0, map_zero, zero_add]
  have hc_eq : c = σ * gN (f x) w νx := by
    have hp : gN (f x) w νx = c * σ := by
      rw [hw_eq, map_smul, hs_clm_smul_apply, smul_eq_mul, hν_unit]
    rw [hp]
    calc c = 1 * c := (one_mul c).symm
      _ = σ ^ 2 * c := by rw [hσ_sq]
      _ = σ * (c * σ) := by ring
  exact hw_eq.trans (congrArg (· • νx) hc_eq)

omit [T2Space M] [T2Space N] in
/-- **Vanishing normal connection for a unit normal**: on a codimension-1 spacelike hypersurface,
a smooth unit normal section `ν` (`g_N(ν, ν) = σ`, `σ^2 = 1`) is parallel in the normal
connection (`∇^⊥_u ν = 0`). -/
theorem normalConn_unitNormal_eq_zero {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1)
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    (x : M) (u : TangentSpace I x) :
    normalConn gN.leviCivitaConnection
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f ν x u = 0 := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covN := gN.leviCivitaConnection
  let w : TangentSpace J (f x) := normalConn covN gM gN f ν x u
  have hw_nor : IsNormalAt gN f x w := isNormalAt_normalConn covN gM gN f hf ν x u
  change w = 0
  rw [normal_eq_smul_unitNormal I J hn hNdim hf hσ_sq (hν_nor x) (hν_unit x) hw_nor]
  have hν_md : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (ν y)) x :=
    hν_sm.mdifferentiable (by simp) x
  have hprod := mvfderiv_gN_pullback_eq
    gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible f hν_md hν_md u
  have hconst : (fun y ↦ gN (f y) (ν y) (ν y)) = fun _ ↦ σ := funext hν_unit
  rw [hconst, mvfderiv_const, hs_clm_zero_apply] at hprod
  let vx : TangentSpace J (f x) := ν x
  let pb : TangentSpace J (f x) := (covN.pullback I f) ν x u
  have hprod' : 0 = gN (f x) pb vx + gN (f x) vx pb := hprod
  rw [gN.apply_comm (f x) vx pb] at hprod'
  have hpb_zero : gN (f x) pb vx = 0 := by linarith
  have htan_zero : gN (f x) (tanProj gM gN f x pb) vx = 0 := by
    rw [gN.apply_comm, tanProj_def]
    exact hν_nor x _
  have hw_pair : gN (f x) w (ν x) = 0 := by
    have hsplit := tanProj_add_norProj gM gN f x pb
    have hsum : gN (f x) pb vx = gN (f x) (tanProj gM gN f x pb) vx + gN (f x) w vx := by
      conv_lhs => rw [← hsplit]
      rw [map_add, hs_clm_add_apply]
      rfl
    linarith
  rw [hw_pair, mul_zero]
  exact zero_smul ℝ _

/-- Pointwise bilinear map `(u, v) ↦ -g_N(secondFundForm(u, v), ν x)` on `T_x M`. -/
def scalarSFFBilin
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    (ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x)
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covN := gN.leviCivitaConnection
  let νx : TangentSpace J (f x) := ν x
  (LinearMap.mk₂ ℝ (fun u v : TangentSpace I x ↦
      -gN (f x) (secondFundForm covN gM gN f x u v) νx)
    (fun u₁ u₂ v ↦ by
      rw [secondFundForm_add_left, map_add, hs_clm_add_apply]; ring)
    (fun c u v ↦ by
      rw [secondFundForm_smul_left, map_smul, hs_clm_smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      rw [secondFundForm_add_right covN gM gN f hf, map_add, hs_clm_add_apply]; ring)
    (fun c u v ↦ by
      rw [secondFundForm_smul_right covN gM gN f hf, map_smul, hs_clm_smul_apply,
        smul_eq_mul]; ring)).toContinuousBilinearMap

omit [T2Space M] [T2Space N] in
@[simp] theorem scalarSFFBilin_apply
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    (ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x)
    (x : M) (u v : TangentSpace I x) :
    scalarSFFBilin I J hf ν x u v =
      -gN (f x) (secondFundForm gN.leviCivitaConnection
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f x u v) (ν x) := rfl

/-- Local `C^∞` smoothness of `x ↦ secondFundForm ... x (U x) (W x)` on an open set `u` for
vector fields `U, W` that are `C^∞` on `u`. -/
theorem contMDiffOn_secondFundForm_apply
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {u : Set M} (hu : IsOpen u)
    {U W : Π x : M, TangentSpace I x}
    (hU : CMDiff[u] ∞ (T% U)) (hW : CMDiff[u] ∞ (T% W)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x
        (secondFundForm gN.leviCivitaConnection
          (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f x (U x) (W x))) u := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covN := gN.leviCivitaConnection
  have : ContMDiffVectorBundle ∞ EN ((f : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f
  have hpb := CovariantDerivative.contMDiffCovariantDerivative_pullback covN f f.contMDiff
  have hdfW : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) (∞ + 1)
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x
        (pushforwardVec f W x)) u := by
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using contMDiffOn_pushforwardVec f le_rfl hW
  have hD : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x
        ((covN.pullback I f) (pushforwardVec f W) x (U x))) u :=
    (covN.pullback I f).contMDiffOn_apply hu hU hdfW
  intro x hx
  have hDx : ContMDiffAt I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y
        ((covN.pullback I f) (pushforwardVec f W) y (U y))) x :=
    (hD x hx).contMDiffAt (hu.mem_nhds hx)
  have htan : ContMDiffAt I (I.prod 𝓘(ℝ, EM)) ∞
      (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I) y
        (tanPull gM gN f y ((covN.pullback I f) (pushforwardVec f W) y (U y)))) x :=
    contMDiffAt_tanPull gM gN f le_rfl hDx
  have htp : ContMDiffAt I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y
        (tanProj gM gN f y ((covN.pullback I f) (pushforwardVec f W) y (U y)))) x := by
    have htan_t := (f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x htan
    rw [Bundle.contMDiffAt_totalSpace_iff]
    exact ⟨contMDiffAt_id, (Bundle.contMDiffAt_totalSpace_iff.mp htan_t).2⟩
  have hnor : ContMDiffAt I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y
        (norProj gM gN f y ((covN.pullback I f) (pushforwardVec f W) y (U y)))) x :=
    hDx.sub_section htp
  refine (hnor.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hu.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y)
    (secondFundForm_eq_norProj_pullback covN gM gN f hf
      (((hW y hy).contMDiffAt (hu.mem_nhds hy)).mdifferentiableAt (by simp)) (U y))

/-- **Genuine scalar second fundamental form `h : SmoothBilinSection I M`** on a codimension-1
spacelike hypersurface `f : M → N` with smooth unit normal `ν`:
`h(u, v) = -g_N(secondFundForm(u, v), ν)`. -/
def scalarSFFSection
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x))) :
    SmoothBilinSection I M where
  toFun := scalarSFFBilin I J hf ν
  symm x u v := by
    simp only [scalarSFFBilin_apply]
    rw [secondFundForm_comm_of_torsion_eq_zero gN.leviCivitaConnection
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.torsion hf]
  smooth := by
    intro x₀
    let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
    let covN := gN.leviCivitaConnection
    let bM := Module.finBasis ℝ EM
    let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
    let eC := trivializationAt (EM →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x₀
    let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
    have hxM : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hxC : x₀ ∈ eC.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let u := eM.baseSet ∩ eC.baseSet
    have hu_open : IsOpen u := eM.open_baseSet.inter eC.open_baseSet
    have hx₀u : x₀ ∈ u := ⟨hxM, hxC⟩
    have hloc : ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
          (scalarSFFBilin I J hf ν y)) u := by
      refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bM) (e := eM) (e' := eC)
        (f := id) (u := u) contMDiffOn_id (fun y hy ↦ hy) fun i ↦ ?_
      refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bM) (e := eM) (e' := eR)
        (f := id) (u := u) contMDiffOn_id
        (fun y hy ↦ ⟨hy.1, by simp [eR, Bundle.Trivial.fiberBundle_trivializationAt']⟩) fun j ↦ ?_
      have hXi : CMDiff[u] ∞ (T% (eM.localFrame bM i)) :=
        (eM.contMDiffOn_localFrame_baseSet ∞ bM i).mono Set.inter_subset_left
      have hXj : CMDiff[u] ∞ (T% (eM.localFrame bM j)) :=
        (eM.contMDiffOn_localFrame_baseSet ∞ bM j).mono Set.inter_subset_left
      have hSFF_on := contMDiffOn_secondFundForm_apply I J hf hu_open hXi hXj
      have hpair_on : ContMDiffOn I 𝓘(ℝ) ∞
          (fun y ↦ scalarSFFBilin I J hf ν y (eM.localFrame bM i y) (eM.localFrame bM j y)) u := by
        intro y hy
        have hSFF_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
            (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z)
              (secondFundForm covN gM gN f z (eM.localFrame bM i z) (eM.localFrame bM j z))) y :=
          (Bundle.Pullback.contMDiffAt_lift f (f.contMDiff y)).comp y
            ((hSFF_on y hy).contMDiffAt (hu_open.mem_nhds hy))
        have hν_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
            (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z) (ν z)) y :=
          (Bundle.Pullback.contMDiffAt_lift f (f.contMDiff y)).comp y (hν_sm y)
        have hgN_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
            (fun z ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
              (E := fun w ↦ TangentSpace J w →L[ℝ] TangentSpace J w →L[ℝ] ℝ) (f z) (gN (f z))) y :=
          (gN.contMDiff (f y)).comp y (f.contMDiff y)
        exact ContMDiffAt.contMDiffWithinAt ((hgN_at.clm_bundle_apply₂_trivial hSFF_at hν_at).neg)
      intro y hy
      rw [contMDiffWithinAt_totalSpace_iff]
      exact ⟨contMDiffWithinAt_id, hpair_on y hy⟩
    exact (hloc x₀ hx₀u).contMDiffAt (hu_open.mem_nhds hx₀u)

/-- Vector second fundamental form in terms of `scalarSFFSection`:
`secondFundForm(u, v) = -(σ * h(u, v)) • ν` (matching Bryan–Ivaki–Scheuer Eq. (518):
`D̄_X Y = ∇_X Y - σ h(X, Y) ν`). -/
theorem secondFundForm_eq_neg_smul_unitNormal {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1)
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    (x : M) (u v : TangentSpace I x) :
    secondFundForm gN.leviCivitaConnection
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f x u v =
      -(σ * (scalarSFFSection I J hf hν_sm).toFun x u v) • ν x := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  have hnor := isNormalAt_secondFundForm gN.leviCivitaConnection gM gN f hf x u v
  rw [normal_eq_smul_unitNormal I J hn hNdim hf hσ_sq (hν_nor x) (hν_unit x) hnor]
  congr 1
  simp only [scalarSFFSection, scalarSFFBilin_apply]
  ring

/-- Relation between the intrinsic Levi-Civita covariant derivative of `h` and PaperLib's
van der Waerden–Bortolotti derivative `covDerivSFF`. -/
theorem derivBilinearTensor_scalarSFF_eq {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1)
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor (scalarSFFSection I J hf hν_sm).toFun x u v w =
      -gN (f x) (covDerivSFF gN.leviCivitaConnection
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f hf x w u v) (ν x) := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covN := gN.leviCivitaConnection
  let covM := leviCivitaConnection I M
  let h := scalarSFFSection I J hf hν_sm
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Z, hZ, hZx⟩ := exists_contMDiff_section_eq I EM ∞ v
  subst hYx; subst hZx
  have hY_md : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hZ_md : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
  have hh_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ h.toFun y (σ y) (τ y)) x :=
    fun σ τ hσ hτ => (h.smooth.mdifferentiable (by simp) x).clm_bundle_apply₂_trivial hσ hτ
  rw [covM.derivBilinearTensor_apply hh_md hY_md hZ_md w,
    covDerivSFF_apply covN gM gN f hf hY hZ x w]
  have hSFF_sm := contMDiff_secondFundForm_apply covN gM gN f hf hY hZ
  have hSFF_md := hSFF_sm.mdifferentiable (by simp) x
  have hν_md := hν_sm.mdifferentiable (by simp) x
  have hfun : (fun y ↦ h.toFun y (Y y) (Z y)) =
      -(fun y ↦ gN (f y) (secondFundForm covN gM gN f y (Y y) (Z y)) (ν y)) := by
    funext y; rfl
  have hmv : mvfderiv I (fun y ↦ h.toFun y (Y y) (Z y)) x w =
      -gN (f x) (normalConn covN gM gN f
        (fun y ↦ secondFundForm covN gM gN f y (Y y) (Z y)) x w) (ν x) := by
    rw [hfun, mvfderiv_neg, hs_clm_neg_apply,
      mvfderiv_gN_pullback_eq gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
        f hSFF_md hν_md w]
    let p1 : TangentSpace J (f x) :=
      (covN.pullback I f) (fun y ↦ secondFundForm covN gM gN f y (Y y) (Z y)) x w
    let p2 : TangentSpace J (f x) := (covN.pullback I f) ν x w
    let vx : TangentSpace J (f x) := ν x
    have h1 : gN (f x) p1 vx = gN (f x) (norProj gM gN f x p1) vx := by
      have hsp := tanProj_add_norProj gM gN f x p1
      have ht : gN (f x) (tanProj gM gN f x p1) vx = 0 := by
        rw [gN.apply_comm (f x) _ vx, tanProj_def]; exact hν_nor x _
      conv_lhs => rw [← hsp]
      rw [map_add, hs_clm_add_apply, ht, zero_add]
    have h2 : gN (f x) (secondFundForm covN gM gN f x (Y x) (Z x)) p2 = 0 := by
      have hsp := tanProj_add_norProj gM gN f x p2
      have ht : gN (f x) (secondFundForm covN gM gN f x (Y x) (Z x))
          (tanProj gM gN f x p2) = 0 := by
        rw [tanProj_def]; exact isNormalAt_secondFundForm covN gM gN f hf x (Y x) (Z x) _
      have hn0 : norProj gM gN f x p2 = 0 :=
        normalConn_unitNormal_eq_zero I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x w
      conv_lhs => rw [← hsp]
      rw [map_add, ht, hn0, map_zero, add_zero]
    change -(gN (f x) p1 (ν x) + gN (f x) (secondFundForm covN gM gN f x (Y x) (Z x)) p2) = _
    rw [h1, h2, add_zero]; rfl
  rw [hmv, ← inducedConn_eq_leviCivitaConnection I J hf hY_md w,
    ← inducedConn_eq_leviCivitaConnection I J hf hZ_md w]
  let vx : TangentSpace J (f x) := ν x
  simp only [h, scalarSFFSection, scalarSFFBilin_apply]
  change _ = -gN (f x) (_ - _ - _) vx
  rw [map_sub, hs_clm_sub_apply, map_sub, hs_clm_sub_apply]
  ring

/-- **Genuine Levi-Civita Codazzi equation for `scalarSFFSection`**: for any codimension-1
spacelike hypersurface in a constant-curvature Riemannian or Lorentzian spaceform `(N^{n+1}, g_N)`,
`h` is genuinely Codazzi (`(∇_w h)(u, v) = (∇_v h)(u, w)`), proved directly from PaperLib's
curved-ambient Codazzi equation `norProj_curvatureTensor_eq_covDerivSFF_sub`. -/
theorem isLeviCivitaCodazzi_scalarSFF {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ τ_N : ℝ} (hσ_sq : σ ^ 2 = 1)
    (hcurvN : ∀ (z : N) (a b c : TangentSpace J z),
      gN.leviCivitaConnection.curvatureTensor z a b c =
        τ_N • (gN z b c • a - gN z a c • b))
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ) :
    IsLeviCivitaCodazzi I (scalarSFFSection I J hf hν_sm) := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covN := gN.leviCivitaConnection
  intro x u v w
  rw [derivBilinearTensor_scalarSFF_eq I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x u v w,
    derivBilinearTensor_scalarSFF_eq I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x u w v]
  have hnor_curv : norProj gM gN f x
      (covN.curvatureTensor (f x) (mfderiv I J f x w) (mfderiv I J f x v)
        (mfderiv I J f x u)) = 0 := by
    rw [hcurvN, norProj_smul, norProj_sub, norProj_smul, norProj_smul,
      norProj_mfderiv (gM := gM) hf x w, norProj_mfderiv (gM := gM) hf x v,
      smul_zero, smul_zero, sub_self, smul_zero]
  have hcod := norProj_curvatureTensor_eq_covDerivSFF_sub covN gM gN f hf
    gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    (inducedConn_torsion_eq_zero covN gM gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.torsion hf)
    x w v u
  rw [hnor_curv] at hcod
  have hsw : covDerivSFF covN gM gN f hf x w v u = covDerivSFF covN gM gN f hf x v w u :=
    (sub_eq_zero.mp hcod.symm)
  have hsym : ∀ y a b, secondFundForm covN gM gN f y a b = secondFundForm covN gM gN f y b a :=
    fun y a b => secondFundForm_comm_of_torsion_eq_zero covN gM gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.torsion hf y a b
  have heq : covDerivSFF covN gM gN f hf x w u v = covDerivSFF covN gM gN f hf x v u w := by
    rw [covDerivSFF_comm_last covN gM gN f hf hsym x w u v, hsw,
      covDerivSFF_comm_last covN gM gN f hf hsym x v w u]
  rw [heq]

/-- **Genuine Gauss equation** (Bryan–Ivaki–Scheuer Eq. (516)): for any codimension-1 spacelike
hypersurface in a constant-curvature Riemannian or Lorentzian spaceform `(N^{n+1}, g_N)` of
sectional curvature `τ_N` with unit normal `ν` (`g_N(ν, ν) = σ`, `σ^2 = 1`),
`R_M(u, v, w, z) = σ (h(u, z) h(v, w) - h(u, w) h(v, z)) + τ_N (⟪u, z⟫ ⟪v, w⟫ - ⟪u, w⟫ ⟪v, z⟫)`. -/
theorem riemannCurvatureTensor_eq_gauss {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ τ_N : ℝ} (hσ_sq : σ ^ 2 = 1)
    (hcurvN : ∀ (z : N) (a b c : TangentSpace J z),
      gN.leviCivitaConnection.curvatureTensor z a b c =
        τ_N • (gN z b c • a - gN z a c • b))
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w z =
      σ * ((scalarSFFSection I J hf hν_sm).toFun x u z *
            (scalarSFFSection I J hf hν_sm).toFun x v w -
           (scalarSFFSection I J hf hν_sm).toFun x u w *
            (scalarSFFSection I J hf hν_sm).toFun x v z) +
      τ_N * (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covN := gN.leviCivitaConnection
  let h := scalarSFFSection I J hf hν_sm
  have hgauss := tanPull_curvatureTensor_eq covN gM gN f hf
    gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible x u v w
  have hind_eq : (inducedConn covN gM gN f hf).curvatureTensor x u v w =
      tanPull gM gN f x (covN.curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w)) +
      submanifoldShapeOp covN gM gN f hf x (secondFundForm covN gM gN f x v w) u -
      submanifoldShapeOp covN gM gN f hf x (secondFundForm covN gM gN f x u w) v := by
    rw [hgauss]; abel
  have hpair_sff : ∀ a b c d : TangentSpace I x,
      gN (f x) (secondFundForm covN gM gN f x a b) (secondFundForm covN gM gN f x c d) =
        σ * (h.toFun x a b * h.toFun x c d) := fun a b c d => by
    let vx : TangentSpace J (f x) := ν x
    rw [secondFundForm_eq_neg_smul_unitNormal I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x a b,
      secondFundForm_eq_neg_smul_unitNormal I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x c d]
    change gN (f x) (-(σ * h.toFun x a b) • vx) (-(σ * h.toFun x c d) • vx) = _
    rw [map_smul (gN (f x)), hs_clm_smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hν_unit x]
    calc -(σ * h.toFun x a b) * (-(σ * h.toFun x c d) * σ)
        = σ ^ 2 * σ * (h.toFun x a b * h.toFun x c d) := by ring
      _ = σ * (h.toFun x a b * h.toFun x c d) := by rw [hσ_sq, one_mul]
  change ⟪(leviCivitaConnection I M).curvatureTensor x u v w, z⟫_ℝ = _
  rw [← inducedConn_curvatureTensor_eq I J hf x u v w,
    ← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x _ z]
  change gM x ((inducedConn covN gM gN f hf).curvatureTensor x u v w) z = _
  rw [hind_eq, map_sub, hs_clm_sub_apply, map_add, hs_clm_add_apply,
    gM_tanPull, gM_submanifoldShapeOp_eq_gN_secondFundForm,
    gM_submanifoldShapeOp_eq_gN_secondFundForm, hpair_sff u z v w, hpair_sff v z u w,
    hcurvN, map_smul, hs_clm_smul_apply, map_sub, hs_clm_sub_apply,
    map_smul, hs_clm_smul_apply, map_smul, hs_clm_smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have hgu : ∀ a b : TangentSpace I x, gN (f x) (mfderiv I J f x a) (mfderiv I J f x b) = ⟪a, b⟫_ℝ :=
    fun a b => by simpa [gM, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using hf x a b
  rw [hgu v w, hgu u z, hgu u w, hgu v z, h.symm x v z]
  ring

end HypersurfaceGeometry

/-!
### Section 2: Bryan–Ivaki–Scheuer Theorem 2.5 (General Curved Riemannian / Lorentzian Spaceforms)
-/

section SpaceformHypersurfaceCRT

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- **Bryan–Ivaki–Scheuer Theorem 2.5 (General Spaceform Hypersurface Constant Rank Theorem)**:
Let `(N^{n+1}, g_N)` be a constant-curvature Riemannian or Lorentzian spaceform of sectional
curvature `τ_N ∈ ℝ`, and let `f : M^n ↪ N^{n+1}` be a connected smooth spacelike locally convex
`Γ`-admissible codimension-1 hypersurface with smooth unit normal `ν` (`g_N(ν, ν) = σ`, `σ^2 = 1`)
and scalar second fundamental form `h := scalarSFFSection I J hf hν_sm`. If `Ψ(h) = f_M` where
`f_M > 0` satisfies the ambient principal-direction differential inequality
`2 f_M⁻¹ (df_M(e_m))² - Hess f_M(e_m, e_m) + τ_N f_M ≥ -c₁ (κ_m + |∇h_{mm}|)` locally, then
**`h` has constant rank on `M`**.

This covers both Riemannian spaceforms (`σ = +1`: `ℝ^{n+1}`, `𝕊^{n+1}`, `ℍ^{n+1}`) and
Lorentzian spaceforms (`σ = -1`: Minkowski `ℝ^{n,1}`, de Sitter `𝕊^{n,1}`). -/
theorem theorem_2_5_spaceform_hypersurface_riemannian [ConnectedSpace M] {n : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ τ_N : ℝ} (hσ_sq : σ ^ 2 = 1)
    (hcurvN : ∀ (z : N) (a b c : TangentSpace J z),
      gN.leviCivitaConnection.curvatureTensor z a b c =
        τ_N • (gN z b c • a - gN z a c • b))
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (hpsd : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (scalarSFFSection I J hf hν_sm).toFun x v v)
    (hadm : ∀ x : M,
      sortedEig (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (f_M : M → ℝ) (hfM_sm : ContMDiff I 𝓘(ℝ) ∞ f_M) (hfM_pos : ∀ x, 0 < f_M x)
    (hpde : ∀ x, Ψ.val (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).val x) = f_M x)
    (hamb_ineq : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
        (hQ : Qᵀ * Q = 1), Q * Qᵀ = 1 →
        rotMat Q (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).val x) =
          Matrix.diagonal lam →
        ∀ m : Fin n,
          2 * (f_M x)⁻¹ * (mvfderiv I f_M x (rotateBasis (tangentBasisAt I hn x) Q hQ m)) ^ 2 -
            hessian I f_M x (rotateBasis (tangentBasisAt I hn x) Q hQ m)
              (rotateBasis (tangentBasisAt I hn x) Q hQ m) +
            τ_N * f_M x ≥
            -c₁ * (lam m + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).deriv1 x)
                m m a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I J hf hν_sm).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I J hf hν_sm).toFun y).toLinearMap) := by
  let h := scalarSFFSection I J hf hν_sm
  let hT := h.toSmoothSymTensor I hn
  let ΨH := Ψ.toHomogeneousCurvatureFn
  have hcod : IsLeviCivitaCodazzi I h :=
    isLeviCivitaCodazzi_scalarSFF I J hn hNdim hf hσ_sq hcurvN hν_sm hν_nor hν_unit
  have hloc := smooth_homogeneous_local_bounds I hn Ψ h hadm
  refine theorem_homogeneous_crt_riemannian_of_omega_bound I hn Ψ h hcod hpsd hadm
    f_M hfM_sm hfM_pos hpde ?_
  intro x₀
  obtain ⟨U₁, hU₁o, hx₀₁, lamF, LamF, _, hlamF, hLamF, _, hU₁⟩ := hloc x₀
  obtain ⟨U₂, hU₂o, hx₀₂, c₁, hc₁_nn, hU₂⟩ := hamb_ineq x₀
  -- Local bound on Frobenius norm squared `∑ i, (lam i)^2 = ∑ a, ∑ b, (rotMat (Qx x) (hT.val x) a b)^2`.
  obtain ⟨U₃, hU₃o, hx₀₃, Qx, hQx_orth, hQx_cont⟩ := hT.local_frame_cont x₀
  have hfrob_cont : ContinuousOn (fun x => ∑ a : Fin n, ∑ b : Fin n,
      (rotMat (Qx x) (hT.val x) a b) ^ 2) U₃ := by
    refine hs_continuousOn_sum _ _ fun a _ => hs_continuousOn_sum _ _ fun b _ => ?_
    exact ((continuous_apply b).comp (continuous_apply a)).comp_continuousOn hQx_cont |>.pow 2
  have hfrob_at : ContinuousAt (fun x => ∑ a : Fin n, ∑ b : Fin n,
      (rotMat (Qx x) (hT.val x) a b) ^ 2) x₀ :=
    hfrob_cont.continuousAt (hU₃o.mem_nhds hx₀₃)
  let F0 : ℝ := ∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x₀) (hT.val x₀) a b) ^ 2
  let U₄ : Set M := {x : M | |(∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2) - F0| < 1}
  have hU₄_nhds : U₄ ∈ 𝓝 x₀ := by
    have hlt : |(∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x₀) (hT.val x₀) a b) ^ 2) - F0| < 1 := by
      simp [F0]
    exact ((hfrob_at.sub continuousAt_const).abs).eventually (isOpen_Iio.mem_nhds hlt)
  obtain ⟨V, hVU₄, hVo, hx₀V⟩ := mem_nhds_iff.mp hU₄_nhds
  let U := (U₁ ∩ U₂) ∩ (U₃ ∩ V)
  have hUo : IsOpen U := (hU₁o.inter hU₂o).inter (hU₃o.inter hVo)
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀₁, hx₀₂⟩, ⟨hx₀₃, hx₀V⟩⟩
  let Mfrob : ℝ := |F0| + 1
  have hMfrob_nn : 0 ≤ Mfrob := by positivity
  let c_curv : ℝ := (|σ| * Mfrob + |τ_N|) * ((n : ℝ) ^ 2 * LamF)
  have hc_curv_nn : 0 ≤ c_curv := by positivity
  refine ⟨U, hUo, hx₀U, c₁ + c_curv, by linarith, ?_⟩
  intro x ⟨⟨hx₁, hx₂⟩, ⟨hx₃, hxV⟩⟩ Q lam hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _⟩ := hU₁ x hx₁
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (matGrad Ψ.val (hT.val x)) i i ∧
      rotMat Q (matGrad Ψ.val (hT.val x)) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i :=
    posSemidef_diag_nonneg ((h.posSemidef_val_iff I hn x).mp (hpsd x)) hdiag
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  -- Evaluate `h(vQ a, vQ b) = if a = b then lam a else 0`.
  have hh_vQ : ∀ a b : Fin n, h.toFun x (vQ a) (vQ b) = if a = b then lam a else 0 := fun a b => by
    have h1 : h.toFun x (vQ a) (vQ b) = rotMat Q (hT.val x) a b := by
      simp only [vQ, rotateBasis_apply, rotMat_apply, hT, SmoothBilinSection.toSmoothSymTensor,
        Matrix.of_apply]
      exact hs_bilin_sum_sum (h.toFun x) (fun p => Q p a) (fun q => Q q b)
        (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
    rw [h1, hdiag, Matrix.diagonal_apply]
  -- Evaluate `R(vQ i, vQ m, vQ m, vQ i)` via the proved Gauss equation!
  have hRm_val : ∀ i : Fin n,
      (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i) =
        if i = m then 0 else σ * lam i * lam m + τ_N := fun i => by
    rw [riemannCurvatureTensor_eq_gauss I J hn hNdim hf hσ_sq hcurvN hν_sm hν_nor hν_unit
      x (vQ i) (vQ m) (vQ m) (vQ i)]
    change σ * (h.toFun x (vQ i) (vQ i) * h.toFun x (vQ m) (vQ m) -
        h.toFun x (vQ i) (vQ m) * h.toFun x (vQ m) (vQ i)) +
      τ_N * (⟪vQ i, vQ i⟫_ℝ * ⟪vQ m, vQ m⟫_ℝ - ⟪vQ i, vQ m⟫_ℝ * ⟪vQ m, vQ i⟫_ℝ) = _
    rw [hh_vQ i i, hh_vQ m m, hh_vQ i m, hh_vQ m i]
    by_cases him : i = m
    · subst him; simp
    · have h1 : ⟪vQ i, vQ i⟫_ℝ = 1 := by simp
      have h2 : ⟪vQ m, vQ m⟫_ℝ = 1 := by simp
      have h3 : ⟪vQ i, vQ m⟫_ℝ = 0 := by simp [him]
      have h4 : ⟪vQ m, vQ i⟫_ℝ = 0 := by simp [Ne.symm him]
      rw [h1, h2, h3, h4]
      simp only [↓reduceIte, him, Ne.symm him]
      ring
  -- Bound `∑ i, (lam i)^2 ≤ Mfrob` using orthogonal invariance of the Frobenius norm!
  have hsum_lam_sq_eq : ∑ i : Fin n, (lam i) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2 := by
    have hfrob_orth : ∀ (A P : Matrix (Fin n) (Fin n) ℝ),
        A.IsHermitian → Pᵀ * P = 1 → P * Pᵀ = 1 →
        ∑ a : Fin n, ∑ b : Fin n, (rotMat P A a b) ^ 2 = Matrix.trace (A * A) := by
      intro A P hA hP hP'
      have hsymA : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
      have hsymR : (rotMat P A)ᵀ = rotMat P A := by
        simp [rotMat, Matrix.transpose_mul, hsymA, Matrix.mul_assoc]
      have hsq : ∑ a : Fin n, ∑ b : Fin n, (rotMat P A a b) ^ 2 =
          Matrix.trace (rotMat P A * rotMat P A) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hba : rotMat P A b a = rotMat P A a b := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) hsymR
          simpa [Matrix.transpose_apply] using this
        rw [hba, sq]
      rw [hsq]
      have hmul : rotMat P A * rotMat P A = Pᵀ * (A * A) * P := by
        simp only [rotMat]
        calc (Pᵀ * A * P) * (Pᵀ * A * P)
            = Pᵀ * A * (P * Pᵀ) * A * P := by simp only [Matrix.mul_assoc]
          _ = Pᵀ * A * 1 * A * P := by rw [hP']
          _ = Pᵀ * (A * A) * P := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [hmul, Matrix.trace_mul_cycle, hP', Matrix.one_mul]
    have h1 := hfrob_orth (hT.val x) Q (hT.val_symm x) hQ hQ'
    have h2 := hfrob_orth (hT.val x) (Qx x) (hT.val_symm x) (hQx_orth x hx₃).1 (hQx_orth x hx₃).2
    rw [hdiag] at h1
    have hdiag_sq : ∑ a : Fin n, ∑ b : Fin n, (Matrix.diagonal lam a b) ^ 2 =
        ∑ i : Fin n, (lam i) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h0; exact (h0 (Finset.mem_univ a)).elim
    linarith
  have hsum_lam_sq_le : ∑ i : Fin n, (lam i) ^ 2 ≤ Mfrob := by
    rw [hsum_lam_sq_eq]
    have h1 : |(∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2) - F0| < 1 :=
      hVU₄ hxV
    have h2 := abs_sub_abs_le_abs_sub
      (∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2) F0
    have h3 : (∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2) ≤
        |∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2| := le_abs_self _
    linarith
  -- Euler identity: `∑ i, Ψ^{ii} lam_i = Ψ(h) = f_M x`.
  have heuler : ∑ i : Fin n, rotMat Q (matGrad Ψ.val (hT.val x)) i i * lam i = f_M x := by
    rw [← hpde x]
    exact ΨH.euler_one_homog (hT.val x) Q lam hQ hQ' hdiag (hT.val_symm x) (hadm x)
  -- Split the curvature sum into extrinsic + ambient parts!
  have hcurv_sum :
      ∑ i : Fin n, rotMat Q (matGrad Ψ.val (hT.val x)) i i * lam i *
        (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i) =
      σ * lam m * (∑ i ∈ Finset.univ.erase m,
        rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) +
      τ_N * f_M x - τ_N * rotMat Q (matGrad Ψ.val (hT.val x)) m m * lam m := by
    have hrew :
        (∑ i : Fin n, rotMat Q (matGrad Ψ.val (hT.val x)) i i * lam i *
          (leviCivitaConnection I M).riemannCurvatureTensor x (vQ i) (vQ m) (vQ m) (vQ i)) =
        ∑ i : Fin n, if i = m then 0 else
          (σ * lam m * (rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) +
            τ_N * (rotMat Q (matGrad Ψ.val (hT.val x)) i i * lam i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hRm_val i]
      by_cases him : i = m
      · simp [him]
      · simp only [him, ↓reduceIte]; ring
    rw [hrew, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
      ext i; simp [Finset.mem_erase]
    rw [hcompl, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (f := fun i => rotMat Q (matGrad Ψ.val (hT.val x)) i i * lam i)
        (Finset.mem_univ m), heuler]
    ring
  -- Lower bound the extrinsic sum `σ * lam m * ∑_{i ≠ m} Ψ^{ii} lam_i^2 ≥ -(|σ| * Mfrob * n^2 * LamF) * lam m`.
  have hext_sum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase m,
      rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_trans (le_of_lt hlamF) (hF1_bnds i).1) (sq_nonneg _)
  have hext_sum_le : ∑ i ∈ Finset.univ.erase m,
      rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2 ≤ ((n : ℝ) ^ 2 * LamF) * Mfrob := by
    calc ∑ i ∈ Finset.univ.erase m, rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2
        ≤ ∑ i : Fin n, rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (le_trans (le_of_lt hlamF) (hF1_bnds i).1) (sq_nonneg _)
      _ ≤ ∑ i : Fin n, ((n : ℝ) ^ 2 * LamF) * (lam i) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hF1_bnds i).2 (sq_nonneg _)
      _ = ((n : ℝ) ^ 2 * LamF) * ∑ i : Fin n, (lam i) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ((n : ℝ) ^ 2 * LamF) * Mfrob :=
          mul_le_mul_of_nonneg_left hsum_lam_sq_le (by positivity)
  have hext_lb : -(|σ| * Mfrob * ((n : ℝ) ^ 2 * LamF)) * lam m ≤
      σ * lam m * (∑ i ∈ Finset.univ.erase m,
        rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) := by
    have h1 : -|σ| ≤ σ := neg_abs_le σ
    have h2 : -|σ| * (∑ i ∈ Finset.univ.erase m,
        rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) ≤
        σ * (∑ i ∈ Finset.univ.erase m,
        rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 hext_sum_nn
    have h3 : -(|σ| * Mfrob * ((n : ℝ) ^ 2 * LamF)) ≤
        -|σ| * (∑ i ∈ Finset.univ.erase m,
        rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) := by
      have h4 : |σ| * (∑ i ∈ Finset.univ.erase m,
          rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2) ≤
          |σ| * (((n : ℝ) ^ 2 * LamF) * Mfrob) :=
        mul_le_mul_of_nonneg_left hext_sum_le (abs_nonneg σ)
      linarith
    have h5 : -(|σ| * Mfrob * ((n : ℝ) ^ 2 * LamF)) * lam m ≤
        (σ * (∑ i ∈ Finset.univ.erase m,
          rotMat Q (matGrad Ψ.val (hT.val x)) i i * (lam i) ^ 2)) * lam m :=
      mul_le_mul_of_nonneg_right (le_trans h3 h2) (hlam_nn m)
    linarith
  -- Lower bound `-τ_N * Ψ^{mm} * lam m ≥ -(|τ_N| * n^2 * LamF) * lam m`.
  have htau_lb : -(|τ_N| * ((n : ℝ) ^ 2 * LamF)) * lam m ≤
      -(τ_N * rotMat Q (matGrad Ψ.val (hT.val x)) m m * lam m) := by
    have hpsi_nn : 0 ≤ rotMat Q (matGrad Ψ.val (hT.val x)) m m :=
      le_trans (le_of_lt hlamF) (hF1_bnds m).1
    have h1 : τ_N * rotMat Q (matGrad Ψ.val (hT.val x)) m m ≤ |τ_N| * ((n : ℝ) ^ 2 * LamF) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self τ_N) hpsi_nn)
        (mul_le_mul_of_nonneg_left (hF1_bnds m).2 (abs_nonneg τ_N))
    have h2 : (τ_N * rotMat Q (matGrad Ψ.val (hT.val x)) m m) * lam m ≤
        (|τ_N| * ((n : ℝ) ^ 2 * LamF)) * lam m :=
      mul_le_mul_of_nonneg_right h1 (hlam_nn m)
    linarith
  have hamb := hU₂ x hx₂ Q lam hQ hQ' hdiag m
  have hsqrt_nn : 0 ≤ Real.sqrt (∑ a : Fin n, (rotTensor3 Q (hT.deriv1 x) m m a) ^ 2) :=
    Real.sqrt_nonneg _
  have hc_extra : 0 ≤ c_curv * Real.sqrt (∑ a : Fin n, (rotTensor3 Q (hT.deriv1 x) m m a) ^ 2) :=
    mul_nonneg hc_curv_nn hsqrt_nn
  change _ ≥ _
  rw [hcurv_sum]
  dsimp only [c_curv] at hc_extra ⊢
  linarith

end SpaceformHypersurfaceCRT

/-!
### Section 3: Concrete Euclidean Hypersurfaces `M^n ↪ ℝ^{n+1}` (Proved `[BIS6, p. 15]` +
Theorem 2.5 + Corollary 2.6)
-/

section EuclideanHypersurface

/-- Standard flat Euclidean nondegenerate metric on `ℝ^{n+1} = EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclideanAmbientMetric (n : ℕ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (M := EuclideanSpace ℝ (Fin (n + 1))) :=
  ContMDiffNondegenerateMetric.const (innerSL ℝ)
    ⟨fun u v => real_inner_comm v u⟩
    (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu => by
      have h0 : ⟪u, u⟫_ℝ = 0 := hu u
      exact inner_self_eq_zero.mp h0)

@[simp] theorem euclideanAmbientMetric_apply (n : ℕ)
    (z u v : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanAmbientMetric n z u v = ⟪u, v⟫_ℝ := rfl

/-- The standard Euclidean flat covariant derivative `fderiv` on `ℝ^{n+1}`. -/
def euclideanFlatConn (n : ℕ) :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) :
        EuclideanSpace ℝ (Fin (n + 1)) → Type _) where
  toFun Y z := fderiv ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) =>
    (Y q : EuclideanSpace ℝ (Fin (n + 1)))) z
  isCovariantDerivativeOnUniv :=
    { add := fun {Y₁ Y₂ z} hY₁ hY₂ _ => by
        have hd₁ : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) =>
            (Y₁ q : EuclideanSpace ℝ (Fin (n + 1)))) z :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁
        have hd₂ : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) =>
            (Y₂ q : EuclideanSpace ℝ (Fin (n + 1)))) z :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₂
        exact fderiv_add hd₁ hd₂
      leibniz := fun {Y φ z} hY hφ _ => by
        let Y0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := Y
        have hdY : DifferentiableAt ℝ Y0 z :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
        have hdφ : DifferentiableAt ℝ φ z := mdifferentiableAt_iff_differentiableAt.1 hφ
        ext w
        let w0 : EuclideanSpace ℝ (Fin (n + 1)) := w
        have hsm := congrArg (fun M => M w0) (hdφ.hasFDerivAt.smul hdY.hasFDerivAt).fderiv
        change fderiv ℝ (φ • Y0) z w0 =
          φ z • fderiv ℝ Y0 z w0 +
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) φ z w0 • Y0 z
        rw [hsm, mvfderiv_eq_fderiv]
        simp only [hs_clm_add_apply, hs_clm_smul_apply,
          ContinuousLinearMap.smulRight_apply]
        abel }

/-- `euclideanFlatConn n` is the Levi-Civita connection of `euclideanAmbientMetric n`. -/
theorem euclideanAmbientMetric_isLeviCivita_flat (n : ℕ) :
    (euclideanAmbientMetric n).IsLeviCivitaConnection (euclideanFlatConn n) := by
  refine ⟨?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro z Y₁ Z₁ hY₁ hZ₁ w
    let E_amb := EuclideanSpace ℝ (Fin (n + 1))
    let w0 : E_amb := w
    let Y1f : E_amb → E_amb := fun q => Y₁ q
    let Z1f : E_amb → E_amb := fun q => Z₁ q
    have hd := ((innerSL ℝ).isBoundedBilinearMap.hasFDerivAt (p := (Y1f z, Z1f z))).comp z
      ((TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁).hasFDerivAt.prodMk
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ₁).hasFDerivAt)
    have hfun : (fun q => euclideanAmbientMetric n q (Y₁ q) (Z₁ q)) =
        (fun p : E_amb × E_amb => (innerSL ℝ) p.1 p.2) ∘ fun q => (Y1f q, Z1f q) := rfl
    rw [hfun, mvfderiv_eq_fderiv]
    change fderiv ℝ ((fun p : E_amb × E_amb => (innerSL ℝ) p.1 p.2) ∘ fun q => (Y1f q, Z1f q)) z w0 = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    change ⟪Y1f z, fderiv ℝ Z1f z w0⟫_ℝ + ⟪fderiv ℝ Y1f z w0, Z1f z⟫_ℝ =
      ⟪fderiv ℝ Y1f z w0, Z1f z⟫_ℝ + ⟪Y1f z, fderiv ℝ Z1f z w0⟫_ℝ
    ring
  · rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y z _ _
    rw [VectorField.mlieBracket_eq_lieBracket]
    rfl

/-- `(euclideanAmbientMetric n).leviCivitaConnection` agrees with ordinary `fderiv` on all
differentiable vector fields. -/
theorem euclideanAmbientMetric_leviCivitaConnection_eq (n : ℕ)
    {Y : Π z : EuclideanSpace ℝ (Fin (n + 1)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) z}
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hY : MDiffAt (T% Y) z)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) z) :
    (euclideanAmbientMetric n).leviCivitaConnection Y z w =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) =>
        (Y q : EuclideanSpace ℝ (Fin (n + 1)))) z w :=
  (euclideanAmbientMetric n).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (euclideanAmbientMetric_isLeviCivita_flat n) hY w

/-- Flatness of Euclidean space: `(euclideanAmbientMetric n).leviCivitaConnection.curvatureTensor = 0`. -/
theorem euclideanAmbientMetric_curvatureTensor_eq_zero (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1)))
    (a b c : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) z) :
    (euclideanAmbientMetric n).leviCivitaConnection.curvatureTensor z a b c = 0 := by
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let cov := (euclideanAmbientMetric n).leviCivitaConnection
  have hconst_sm : ∀ (v₀ : E_amb),
      ContMDiff J J.tangent ∞
        (fun q : E_amb => TotalSpace.mk' E_amb (E := TangentSpace J) q (v₀ : TangentSpace J q)) :=
    fun v₀ q => contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  let X : Π q : E_amb, TangentSpace J q := fun _ => a
  let Y : Π q : E_amb, TangentSpace J q := fun _ => b
  let Z : Π q : E_amb, TangentSpace J q := fun _ => c
  have hX : ContMDiff J J.tangent ∞ (fun q => TotalSpace.mk' E_amb q (X q)) := hconst_sm a
  have hY : ContMDiff J J.tangent ∞ (fun q => TotalSpace.mk' E_amb q (Y q)) := hconst_sm b
  have hZ : ContMDiff J J.tangent ∞ (fun q => TotalSpace.mk' E_amb q (Z q)) := hconst_sm c
  have hDZ : ∀ q (v : TangentSpace J q), cov Z q v = 0 := fun q v => by
    rw [euclideanAmbientMetric_leviCivitaConnection_eq n (hZ.mdifferentiable (by simp) q) v]
    change fderiv ℝ (fun _ : E_amb => (c : E_amb)) q (v : E_amb) = 0
    rw [(hasFDerivAt_const (c : E_amb) q).fderiv]; rfl
  have hfunY : (fun q => cov Z q (Y q)) = fun _ => (0 : E_amb) := funext fun q => hDZ q (Y q)
  have hfunX : (fun q => cov Z q (X q)) = fun _ => (0 : E_amb) := funext fun q => hDZ q (X q)
  let Z0 : Π q : E_amb, TangentSpace J q := fun _ => (0 : E_amb)
  have hZ0 : ContMDiff J J.tangent ∞ (fun q => TotalSpace.mk' E_amb q (Z0 q)) := hconst_sm 0
  have h0_md : MDifferentiableAt J J.tangent (fun q => TotalSpace.mk' E_amb q (Z0 q)) z :=
    hZ0.mdifferentiable (by simp) z
  have hD0 : ∀ v : TangentSpace J z, cov Z0 z v = 0 := fun v => by
    rw [euclideanAmbientMetric_leviCivitaConnection_eq n h0_md v]
    change fderiv ℝ (fun _ : E_amb => (0 : E_amb)) z (v : E_amb) = 0
    rw [(hasFDerivAt_const (0 : E_amb) z).fderiv]; rfl
  change cov.curvatureTensor z (X z) (Y z) (Z z) = 0
  rw [cov.curvatureTensor_apply z hX hY hZ, curvatureOperator_apply, hfunY, hfunX]
  change cov Z0 z (X z) - cov Z0 z (Y z) - cov Z z _ = 0
  rw [hD0, hD0, hDZ, sub_self, sub_zero]

section EuclideanSubmanifoldCalculus

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] in
private lemma euclidean_hf_inner {n : ℕ}
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    (x : M) (u v : TangentSpace I x) :
    ⟪(mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x u : EuclideanSpace ℝ (Fin (n + 1))),
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x v : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ =
    ⟪u, v⟫_ℝ := by
  have h := hf x u v
  rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] at h
  exact h

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
private lemma mdifferentiableAt_euclidean_pullback_iff {n : ℕ}
    (f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯)
    {V : Π x : M, ((f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) x} {x : M} :
    MDifferentiableAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
        (E := (f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) y (V y)) x ↔
    MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun y ↦ (V y : EuclideanSpace ℝ (Fin (n + 1)))) x := by
  rw [mdifferentiableAt_section_iff]
  simp only [FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply,
    trivializationAt_model_space_apply]
  rfl

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiffAt_euclidean_pullback_iff {n : ℕ}
    (f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯)
    {V : Π x : M, ((f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) x} {x : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
        (E := (f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) y (V y)) x ↔
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun y ↦ (V y : EuclideanSpace ℝ (Fin (n + 1)))) x := by
  rw [contMDiffAt_section_iff]
  simp only [FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply,
    trivializationAt_model_space_apply]
  rfl

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {g : M → V} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g x) (u : TangentSpace I x) :
    mvfderiv I (fun y => L (g y)) x u = L (mvfderiv I g x u) := by
  exact L.mvfderiv_comp_apply hg u

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
/-- For a smooth map `f : M → ℝ^{n+1}`, the pullback of the Euclidean Levi-Civita connection
along `f` acts on any differentiable `ℝ^{n+1}`-valued map `V : M → ℝ^{n+1}` simply by `mvfderiv I V`! -/
theorem euclidean_pullback_eq_mvfderiv {n : ℕ}
    (f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯)
    {V : M → EuclideanSpace ℝ (Fin (n + 1))} {x : M}
    (hV : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) V x)
    (u : TangentSpace I x) :
    (((euclideanAmbientMetric n).leviCivitaConnection.pullback I f)
      (fun y => (V y : ((f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) y)) x u :
      EuclideanSpace ℝ (Fin (n + 1))) = mvfderiv I V x u := by
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let cov := (euclideanAmbientMetric n).leviCivitaConnection
  let cov' : CovariantDerivative I E_amb ((f : M → E_amb) *ᵖ (TangentSpace J)) :=
    { toFun := fun S y => mvfderiv I (fun q => (S q : E_amb)) y
      isCovariantDerivativeOnUniv :=
        { add := fun {S₁ S₂ y} hS₁ hS₂ _ => by
            have hd₁ : MDifferentiableAt I J (fun q => (S₁ q : E_amb)) y :=
              (mdifferentiableAt_euclidean_pullback_iff I f).mp hS₁
            have hd₂ : MDifferentiableAt I J (fun q => (S₂ q : E_amb)) y :=
              (mdifferentiableAt_euclidean_pullback_iff I f).mp hS₂
            exact mvfderiv_add (I := I) hd₁ hd₂
          leibniz := fun {S φ y} hS hφ _ => by
            have hdS : MDifferentiableAt I J (fun q => (S q : E_amb)) y :=
              (mdifferentiableAt_euclidean_pullback_iff I f).mp hS
            let Sf : M → E_amb := fun q => S q
            have hsm_md : MDifferentiableAt I J (fun q => φ q • Sf q) y := by
              have hbil : MDifferentiableAt 𝓘(ℝ, ℝ × E_amb) J
                  (fun p : ℝ × E_amb => p.1 • p.2) (φ y, Sf y) :=
                ((ContinuousLinearMap.lsmul ℝ ℝ (E := E_amb)).isBoundedBilinearMap.contDiff
                  (n := 1)).contMDiff.mdifferentiable one_ne_zero (φ y, Sf y)
              have hpair : MDifferentiableAt I 𝓘(ℝ, ℝ × E_amb) (fun q => (φ q, Sf q)) y :=
                hφ.prodMk_space hdS
              exact MDifferentiableAt.comp (g := fun p : ℝ × E_amb => p.1 • p.2)
                (f := fun q => (φ q, Sf q)) y hbil hpair
            apply ContinuousLinearMap.ext
            intro v
            apply ext_inner_right ℝ
            intro a
            let L_a : E_amb →L[ℝ] ℝ := (innerSL ℝ).flip a
            have hLa_S : MDifferentiableAt I 𝓘(ℝ) (fun q => ⟪Sf q, a⟫_ℝ) y :=
              L_a.mdifferentiableAt.comp y hdS
            have hfun : (fun q => L_a (φ q • Sf q)) = φ * fun q => ⟪Sf q, a⟫_ℝ :=
              funext fun q => by
                change ⟪φ q • Sf q, a⟫_ℝ = φ q * ⟪Sf q, a⟫_ℝ; rw [real_inner_smul_left]
            change L_a (mvfderiv I (fun q => φ q • Sf q) y v) =
              ⟪φ y • mvfderiv I Sf y v + mvfderiv I φ y v • Sf y, a⟫_ℝ
            rw [← mvfderiv_clm_comp I L_a hsm_md v, hfun,
              mvfderiv_mul hφ hLa_S, hs_clm_add_apply, hs_clm_smul_apply, hs_clm_smul_apply,
              smul_eq_mul, smul_eq_mul,
              show mvfderiv I (fun q => ⟪Sf q, a⟫_ℝ) y v = ⟪mvfderiv I Sf y v, a⟫_ℝ from
                mvfderiv_clm_comp I L_a hdS v,
              inner_add_left, real_inner_smul_left, real_inner_smul_left]
            change φ y * ⟪mvfderiv I Sf y v, a⟫_ℝ + ⟪Sf y, a⟫_ℝ * mvfderiv I φ y v = _
            ring } }
  have hV_sec : MDifferentiableAt I (I.prod 𝓘(ℝ, E_amb))
      (fun y => TotalSpace.mk' E_amb (E := (f : M → E_amb) *ᵖ (TangentSpace J)) y (V y)) x :=
    (mdifferentiableAt_euclidean_pullback_iff I f).mpr hV
  have huniq := CovariantDerivative.eq_pullback_of_comp_eq cov f (cov' := cov')
    (f.contMDiff.mdifferentiable (by simp) x) (fun σ hσ => by
      apply ContinuousLinearMap.ext
      intro v
      have hσ_d : DifferentiableAt ℝ (fun q : E_amb => (σ q : E_amb)) (f x) :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ
      have hσ_md : MDifferentiableAt J J (fun q : E_amb => (σ q : E_amb)) (f x) :=
        mdifferentiableAt_iff_differentiableAt.2 hσ_d
      have hcomp := mfderiv_comp_apply x hσ_md (f.contMDiff.mdifferentiable (by simp) x) v
      have hmf_fd :
          (mfderiv 𝓘(ℝ, E_amb) 𝓘(ℝ, E_amb) (fun q : E_amb => (σ q : E_amb)) (f x)
            (mfderiv I J f x v) : E_amb) =
          fderiv ℝ (fun q : E_amb => (σ q : E_amb)) (f x) (mfderiv I J f x v) :=
        congrArg (fun L => L ((mfderiv I J f x v : E_amb)))
          (mfderiv_eq_fderiv (f := fun q : E_amb => (σ q : E_amb)) (x := f x))
      change mfderiv I J ((fun q : E_amb => (σ q : E_amb)) ∘ f) x v =
        (cov σ (f x) (mfderiv I J f x v) : E_amb)
      rw [hcomp, euclideanAmbientMetric_leviCivitaConnection_eq n hσ]
      exact hmf_fd) hV_sec
  exact (congrArg (fun L => L u) huniq).symm

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of `V : M → ℝ^{n+1}` as a pullback section of `f *ᵖ T(ℝ^{n+1})`. -/
theorem contMDiff_pullback_section_of_euclidean {n : ℕ}
    (f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯)
    {V : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ V) :
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
        (E := (f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) x (V x)) :=
  fun x => (contMDiffAt_euclidean_pullback_iff I f).mpr (hV x)

omit [I.Boundaryless] in
/-- **Euclidean coordinate Hessian (Gauss formula)**: for any constant `a ∈ ℝ^{n+1}`,
`Hess (y ↦ ⟪f y, a⟫)(u, v) = -h(u, v) * ⟪ν x, a⟫`. -/
theorem euclidean_coord_hessian {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (x : M) (u v : TangentSpace I x) :
    hessian I (fun y => ⟪f y, a⟫_ℝ) x u v =
      -(scalarSFFSection I 𝓘(ℝ, _) hf (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun
        x u v * ⟪ν x, a⟫_ℝ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let gN := euclideanAmbientMetric n
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covM := leviCivitaConnection I M
  let ν_sec : Π y : M, ((f : M → E_amb) *ᵖ (TangentSpace J)) y := fun y => ν y
  have hν_sec_sm := contMDiff_pullback_section_of_euclidean I f hν_sm
  let L_a : E_amb →L[ℝ] ℝ := (innerSL ℝ).flip a
  let φ : M → ℝ := fun y => ⟪f y, a⟫_ℝ
  have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := L_a.contDiff.contMDiff.comp f.contMDiff
  have hφ_mv : ∀ (y : M) (w : TangentSpace I y), mvfderiv I φ y w = ⟪mfderiv I J f y w, a⟫_ℝ :=
    fun y w => mvfderiv_clm_comp I L_a (f.contMDiff.mdifferentiable (by simp) y) w
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I EM ∞ v
  subst hYx
  have hY_md : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hG_md : MDiffAt (T% (mgradient I φ)) x :=
    mdifferentiableAt_mgradient ((hφ_sm x).of_le (by simp))
  have hinner_eq : (fun y => ⟪mgradient I φ y, Y y⟫_ℝ) =
      fun y => L_a (pushforwardVec f Y y) := funext fun y => by
    rw [inner_mgradient, hφ_mv]; rfl
  have hpf_md : MDifferentiableAt I J (fun y => (pushforwardVec f Y y : E_amb)) x :=
    (mdifferentiableAt_euclidean_pullback_iff I f).mp (mdifferentiableAt_pushforwardVec f hY_md)
  have hhess : hessian I φ x u (Y x) =
      mvfderiv I (fun y => ⟪mgradient I φ y, Y y⟫_ℝ) x u -
        ⟪mgradient I φ x, covM Y x u⟫_ℝ := by
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend EM u) hG_md hY_md
    simp only [FiberBundle.extend_apply_self] at hmc
    rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
    linarith
  rw [hhess, hinner_eq, inner_mgradient, hφ_mv]
  have hcomp_mv : mvfderiv I (fun y => L_a (pushforwardVec f Y y)) x u =
      L_a (mvfderiv I (fun y => (pushforwardVec f Y y : E_amb)) x u) :=
    mvfderiv_clm_comp I L_a hpf_md u
  rw [hcomp_mv, ← euclidean_pullback_eq_mvfderiv I f hpf_md u,
    pullback_pushforwardVec_eq_add_secondFundForm gN.leviCivitaConnection gM gN f hf hY_md u,
    inducedConn_eq_leviCivitaConnection I J hf hY_md u]
  let w1 : E_amb := mfderiv I J f x (covM Y x u)
  let w2 : E_amb := secondFundForm gN.leviCivitaConnection gM gN f x u (Y x)
  change ⟪w1 + w2, a⟫_ℝ - ⟪w1, a⟫_ℝ = _
  rw [inner_add_left, add_sub_cancel_left]
  dsimp only [w2]
  rw [secondFundForm_eq_neg_smul_unitNormal I J hn finrank_euclideanSpace_fin hf (by norm_num)
    hν_sec_sm hν_nor hν_unit x u (Y x)]
  change ⟪(-(1 * (scalarSFFSection I J hf hν_sec_sm).toFun x u (Y x))) • ν x, a⟫_ℝ = _
  rw [real_inner_smul_left]
  ring

omit [I.Boundaryless] in
/-- **Euclidean half-radius-squared Hessian**: for `ρ(y) = (1 / 2) * ‖f y‖^2`,
`Hess ρ(u, v) = ⟪u, v⟫ - ⟪f x, ν x⟫ * h(u, v)`. -/
theorem euclidean_half_norm_sq_hessian {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    (x : M) (u v : TangentSpace I x) :
    hessian I (fun y => (1 / 2 : ℝ) * ‖f y‖ ^ 2) x u v =
      ⟪u, v⟫_ℝ - ⟪f x, ν x⟫_ℝ *
        (scalarSFFSection I 𝓘(ℝ, _) hf (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun
          x u v := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let φ : Fin (n + 1) → M → ℝ := fun k y => ⟪f y, b k⟫_ℝ
  have hφ_sm : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k) := fun k =>
    ((innerSL ℝ).flip (b k)).contDiff.contMDiff.comp f.contMDiff
  have hφ_mv : ∀ k (w : TangentSpace I x), mvfderiv I (φ k) x w = ⟪mfderiv I J f x w, b k⟫_ℝ :=
    fun k w => mvfderiv_clm_comp I ((innerSL ℝ).flip (b k))
      (f.contMDiff.mdifferentiable (by simp) x) w
  have hnorm_eq : (fun y => (1 / 2 : ℝ) * ‖f y‖ ^ 2) =
      fun y => ∑ k : Fin (n + 1), (1 / 2 : ℝ) * (φ k y * φ k y) := by
    funext y
    rw [← Finset.mul_sum]
    congr 1
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (f y) (f y)]
    refine Finset.sum_congr rfl fun k _ => by simp only [φ, real_inner_comm]
  have hhess_sum : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → M → ℝ),
      (∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (F k) x) →
      hessian I (fun y => ∑ k ∈ s, F k y) x u v = ∑ k ∈ s, hessian I (F k) x u v := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
      have h0 : mgradient I (fun _ : M => (0 : ℝ)) = 0 := by
        funext y; exact ext_inner_right ℝ fun w => by simp
      rw [h0, (leviCivitaConnection I M).zero]; simp
    | @insert a s ha ih =>
      have hF_a := hF a (Finset.mem_insert_self a s)
      have hF_s : ContMDiffAt I 𝓘(ℝ) 2 (fun y => ∑ k ∈ s, F k y) x :=
        ContMDiffAt.sum fun k hk => hF k (Finset.mem_insert_of_mem hk)
      have hfun : (fun y => ∑ k ∈ insert a s, F k y) =
          fun y => F a y + ∑ k ∈ s, F k y := funext fun y => Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]
      exact TauCeti.Manifold.hessian_add_at I hF_a hF_s u v
  rw [hnorm_eq, hhess_sum Finset.univ (fun k y => (1 / 2 : ℝ) * (φ k y * φ k y)) fun k _ =>
    contMDiffAt_const.mul (((hφ_sm k x).of_le (by simp)).mul ((hφ_sm k x).of_le (by simp)))]
  have hterm : ∀ k : Fin (n + 1),
      hessian I (fun y => (1 / 2 : ℝ) * (φ k y * φ k y)) x u v =
        ⟪mfderiv I J f x u, b k⟫_ℝ * ⟪mfderiv I J f x v, b k⟫_ℝ -
          (scalarSFFSection I 𝓘(ℝ, _) hf (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun
            x u v * (⟪f x, b k⟫_ℝ * ⟪ν x, b k⟫_ℝ) := fun k => by
    have hmul_c : hessian I (fun y => (1 / 2 : ℝ) * (φ k y * φ k y)) x u v =
        (1 / 2 : ℝ) * hessian I (fun y => φ k y * φ k y) x u v := by
      have hc := hessian_mul I (f := fun _ => (1 / 2 : ℝ)) (g := fun y => φ k y * φ k y)
        contMDiffAt_const (((hφ_sm k x).of_le (by simp)).mul ((hφ_sm k x).of_le (by simp))) u v
      have h0 : hessian I (fun _ : M => (1 / 2 : ℝ)) x u v = 0 := by
        have h1 := TauCeti.Manifold.hessian_add_const (I := I)
          (fun _ : M => (0 : ℝ)) (1 / 2 : ℝ) x u v
        simp only [zero_add] at h1
        rw [h1, I.hessian_eq_inner_leviCivitaConnection_mgradient]
        have hgm : mgradient I (fun _ : M => (0 : ℝ)) = 0 := by
          funext y; exact ext_inner_right ℝ fun w => by simp
        rw [hgm, (leviCivitaConnection I M).zero]; simp
      simp only [hc, h0, mvfderiv_const, hs_clm_zero_apply]; ring
    rw [hmul_c, hessian_mul I ((hφ_sm k x).of_le (by simp)) ((hφ_sm k x).of_le (by simp)) u v,
      hφ_mv k u, hφ_mv k v, euclidean_coord_hessian I hn hf hν_sm hν_nor hν_unit (b k) x u v]
    simp only [φ]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ k : Fin (n + 1), ⟪mfderiv I J f x u, b k⟫_ℝ * ⟪mfderiv I J f x v, b k⟫_ℝ = ⟪u, v⟫_ℝ := by
    let dfu : E_amb := mfderiv I J f x u
    let dfv : E_amb := mfderiv I J f x v
    have hcomm : ∑ k : Fin (n + 1), ⟪dfu, b k⟫_ℝ * ⟪dfv, b k⟫_ℝ = ⟪dfu, dfv⟫_ℝ := by
      rw [← b.sum_inner_mul_inner dfu dfv]
      refine Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (b k) dfv]
    exact hcomm.trans (euclidean_hf_inner I hf x u v)
  have h2 : ∑ k : Fin (n + 1), ⟪f x, b k⟫_ℝ * ⟪ν x, b k⟫_ℝ = ⟪f x, ν x⟫_ℝ := by
    rw [← b.sum_inner_mul_inner (f x) (ν x)]
    refine Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (b k) (ν x)]
  rw [h1, h2]; ring

/-- **Zero postulated elliptic point**: on any compact nonempty boundaryless smooth hypersurface
`f : M^n ↪ ℝ^{n+1}` enclosing the origin (`∀ x, 0 < ⟪f x, ν x⟫`), the second fundamental form
`h` is **strictly positive definite at a global maximizer `y₀` of `x ↦ (1/2) ‖f x‖^2`**! -/
theorem euclidean_exists_posDef_of_compact [CompactSpace M] [Nonempty M]
    {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    (hs_pos : ∀ x : M, 0 < ⟪f x, ν x⟫_ℝ) :
    ∃ y₀ : M, ∀ v : TangentSpace I y₀, v ≠ 0 →
      0 < (scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun y₀ v v := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let ρ : M → ℝ := fun y => (1 / 2 : ℝ) * ‖f y‖ ^ 2
  have hρ_sm : ContMDiff I 𝓘(ℝ) ∞ ρ := by
    have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y => ⟪f y, f y⟫_ℝ) :=
      ((innerSL ℝ).isBoundedBilinearMap.contDiff.contMDiff).comp
        (f.contMDiff.prodMk_space f.contMDiff)
    exact (contMDiff_const.mul hsq).congr fun y => by
      change (1 / 2 : ℝ) * ‖f y‖ ^ 2 = (1 / 2 : ℝ) * ⟪f y, f y⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
  obtain ⟨y₀, _, hmax_on⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hρ_sm.continuous.continuousOn
  have hmax : IsLocalMax ρ y₀ := hmax_on.isLocalMax Filter.univ_mem
  have hy₀_int : I.IsInteriorPoint y₀ := BoundarylessManifold.isInteriorPoint
  refine ⟨y₀, fun v hv => ?_⟩
  have hhess_np : hessian I ρ y₀ v v ≤ 0 :=
    TauCeti.Manifold.hessian_self_nonpos_of_isLocalMax ((hρ_sm y₀).of_le (by simp)) hy₀_int hmax v
  rw [euclidean_half_norm_sq_hessian I hn hf hν_sm hν_nor hν_unit y₀ v v] at hhess_np
  have hvv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  nlinarith [hs_pos y₀]

omit [I.Boundaryless] [T2Space M] in
/-- **Euclidean Weingarten formula**: `mvfderiv I ν x u = mfderiv f x (-(submanifoldShapeOp x (ν x) u))`. -/
theorem euclidean_weingarten {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I ν x u =
      mfderiv I 𝓘(ℝ, _) f x
        (-(submanifoldShapeOp (euclideanAmbientMetric n).leviCivitaConnection
          (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
          (euclideanAmbientMetric n) f hf x (ν x) u)) := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let gN := euclideanAmbientMetric n
  let ν_sec : Π y : M, ((f : M → EuclideanSpace ℝ (Fin (n + 1))) *ᵖ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))) y := fun y => ν y
  have hν_sec_sm := contMDiff_pullback_section_of_euclidean I f hν_sm
  rw [← euclidean_pullback_eq_mvfderiv I f (hν_sm.mdifferentiable (by simp) x) u,
    pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn gN.leviCivitaConnection gM gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hf (V := ν_sec) hν_nor
      (hν_sec_sm.mdifferentiable (by simp) x) u,
    normalConn_unitNormal_eq_zero I 𝓘(ℝ, _) hn finrank_euclideanSpace_fin hf (by norm_num)
      hν_sec_sm hν_nor hν_unit x u, add_zero, map_neg]

/-- **Principal-direction Weingarten formula**: along a principal direction `e_m` with principal
curvature `lam m`, `mvfderiv I ν x (e_m) = lam m • mfderiv I f x (e_m)`. -/
theorem euclidean_weingarten_principal {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    {x : M} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hQ : Qᵀ * Q = 1)
    (hdiag : rotMat Q (((scalarSFFSection I 𝓘(ℝ, _) hf
      (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
      Matrix.diagonal lam)
    (m : Fin n) :
    mvfderiv I ν x (rotateBasis (tangentBasisAt I hn x) Q hQ m) =
      lam m • mfderiv I 𝓘(ℝ, _) f x (rotateBasis (tangentBasisAt I hn x) Q hQ m) := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let gN := euclideanAmbientMetric n
  let h := scalarSFFSection I 𝓘(ℝ, _) hf (contMDiff_pullback_section_of_euclidean I f hν_sm)
  let hT := h.toSmoothSymTensor I hn
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  rw [euclidean_weingarten I hn hf hν_sm hν_nor hν_unit x (vQ m), ← map_smul]
  congr 1
  apply ext_inner_right ℝ
  intro w
  rw [← vQ.sum_repr' w, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, real_inner_smul_right]
  congr 1
  have hshape : ⟪-(submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x (ν x) (vQ m)),
      vQ j⟫_ℝ = h.toFun x (vQ m) (vQ j) := by
    rw [inner_neg_left, ← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x _ (vQ j)]
    change -(gM x (submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x (ν x) (vQ m)) (vQ j)) =
      -gN (f x) (secondFundForm gN.leviCivitaConnection gM gN f x (vQ m) (vQ j)) (ν x)
    congr 1
    exact gM_submanifoldShapeOp_eq_gN_secondFundForm gN.leviCivitaConnection gM gN f hf x (ν x) (vQ m) (vQ j)
  have hh_mj : h.toFun x (vQ m) (vQ j) = if m = j then lam m else 0 := by
    have h1 : h.toFun x (vQ m) (vQ j) = rotMat Q (hT.val x) m j := by
      dsimp only [vQ, hT, SmoothBilinSection.toSmoothSymTensor]
      rw [rotateBasis_apply, rotateBasis_apply, rotMat_apply]
      simpa only [Matrix.of_apply] using
        hs_bilin_sum_sum (h.toFun x) (fun p => Q p m) (fun q => Q q j)
          (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
    rw [h1, hdiag, Matrix.diagonal_apply]
  have hvv : ⟪vQ m, vQ j⟫_ℝ = if m = j then 1 else 0 :=
    orthonormal_iff_ite.mp vQ.orthonormal m j
  rw [hshape, hh_mj, real_inner_smul_left, hvv]
  by_cases hmj : m = j <;> simp [hmj]

/-- **Principal-direction Gauss map coordinate Hessian**: for any constant `a ∈ ℝ^{n+1}`,
`Hess (y ↦ ⟪ν y, a⟫)(e_m, e_m) = (∑ k, rotTensor3 Q (hT.deriv1 x) m m k * ⟪df(e_k), a⟫) - lam_m^2 * ⟪ν x, a⟫`. -/
theorem euclidean_gaussMap_coord_hessian {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    {x : M} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hQ : Qᵀ * Q = 1)
    (hdiag : rotMat Q (((scalarSFFSection I 𝓘(ℝ, _) hf
      (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
      Matrix.diagonal lam)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin n) :
    hessian I (fun y => ⟪ν y, a⟫_ℝ) x
        (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m) =
      (∑ k : Fin n,
        rotTensor3 Q (((scalarSFFSection I 𝓘(ℝ, _) hf
          (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).deriv1 x)
          m m k *
          ⟪mfderiv I 𝓘(ℝ, _) f x (rotateBasis (tangentBasisAt I hn x) Q hQ k), a⟫_ℝ) -
        (lam m) ^ 2 * ⟪ν x, a⟫_ℝ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let gN := euclideanAmbientMetric n
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covM := leviCivitaConnection I M
  let ν_sec : Π y : M, ((f : M → E_amb) *ᵖ (TangentSpace J)) y := fun y => ν y
  have hν_sec_sm := contMDiff_pullback_section_of_euclidean I f hν_sm
  let h := scalarSFFSection I J hf hν_sec_sm
  let hT := h.toSmoothSymTensor I hn
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  let L_a : E_amb →L[ℝ] ℝ := (innerSL ℝ).flip a
  let ψ : M → ℝ := fun y => ⟪ν y, a⟫_ℝ
  have hψ_sm : ContMDiff I 𝓘(ℝ) ∞ ψ := L_a.contDiff.contMDiff.comp hν_sm
  have hψ_mv : ∀ (y : M) (w : TangentSpace I y), mvfderiv I ψ y w = ⟪mvfderiv I ν y w, a⟫_ℝ :=
    fun y w => mvfderiv_clm_comp I L_a (hν_sm.mdifferentiable (by simp) y) w
  -- Extend `vQ m` to a smooth vector field `Y` on `M`.
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I EM ∞ (vQ m)
  have hY_md : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  -- Define the smooth Weingarten field `Z y := -(submanifoldShapeOp ... y (ν y) (Y y)) = gM.sharp y (h y (Y y))`.
  let Z : Π y : M, TangentSpace I y := fun y =>
    -(submanifoldShapeOp gN.leviCivitaConnection gM gN f hf y (ν y) (Y y))
  have hZ_inner : ∀ (y : M) (w : TangentSpace I y), ⟪Z y, w⟫_ℝ = h.toFun y (Y y) w := fun y w => by
    dsimp only [Z]
    rw [inner_neg_left, ← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M y _ w]
    change -(gM y (submanifoldShapeOp gN.leviCivitaConnection gM gN f hf y (ν y) (Y y)) w) =
      -gN (f y) (secondFundForm gN.leviCivitaConnection gM gN f y (Y y) w) (ν y)
    congr 1
    exact gM_submanifoldShapeOp_eq_gN_secondFundForm gN.leviCivitaConnection gM gN f hf y (ν y) (Y y) w
  have hZ_sharp : ∀ y : M, Z y = gM.sharp y (h.toFun y (Y y)).toLinearMap := fun y => by
    rw [gM.eq_sharp_iff]
    intro w
    simpa [gM, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using hZ_inner y w
  have hZ_sm : CMDiff ∞ (T% Z) := by
    intro y
    have hHY : ContMDiffAt I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
        (fun q => TotalSpace.mk' (EM →L[ℝ] ℝ)
          (E := fun z => TangentSpace I z →L[ℝ] ℝ) q (h.toFun q (Y q))) y :=
      (h.smooth y).clm_bundle_apply (hY y)
    exact (gM.contMDiffAt_sharp le_rfl hHY).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrArg (TotalSpace.mk' EM q) (hZ_sharp q))
  have hZ_md : MDiffAt (T% Z) x := hZ_sm.mdifferentiable (by simp) x
  have hZx : Z x = lam m • vQ m := by
    apply ext_inner_right ℝ
    intro w
    rw [← vQ.sum_repr' w, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right]
    congr 1
    rw [hZ_inner, hYx]
    have hh_mj : h.toFun x (vQ m) (vQ j) = if m = j then lam m else 0 := by
      have h1 : h.toFun x (vQ m) (vQ j) = rotMat Q (hT.val x) m j := by
        dsimp only [vQ, hT, SmoothBilinSection.toSmoothSymTensor]
        rw [rotateBasis_apply, rotateBasis_apply, rotMat_apply]
        simpa only [Matrix.of_apply] using
          hs_bilin_sum_sum (h.toFun x) (fun p => Q p m) (fun q => Q q j)
            (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
      rw [h1, hdiag, Matrix.diagonal_apply]
    have hvv : ⟪vQ m, vQ j⟫_ℝ = if m = j then 1 else 0 :=
      orthonormal_iff_ite.mp vQ.orthonormal m j
    rw [hh_mj, real_inner_smul_left, hvv]
    by_cases hmj : m = j <;> simp [hmj]
  have hZ_push : ∀ y : M, mvfderiv I ν y (Y y) = pushforwardVec f Z y := fun y =>
    euclidean_weingarten I hn hf hν_sm hν_nor hν_unit y (Y y)
  have hG_md : MDiffAt (T% (mgradient I ψ)) x :=
    mdifferentiableAt_mgradient ((hψ_sm x).of_le (by simp))
  have hhess : hessian I ψ x (vQ m) (Y x) =
      mvfderiv I (fun y => ⟪mgradient I ψ y, Y y⟫_ℝ) x (vQ m) -
        ⟪mgradient I ψ x, covM Y x (vQ m)⟫_ℝ := by
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend EM (vQ m)) hG_md hY_md
    simp only [FiberBundle.extend_apply_self] at hmc
    rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
    linarith
  have hinner_eq : (fun y => ⟪mgradient I ψ y, Y y⟫_ℝ) =
      fun y => L_a (pushforwardVec f Z y) := funext fun y => by
    rw [inner_mgradient, hψ_mv, hZ_push]; rfl
  have hpfZ_md : MDifferentiableAt I J (fun y => (pushforwardVec f Z y : E_amb)) x :=
    (mdifferentiableAt_euclidean_pullback_iff I f).mp (mdifferentiableAt_pushforwardVec f hZ_md)
  have hcomp_mv : mvfderiv I (fun y => L_a (pushforwardVec f Z y)) x (vQ m) =
      L_a (mvfderiv I (fun y => (pushforwardVec f Z y : E_amb)) x (vQ m)) :=
    mvfderiv_clm_comp I L_a hpfZ_md (vQ m)
  -- Compute the tangential vector `Tvec := covM Z x (vQ m) - (-submanifoldShapeOp ... (covM Y x (vQ m)))`
  let S_DY : TangentSpace I x :=
    -(submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x (ν x) (covM Y x (vQ m)))
  have hS_DY_inner : ∀ w : TangentSpace I x, ⟪S_DY, w⟫_ℝ = h.toFun x (covM Y x (vQ m)) w :=
    fun w => by
      dsimp only [S_DY]
      rw [inner_neg_left, ← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x _ w]
      change -(gM x (submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x (ν x) _) w) =
        -gN (f x) (secondFundForm gN.leviCivitaConnection gM gN f x _ w) (ν x)
      congr 1
      exact gM_submanifoldShapeOp_eq_gN_secondFundForm gN.leviCivitaConnection gM gN f hf x (ν x) _ w
  have hTvec_inner : ∀ w : TangentSpace I x,
      ⟪covM Z x (vQ m) - S_DY, w⟫_ℝ =
        covM.derivBilinearTensor h.toFun x (vQ m) w (vQ m) := fun w => by
    obtain ⟨W, hW, hWx⟩ := exists_contMDiff_section_eq I EM ∞ w
    subst hWx
    have hW_md : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
    have hh_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ h.toFun y (σ y) (τ y)) x :=
      fun σ τ hσ hτ => (h.smooth.mdifferentiable (by simp) x).clm_bundle_apply₂_trivial hσ hτ
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend EM (vQ m)) hZ_md hW_md
    simp only [FiberBundle.extend_apply_self] at hmc
    have hfun : (fun y => ⟪Z y, W y⟫_ℝ) = fun y => h.toFun y (Y y) (W y) :=
      funext fun y => hZ_inner y (W y)
    rw [hfun] at hmc
    have hdb := covM.derivBilinearTensor_apply hh_md hY_md hW_md (vQ m)
    rw [hYx] at hdb
    rw [inner_sub_left, hS_DY_inner (W x), hdb]
    have hZW : ⟪Z x, covM W x (vQ m)⟫_ℝ = h.toFun x (vQ m) (covM W x (vQ m)) := by
      rw [hZ_inner x (covM W x (vQ m)), hYx]
    linarith
  have hcod : IsLeviCivitaCodazzi I h :=
    isLeviCivitaCodazzi_scalarSFF I J hn finrank_euclideanSpace_fin hf (by norm_num)
      (fun z a b c => by rw [euclideanAmbientMetric_curvatureTensor_eq_zero, zero_smul])
      hν_sec_sm hν_nor hν_unit
  have hTvec_expand : covM Z x (vQ m) - S_DY =
      ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k • vQ k := by
    rw [← vQ.sum_repr' (covM Z x (vQ m) - S_DY)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [real_inner_comm, hTvec_inner (vQ k), hcod x (vQ m) (vQ k) (vQ m)]
    -- Expand `covM.derivBilinearTensor h.toFun x (vQ m) (vQ m) (vQ k) = rotTensor3 Q (hT.deriv1 x) m m k`!
    simp only [vQ, rotateBasis_apply, rotTensor3, hT, SmoothBilinSection.toSmoothSymTensor]
    have hlin3 : ∀ (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (c₁ c₂ c₃ : Fin n → ℝ) (e : Fin n → TangentSpace I x),
        T (∑ p, c₁ p • e p) (∑ q, c₂ q • e q) (∑ r, c₃ r • e r) =
          ∑ p, ∑ q, ∑ r, c₁ p * c₂ q * c₃ r * T (e p) (e q) (e r) := by
      intro T c₁ c₂ c₃ e
      have h1 : T (∑ p, c₁ p • e p) = ∑ p, c₁ p • T (e p) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun p _ => map_smul T _ _
      rw [h1, hs_clm_sum_apply, hs_clm_sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hs_clm_smul_apply, hs_clm_smul_apply, smul_eq_mul, hs_bilin_sum_sum (T (e p)) c₂ c₃ e e,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    exact hlin3 (covM.derivBilinearTensor h.toFun x) (fun p => Q p m) (fun q => Q q m)
      (fun r => Q r k) (fun p => tangentBasisAt I hn x p)
  -- Assemble the full Hessian!
  rw [hYx] at hhess
  rw [hhess, hinner_eq, hcomp_mv, inner_mgradient, hψ_mv,
    euclidean_weingarten I hn hf hν_sm hν_nor hν_unit x (covM Y x (vQ m)),
    ← euclidean_pullback_eq_mvfderiv I f hpfZ_md (vQ m),
    pullback_pushforwardVec_eq_add_secondFundForm gN.leviCivitaConnection gM gN f hf hZ_md (vQ m),
    inducedConn_eq_leviCivitaConnection I J hf hZ_md (vQ m)]
  let w1 : E_amb := mfderiv I J f x (covM Z x (vQ m))
  let w2 : E_amb := secondFundForm gN.leviCivitaConnection gM gN f x (vQ m) (Z x)
  let w3 : E_amb := mfderiv I J f x S_DY
  let dfk : Fin n → E_amb := fun k => mfderiv I J f x (vQ k)
  change ⟪w1 + w2, a⟫_ℝ - ⟪w3, a⟫_ℝ =
    (∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * ⟪dfk k, a⟫_ℝ) - (lam m) ^ 2 * ⟪ν x, a⟫_ℝ
  have h13 : ⟪w1, a⟫_ℝ - ⟪w3, a⟫_ℝ =
      ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * ⟪dfk k, a⟫_ℝ := by
    have hsub : w1 - w3 = ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k • dfk k := by
      have hlin : w1 - w3 = (mfderiv I J f x (covM Z x (vQ m) - S_DY) : E_amb) :=
        (map_sub (mfderiv I J f x) (covM Z x (vQ m)) S_DY).symm
      have hsum : (mfderiv I J f x (∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k • vQ k) : E_amb) =
          ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k • dfk k := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul (mfderiv I J f x) _ _
      exact hlin.trans ((congrArg (fun v => (mfderiv I J f x v : E_amb)) hTvec_expand).trans hsum)
    rw [← inner_sub_left, hsub, sum_inner]
    refine Finset.sum_congr rfl fun k _ => real_inner_smul_left (dfk k) a _
  have hw2 : ⟪w2, a⟫_ℝ = -(lam m) ^ 2 * ⟪ν x, a⟫_ℝ := by
    have hsff : w2 = -(1 * h.toFun x (vQ m) (Z x)) • ν x :=
      secondFundForm_eq_neg_smul_unitNormal I J hn finrank_euclideanSpace_fin hf (by norm_num)
        hν_sec_sm hν_nor hν_unit x (vQ m) (Z x)
    have h2 : h.toFun x (vQ m) (Z x) = (lam m) ^ 2 := by
      rw [hZx, map_smul, smul_eq_mul]
      have hmm : h.toFun x (vQ m) (vQ m) = lam m := by
        have h1' : h.toFun x (vQ m) (vQ m) = rotMat Q (hT.val x) m m := by
          dsimp only [vQ, hT, SmoothBilinSection.toSmoothSymTensor]
          rw [rotateBasis_apply, rotMat_apply]
          simpa only [Matrix.of_apply] using
            hs_bilin_sum_sum (h.toFun x) (fun p => Q p m) (fun q => Q q m)
              (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
        rw [h1', hdiag, Matrix.diagonal_apply_eq]
      rw [hmm, sq]
    rw [hsff, h2, one_mul, real_inner_smul_left]
  rw [inner_add_left]
  linarith

/-- **Principal-direction support-function derivative**:
`mvfderiv I (fun y => ⟪f y, ν y⟫) x e_m = lam m * ⟪f x, mfderiv f x e_m⟫`. -/
theorem euclidean_support_mvfderiv_principal {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    {x : M} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hQ : Qᵀ * Q = 1)
    (hdiag : rotMat Q (((scalarSFFSection I 𝓘(ℝ, _) hf
      (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
      Matrix.diagonal lam)
    (m : Fin n) :
    mvfderiv I (fun y => ⟪f y, ν y⟫_ℝ) x (rotateBasis (tangentBasisAt I hn x) Q hQ m) =
      lam m * ⟪f x, mfderiv I 𝓘(ℝ, _) f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)⟫_ℝ := by
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  have hf_md : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  have hν_md : MDifferentiableAt I J ν x := hν_sm.mdifferentiable (by simp) x
  let gN := euclideanAmbientMetric n
  have hprod := mvfderiv_gN_pullback_eq
    gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible f
    (V := fun y => (f y : ((f : M → E_amb) *ᵖ (TangentSpace J)) y))
    (W := fun y => (ν y : ((f : M → E_amb) *ᵖ (TangentSpace J)) y))
    ((mdifferentiableAt_euclidean_pullback_iff I f).mpr hf_md)
    ((mdifferentiableAt_euclidean_pullback_iff I f).mpr hν_md) (vQ m)
  change mvfderiv I (fun y => gN (f y) (f y) (ν y)) x (vQ m) = _
  rw [hprod]
  change ⟪(((gN.leviCivitaConnection.pullback I f)
      (fun y => (f y : ((f : M → E_amb) *ᵖ (TangentSpace J)) y)) x (vQ m) : E_amb)), ν x⟫_ℝ +
    ⟪f x, (((gN.leviCivitaConnection.pullback I f)
      (fun y => (ν y : ((f : M → E_amb) *ᵖ (TangentSpace J)) y)) x (vQ m) : E_amb))⟫_ℝ = _
  rw [euclidean_pullback_eq_mvfderiv I f hf_md (vQ m),
    euclidean_pullback_eq_mvfderiv I f hν_md (vQ m)]
  let dfm : E_amb := mvfderiv I f x (vQ m)
  have h0 : ⟪dfm, ν x⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hν_nor x (vQ m)
  change ⟪dfm, ν x⟫_ℝ + ⟪f x, mvfderiv I ν x (vQ m)⟫_ℝ = _
  rw [h0, zero_add,
    euclidean_weingarten_principal I hn hf hν_sm hν_nor hν_unit hQ hdiag m]
  let dfm2 : E_amb := mfderiv I J f x (vQ m)
  change ⟪f x, lam m • dfm2⟫_ℝ = lam m * ⟪f x, dfm2⟫_ℝ
  exact real_inner_smul_right (f x) dfm2 (lam m)

/-- **Principal-direction support-function Hessian**: for `s(y) = ⟪f y, ν y⟫`,
`Hess s(e_m, e_m) = (∑ k, rotTensor3 Q (hT.deriv1 x) m m k * ⟪f x, df(e_k)⟫) + lam m - (lam m)^2 * s x`. -/
theorem euclidean_support_hessian_principal {n : ℕ} (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    {x : M} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hQ : Qᵀ * Q = 1)
    (hdiag : rotMat Q (((scalarSFFSection I 𝓘(ℝ, _) hf
      (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
      Matrix.diagonal lam)
    (m : Fin n) :
    hessian I (fun y => ⟪f y, ν y⟫_ℝ) x
        (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m) =
      (∑ k : Fin n,
        rotTensor3 Q (((scalarSFFSection I 𝓘(ℝ, _) hf
          (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).deriv1 x)
          m m k *
          ⟪f x, mfderiv I 𝓘(ℝ, _) f x (rotateBasis (tangentBasisAt I hn x) Q hQ k)⟫_ℝ) +
        lam m - (lam m) ^ 2 * ⟪f x, ν x⟫_ℝ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  let h := scalarSFFSection I J hf (contMDiff_pullback_section_of_euclidean I f hν_sm)
  let hT := h.toSmoothSymTensor I hn
  let φ : Fin (n + 1) → M → ℝ := fun j y => ⟪f y, b j⟫_ℝ
  let ψ : Fin (n + 1) → M → ℝ := fun j y => ⟪ν y, b j⟫_ℝ
  have hφ_sm : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (φ j) := fun j =>
    ((innerSL ℝ).flip (b j)).contDiff.contMDiff.comp f.contMDiff
  have hψ_sm : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (ψ j) := fun j =>
    ((innerSL ℝ).flip (b j)).contDiff.contMDiff.comp hν_sm
  have hφ_mv : ∀ j (w : TangentSpace I x), mvfderiv I (φ j) x w = ⟪mfderiv I J f x w, b j⟫_ℝ :=
    fun j w => mvfderiv_clm_comp I ((innerSL ℝ).flip (b j))
      (f.contMDiff.mdifferentiable (by simp) x) w
  have hψ_mv : ∀ j (w : TangentSpace I x), mvfderiv I (ψ j) x w = ⟪mvfderiv I ν x w, b j⟫_ℝ :=
    fun j w => mvfderiv_clm_comp I ((innerSL ℝ).flip (b j))
      (hν_sm.mdifferentiable (by simp) x) w
  have hs_eq : (fun y => ⟪f y, ν y⟫_ℝ) = fun y => ∑ j : Fin (n + 1), φ j y * ψ j y := by
    funext y
    rw [← b.sum_inner_mul_inner (f y) (ν y)]
    refine Finset.sum_congr rfl fun j _ => by simp only [φ, ψ, real_inner_comm]
  have hhess_sum : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → M → ℝ),
      (∀ j ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (F j) x) →
      hessian I (fun y => ∑ j ∈ s, F j y) x (vQ m) (vQ m) =
        ∑ j ∈ s, hessian I (F j) x (vQ m) (vQ m) := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
      have h0 : mgradient I (fun _ : M => (0 : ℝ)) = 0 := by
        funext y; exact ext_inner_right ℝ fun w => by simp
      rw [h0, (leviCivitaConnection I M).zero]; simp
    | @insert a s ha ih =>
      have hF_a := hF a (Finset.mem_insert_self a s)
      have hF_s : ContMDiffAt I 𝓘(ℝ) 2 (fun y => ∑ j ∈ s, F j y) x :=
        ContMDiffAt.sum fun j hj => hF j (Finset.mem_insert_of_mem hj)
      have hfun : (fun y => ∑ j ∈ insert a s, F j y) =
          fun y => F a y + ∑ j ∈ s, F j y := funext fun y => Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]
      exact TauCeti.Manifold.hessian_add_at I hF_a hF_s (vQ m) (vQ m)
  have hmm : h.toFun x (vQ m) (vQ m) = lam m := by
    have h1 : h.toFun x (vQ m) (vQ m) = rotMat Q (hT.val x) m m := by
      dsimp only [vQ, hT, SmoothBilinSection.toSmoothSymTensor]
      rw [rotateBasis_apply, rotMat_apply]
      simpa only [Matrix.of_apply] using
        hs_bilin_sum_sum (h.toFun x) (fun p => Q p m) (fun q => Q q m)
          (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
  rw [hs_eq, hhess_sum Finset.univ (fun j y => φ j y * ψ j y) fun j _ =>
    ((hφ_sm j x).of_le (by simp)).mul ((hψ_sm j x).of_le (by simp))]
  let dfk : Fin n → E_amb := fun k => mfderiv I J f x (vQ k)
  have hterm : ∀ j : Fin (n + 1),
      hessian I (fun y => φ j y * ψ j y) x (vQ m) (vQ m) =
        (∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k *
          (⟪f x, b j⟫_ℝ * ⟪dfk k, b j⟫_ℝ)) -
        (lam m) ^ 2 * (⟪f x, b j⟫_ℝ * ⟪ν x, b j⟫_ℝ) +
        2 * lam m * (⟪dfk m, b j⟫_ℝ * ⟪dfk m, b j⟫_ℝ) -
        lam m * (⟪ν x, b j⟫_ℝ * ⟪ν x, b j⟫_ℝ) := fun j => by
    rw [hessian_mul I ((hφ_sm j x).of_le (by simp)) ((hψ_sm j x).of_le (by simp)) (vQ m) (vQ m),
      hφ_mv j (vQ m), hψ_mv j (vQ m),
      euclidean_weingarten_principal I hn hf hν_sm hν_nor hν_unit hQ hdiag m,
      euclidean_coord_hessian I hn hf hν_sm hν_nor hν_unit (b j) x (vQ m) (vQ m),
      euclidean_gaussMap_coord_hessian I hn hf hν_sm hν_nor hν_unit hQ hdiag (b j) m]
    change ⟪f x, b j⟫_ℝ * ((∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * ⟪dfk k, b j⟫_ℝ) -
        (lam m) ^ 2 * ⟪ν x, b j⟫_ℝ) +
      ⟪dfk m, b j⟫_ℝ * ⟪lam m • dfk m, b j⟫_ℝ +
      ⟪lam m • dfk m, b j⟫_ℝ * ⟪dfk m, b j⟫_ℝ +
      ⟪ν x, b j⟫_ℝ * (-h.toFun x (vQ m) (vQ m) * ⟪ν x, b j⟫_ℝ) = _
    rw [real_inner_smul_left, hmm, mul_sub, Finset.mul_sum]
    have hmul : ∑ k : Fin n, ⟪f x, b j⟫_ℝ *
        (rotTensor3 Q (hT.deriv1 x) m m k * ⟪dfk k, b j⟫_ℝ) =
      ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k *
        (⟪f x, b j⟫_ℝ * ⟪dfk k, b j⟫_ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    ring
  simp_rw [hterm]
  have hparseval : ∀ u₁ u₂ : E_amb,
      ∑ j : Fin (n + 1), ⟪u₁, b j⟫_ℝ * ⟪u₂, b j⟫_ℝ = ⟪u₁, u₂⟫_ℝ := fun u₁ u₂ => by
    rw [← b.sum_inner_mul_inner u₁ u₂]
    refine Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (b j) u₂]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hparseval (f x) (ν x), hparseval (dfk m) (dfk m), hparseval (ν x) (ν x), hν_unit x]
  have hdf_unit : ⟪dfk m, dfk m⟫_ℝ = 1 := by
    have h1 : ⟪dfk m, dfk m⟫_ℝ = ⟪vQ m, vQ m⟫_ℝ := euclidean_hf_inner I hf x (vQ m) (vQ m)
    rw [h1, orthonormal_iff_ite.mp vQ.orthonormal m m]; simp
  rw [hdf_unit, Finset.sum_comm]
  have hsum1 : ∑ k : Fin n, ∑ j : Fin (n + 1),
      rotTensor3 Q (hT.deriv1 x) m m k * (⟪f x, b j⟫_ℝ * ⟪dfk k, b j⟫_ℝ) =
    ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * ⟪f x, dfk k⟫_ℝ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hparseval (f x) (dfk k)]
  rw [hsum1]; ring

/-!
#### Ambient Convexity and 1D Geodesic Chain-Rule Helpers (Proving `[BIS6, p. 15]`)
-/

/-- If `g : E → ℝ` is `C^2` at `y` and `ConvexOn ℝ U g` on an open neighborhood `U` of `y`,
then its second directional derivative along any vector `u : E` is nonnegative at `y`. -/
theorem second_dir_deriv_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℝ} {y : E} (hUo : IsOpen U) (hy : y ∈ U)
    (hconv : ConvexOn ℝ U g) (hg_sm : ContDiffAt ℝ 2 g y) (u : E) :
    0 ≤ deriv (deriv (fun t : ℝ => g (y + t • u))) 0 := by
  let φ : ℝ → ℝ := fun t => g (y + t • u)
  have hline : ContDiff ℝ 2 (fun t : ℝ => y + t • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_sm : ContDiffAt ℝ 2 φ 0 :=
    (show ContDiffAt ℝ 2 g (y + (0 : ℝ) • u) by simpa only [zero_smul, add_zero] using hg_sm).comp
      (0 : ℝ) hline.contDiffAt
  have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ t := hφ_sm.eventually (by norm_num)
  have hline_cont : Continuous (fun t : ℝ => y + t • u) := hline.continuous
  have hU_nhds : (fun t : ℝ => y + t • u) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hUo.preimage hline_cont).mem_nhds (by simpa using hy)
  have hboth : {t : ℝ | y + t • u ∈ U ∧ ContDiffAt ℝ 2 φ t} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hU_nhds hφ_ev
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hboth
  have hsub_Ioo : Set.Ioo (-δ) δ ⊆ Metric.ball (0 : ℝ) δ := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
  have hφ_conv : ConvexOn ℝ (Set.Ioo (-δ) δ) φ := by
    refine ⟨convex_Ioo (-δ) δ, fun s hs t ht a b ha hb hab => ?_⟩
    have hys : y + s • u ∈ U := (hδ_ball (hsub_Ioo hs)).1
    have hyt : y + t • u ∈ U := (hδ_ball (hsub_Ioo ht)).1
    have hlin : y + (a * s + b * t) • u = a • (y + s • u) + b • (y + t • u) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      calc y + ((a * s) • u + (b * t) • u)
          = (1 : ℝ) • y + ((a * s) • u + (b * t) • u) := by rw [one_smul]
        _ = (a + b) • y + ((a * s) • u + (b * t) • u) := by rw [hab]
        _ = a • y + (a * s) • u + (b • y + (b * t) • u) := by rw [add_smul]; abel
    simpa [φ, hlin, smul_eq_mul] using hconv.2 hys hyt ha hb hab
  have hφ_diff : ∀ t ∈ Set.Ioo (-δ) δ, DifferentiableAt ℝ φ t := fun t ht =>
    (hδ_ball (hsub_Ioo ht)).2.differentiableAt (by norm_num)
  have hmono : MonotoneOn (deriv φ) (Set.Ioo (-δ) δ) := hφ_conv.monotoneOn_deriv hφ_diff
  have hd_diff : DifferentiableAt ℝ (deriv φ) 0 := hs_deriv_diff_of_contDiffAt2 hφ_sm
  have hslope_tend : Filter.Tendsto (fun t : ℝ => (deriv φ t - deriv φ 0) / (t - 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (deriv φ) 0)) := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hd_diff.hasDerivAt
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun t ht => ne_of_gt ht
    exact (ht.mono_left hsub).congr (fun t => by simp [slope_def_field])
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (deriv φ t - deriv φ 0) / (t - 0) := by
    have hmem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hmem] with t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
    have hle : deriv φ 0 ≤ deriv φ t := hmono h0_mem ht_mem (le_of_lt ht.1)
    exact div_nonneg (sub_nonneg.mpr hle) (by linarith [ht.1])
  exact ge_of_tendsto hslope_tend hslope_nn

/-- 1D second-derivative chain rule for `G ∘ c` at `t = 0`:
`(G ∘ c)''(0) = fderiv ℝ (fderiv ℝ G) (c 0) (c'(0)) (c'(0)) + fderiv ℝ G (c 0) (c''(0))`. -/
private lemma deriv2_comp_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F → ℝ} {c : ℝ → F} (hG : ContDiffAt ℝ 2 G (c 0)) (hc : ContDiffAt ℝ 2 c 0) :
    deriv (deriv (G ∘ c)) 0 =
      fderiv ℝ (fderiv ℝ G) (c 0) (deriv c 0) (deriv c 0) +
        fderiv ℝ G (c 0) (deriv (deriv c) 0) := by
  have hG_ev : ∀ᶠ p in 𝓝 (c 0), ContDiffAt ℝ 2 G p := hG.eventually (by norm_num)
  have hc_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 c t := hc.eventually (by norm_num)
  have hderiv_ev : deriv (G ∘ c) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ G (c t) (deriv c t) := by
    filter_upwards [hc.continuousAt.tendsto.eventually hG_ev, hc_ev] with t hGt hct
    have h1 := (hGt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hct.differentiableAt (by norm_num)).hasDerivAt
    exact h1.deriv
  have hfdG_diff : DifferentiableAt ℝ (fderiv ℝ G) (c 0) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdc_diff : DifferentiableAt ℝ (deriv c) 0 := hs_deriv_diff_of_contDiffAt2 hc
  have h1 : HasDerivAt (fun t => fderiv ℝ G (c t))
      (fderiv ℝ (fderiv ℝ G) (c 0) (deriv c 0)) 0 :=
    hfdG_diff.hasFDerivAt.comp_hasDerivAt 0 (hc.differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 := hdc_diff.hasDerivAt
  have hprod : HasDerivAt (fun t => fderiv ℝ G (c t) (deriv c t))
      (fderiv ℝ G (c 0) (deriv (deriv c) 0) +
        fderiv ℝ (fderiv ℝ G) (c 0) (deriv c 0) (deriv c 0)) 0 := by
    have h := h1.clm_apply h2
    rw [add_comm] at h
    exact h
  rw [hderiv_ev.deriv_eq, hprod.deriv, add_comm]

/-- For a straight line `t ↦ (p₀ + t • w, r₀, ξ₀)`, the second derivative of `G` at `0` equals
`fderiv ℝ (fderiv ℝ G) (p₀, r₀, ξ₀) (w, 0, 0) (w, 0, 0)`. -/
private lemma deriv2_comp_first_slot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ × E → ℝ} {p₀ ξ₀ w : E} {r₀ : ℝ}
    (hG : ContDiffAt ℝ 2 G (p₀, r₀, ξ₀)) :
    deriv (deriv (fun t : ℝ => G (p₀ + t • w, r₀, ξ₀))) 0 =
      fderiv ℝ (fderiv ℝ G) (p₀, r₀, ξ₀) (w, 0, 0) (w, 0, 0) := by
  let c : ℝ → E × ℝ × E := fun t => (p₀ + t • w, r₀, ξ₀)
  have hc0 : c 0 = (p₀, r₀, ξ₀) := by simp [c]
  have hc_sm : ContDiff ℝ 2 c :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
      (contDiff_const.prodMk contDiff_const)
  have hdc : ∀ t : ℝ, HasDerivAt c (w, (0 : ℝ), (0 : E)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => p₀ + s • w) w t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add p₀
    exact h1.prodMk ((hasDerivAt_const t r₀).prodMk (hasDerivAt_const t ξ₀))
  have hdc_eq : deriv c = fun _ => (w, (0 : ℝ), (0 : E)) := funext fun t => (hdc t).deriv
  have hdc0 : deriv c 0 = (w, (0 : ℝ), (0 : E)) := by rw [hdc_eq]
  have hd2c0 : deriv (deriv c) 0 = 0 := by rw [hdc_eq, deriv_const]
  have h := deriv2_comp_curve (by simpa [hc0] using hG) hc_sm.contDiffAt
  change deriv (deriv (G ∘ c)) 0 = _
  rw [h, hc0, hdc0, hd2c0, map_zero, add_zero]

/-- **Bryan–Ivaki–Scheuer Theorem 2.5 in Euclidean space `ℝ^{n+1}` (ZERO postulated `[BIS6, p. 15]`)**:
Let `f : M^n ↪ ℝ^{n+1}` be a connected smooth locally convex `Γ`-admissible hypersurface with
smooth unit normal `ν`, support function `s(x) = ⟪f x, ν x⟫`, and second fundamental form
`h := scalarSFFSection`. Suppose `Ψ(h) = F_amb(f x, s x, ν x)` where `F_amb` is smooth and
positive on an open domain `Ω ⊆ ℝ^{n+1} × ℝ × ℝ^{n+1}` containing `(f x, s x, ν x)` for all `x`,
and for every `x`, `y ↦ (F_amb (y, s x, ν x))⁻¹` is locally convex at `f x`.
Then **`h` has constant rank on `M`**! -/
theorem theorem_2_5_euclidean_hypersurface [ConnectedSpace M] {n : ℕ}
    (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (hpsd : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun x v v)
    (hadm : ∀ x : M,
      sortedEig (((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val_symm x) ∈
        Γ.carrier)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω)
    (F_amb : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF_sm : ContDiffOn ℝ ∞ F_amb Ω)
    (hF_mem : ∀ x : M, (f x, ⟪f x, ν x⟫_ℝ, ν x) ∈ Ω)
    (hF_pos : ∀ x : M, 0 < F_amb (f x, ⟪f x, ν x⟫_ℝ, ν x))
    (hF_conv : ∀ x : M, ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsOpen U ∧ f x ∈ U ∧ ConvexOn ℝ U (fun y => (F_amb (y, ⟪f x, ν x⟫_ℝ, ν x))⁻¹))
    (hpde : ∀ x : M,
      Ψ.val (((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
        F_amb (f x, ⟪f x, ν x⟫_ℝ, ν x)) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun y).toLinearMap) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let J := 𝓘(ℝ, E_amb)
  let F_sp := E_amb × ℝ × E_amb
  let s : M → ℝ := fun y => ⟪f y, ν y⟫_ℝ
  let Φ : M → F_sp := fun y => (f y, s y, ν y)
  let G : F_sp → ℝ := fun p => (F_amb p)⁻¹
  let f_M : M → ℝ := fun y => F_amb (Φ y)
  have hs_sm : ContMDiff I 𝓘(ℝ) ∞ s :=
    ((innerSL ℝ).isBoundedBilinearMap.contDiff.contMDiff).comp
      (f.contMDiff.prodMk_space hν_sm)
  have hΦ_sm : ContMDiff I 𝓘(ℝ, F_sp) ∞ Φ :=
    f.contMDiff.prodMk_space (hs_sm.prodMk_space hν_sm)
  have hF_at : ∀ x : M, ContDiffAt ℝ ∞ F_amb (Φ x) := fun x =>
    hF_sm.contDiffAt (hΩ_open.mem_nhds (hF_mem x))
  have hG_at : ∀ x : M, ContDiffAt ℝ ∞ G (Φ x) := fun x =>
    (hF_at x).inv (ne_of_gt (hF_pos x))
  have hfM_sm : ContMDiff I 𝓘(ℝ) ∞ f_M := fun x =>
    (hF_at x).contMDiffAt.comp x (hΦ_sm x)
  have hinv_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => (f_M y)⁻¹) := fun x =>
    (hG_at x).contMDiffAt.comp x (hΦ_sm x)
  let ν_sec : Π y : M, ((f : M → E_amb) *ᵖ (TangentSpace J)) y := fun y => ν y
  have hν_sec_sm := contMDiff_pullback_section_of_euclidean I f hν_sm
  let h := scalarSFFSection I J hf hν_sec_sm
  let hT := h.toSmoothSymTensor I hn
  refine theorem_2_5_spaceform_hypersurface_riemannian I J hn finrank_euclideanSpace_fin hf
    (σ := 1) (τ_N := 0) (by norm_num)
    (fun z a b c => by rw [euclideanAmbientMetric_curvatureTensor_eq_zero]; simp)
    hν_sec_sm hν_nor hν_unit Ψ hpsd hadm f_M hfM_sm hF_pos hpde ?_
  -- Prove `[BIS6, p. 15]` locally around every `x₀ : M`!
  intro x₀
  -- Local bounds on `f_M`, `‖f x‖`, `|s x|`, `‖fderiv G (Φ x)‖`, `‖fderiv (fderiv G) (Φ x)‖`, `∑ lam^2`!
  have hG2_at : ContDiffAt ℝ 2 G (Φ x₀) := (hG_at x₀).of_le (by simp)
  have hDG_cont : ContinuousAt (fun y => ‖fderiv ℝ G (Φ y)‖) x₀ :=
    ((hG2_at.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
      (hΦ_sm.continuous.continuousAt)).norm
  have hD2G_cont : ContinuousAt (fun y => ‖fderiv ℝ (fderiv ℝ G) (Φ y)‖) x₀ :=
    (((hG2_at.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.comp (hΦ_sm.continuous.continuousAt)).norm
  have hfM_cont : ContinuousAt f_M x₀ := hfM_sm.continuous.continuousAt
  have hfnorm_cont : ContinuousAt (fun y => ‖f y‖) x₀ := f.contMDiff.continuous.continuousAt.norm
  have hs_cont : ContinuousAt (fun y => |s y|) x₀ := hs_sm.continuous.continuousAt.abs
  -- Local bound on Frobenius norm of `h` (hence `lam m ≤ M_h`)
  obtain ⟨Uh, hUho, hx₀h, Qx, hQx_orth, hQx_cont⟩ := hT.local_frame_cont x₀
  have hfrob_cont : ContinuousAt (fun y => ∑ a : Fin n, ∑ b : Fin n,
      (rotMat (Qx y) (hT.val y) a b) ^ 2) x₀ := by
    refine ContinuousOn.continuousAt ?_ (hUho.mem_nhds hx₀h)
    refine hs_continuousOn_sum _ _ fun a _ => hs_continuousOn_sum _ _ fun b _ => ?_
    exact ((continuous_apply b).comp (continuous_apply a)).comp_continuousOn hQx_cont |>.pow 2
  let Bf : ℝ := f_M x₀ + 1
  let Bnorm : ℝ := ‖f x₀‖ + 1
  let Bs : ℝ := |s x₀| + 1
  let BG1 : ℝ := ‖fderiv ℝ G (Φ x₀)‖ + 1
  let BG2 : ℝ := ‖fderiv ℝ (fderiv ℝ G) (Φ x₀)‖ + 1
  let Fh0 : ℝ := ∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x₀) (hT.val x₀) a b) ^ 2
  let Mh : ℝ := Real.sqrt (Fh0 + 1) + 1
  have hBf_nn : 0 ≤ Bf := by have := hF_pos x₀; linarith
  have hBnorm_nn : 0 ≤ Bnorm := by positivity
  have hBs_nn : 0 ≤ Bs := by positivity
  have hBG1_nn : 0 ≤ BG1 := by positivity
  have hBG2_nn : 0 ≤ BG2 := by positivity
  have hMh_nn : 0 ≤ Mh := by positivity
  have hnhds : ∀ᶠ x in 𝓝 x₀,
      x ∈ Uh ∧ f_M x ≤ Bf ∧ ‖f x‖ ≤ Bnorm ∧ |s x| ≤ Bs ∧
        ‖fderiv ℝ G (Φ x)‖ ≤ BG1 ∧ ‖fderiv ℝ (fderiv ℝ G) (Φ x)‖ ≤ BG2 ∧
        (∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2) ≤ Fh0 + 1 := by
    filter_upwards [hUho.mem_nhds hx₀h,
      hfM_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one (f_M x₀))),
      hfnorm_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one ‖f x₀‖)),
      hs_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one |s x₀|)),
      hDG_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one ‖fderiv ℝ G (Φ x₀)‖)),
      hD2G_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one ‖fderiv ℝ (fderiv ℝ G) (Φ x₀)‖)),
      hfrob_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one Fh0))]
      with x hxUh h1 h2 h3 h4 h5 h6
    exact ⟨hxUh, le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4, le_of_lt h5, le_of_lt h6⟩
  obtain ⟨U, hU_sub, hUo, hx₀U⟩ := mem_nhds_iff.mp hnhds
  let K_w : ℝ := max Bnorm 1
  have hKw_nn : 0 ≤ K_w := by positivity
  let c_lam : ℝ := Bf ^ 2 * (BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh))
  let c_grad : ℝ := Bf ^ 2 * (BG1 * max Bnorm 1)
  let c₁ : ℝ := max c_lam c_grad
  have hc₁_nn : 0 ≤ c₁ := by
    have : 0 ≤ c_grad := by positivity
    exact le_trans this (le_max_right _ _)
  refine ⟨U, hUo, hx₀U, c₁, hc₁_nn, ?_⟩
  intro x hxU Q lam hQ hQ' hdiag m
  obtain ⟨hxUh, hfM_le, hfnorm_le, hs_le, hDG_le, hD2G_le, hfrob_le⟩ := hU_sub hxU
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i :=
    posSemidef_diag_nonneg ((h.posSemidef_val_iff I hn x).mp (hpsd x)) hdiag
  -- Bound `lam m ≤ Mh`.
  have hlam_le : lam m ≤ Mh := by
    have hfrob_eq : ∑ i : Fin n, (lam i) ^ 2 =
        ∑ a : Fin n, ∑ b : Fin n, (rotMat (Qx x) (hT.val x) a b) ^ 2 := by
      have hfrob_orth : ∀ (A P : Matrix (Fin n) (Fin n) ℝ),
          A.IsHermitian → Pᵀ * P = 1 → P * Pᵀ = 1 →
          ∑ a : Fin n, ∑ b : Fin n, (rotMat P A a b) ^ 2 = Matrix.trace (A * A) := by
        intro A P hA hP hP'
        have hsymA : Aᵀ = A := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
        have hsymR : (rotMat P A)ᵀ = rotMat P A := by
          simp [rotMat, Matrix.transpose_mul, hsymA, Matrix.mul_assoc]
        have hsq : ∑ a : Fin n, ∑ b : Fin n, (rotMat P A a b) ^ 2 =
            Matrix.trace (rotMat P A * rotMat P A) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hba : rotMat P A b a = rotMat P A a b := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) hsymR
            simpa [Matrix.transpose_apply] using this
          rw [hba, sq]
        rw [hsq]
        have hmul : rotMat P A * rotMat P A = Pᵀ * (A * A) * P := by
          simp only [rotMat]
          calc (Pᵀ * A * P) * (Pᵀ * A * P)
              = Pᵀ * A * (P * Pᵀ) * A * P := by simp only [Matrix.mul_assoc]
            _ = Pᵀ * A * 1 * A * P := by rw [hP']
            _ = Pᵀ * (A * A) * P := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hmul, Matrix.trace_mul_cycle, hP', Matrix.one_mul]
      have h1 := hfrob_orth (hT.val x) Q (hT.val_symm x) hQ hQ'
      have h2 := hfrob_orth (hT.val x) (Qx x) (hT.val_symm x)
        (hQx_orth x hxUh).1 (hQx_orth x hxUh).2
      rw [hdiag] at h1
      have hdiag_sq : ∑ a : Fin n, ∑ b : Fin n, (Matrix.diagonal lam a b) ^ 2 =
          ∑ i : Fin n, (lam i) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h0; exact (h0 (Finset.mem_univ a)).elim
      linarith
    have hsq_le : (lam m) ^ 2 ≤ Fh0 + 1 := by
      calc (lam m) ^ 2 ≤ ∑ i : Fin n, (lam i) ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg (lam i)) (Finset.mem_univ m)
        _ ≤ Fh0 + 1 := by rw [hfrob_eq]; exact hfrob_le
    calc lam m = Real.sqrt ((lam m) ^ 2) := (Real.sqrt_sq (hlam_nn m)).symm
      _ ≤ Real.sqrt (Fh0 + 1) := Real.sqrt_le_sqrt hsq_le
      _ ≤ Mh := by dsimp [Mh]; linarith
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  let em := vQ m
  -- Step 1: Identity `2 f_M⁻¹ (df_M(em))^2 - Hess f_M(em, em) = (f_M x)^2 * Hess (f_M⁻¹)(em, em)`.
  have hhess_inv :
      2 * (f_M x)⁻¹ * (mvfderiv I f_M x em) ^ 2 - hessian I f_M x em em =
        (f_M x) ^ 2 * hessian I (fun y => (f_M y)⁻¹) x em em := by
    have hinv_eq : (fun y => (f_M y)⁻¹) = fun y => (f_M y) ^ (-1 : ℝ) :=
      funext fun y => by rw [Real.rpow_neg_one]
    rw [hinv_eq, hessian_rpow I ((hfM_sm x).of_le (by simp)) (hF_pos x) (-1) em]
    have hpos := hF_pos x
    have hne : f_M x ≠ 0 := ne_of_gt hpos
    have hr1 : (f_M x) ^ ((-1 : ℝ) - 1) = ((f_M x) ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hpos),
        Real.rpow_natCast]
    have hr2 : (f_M x) ^ ((-1 : ℝ) - 2) = ((f_M x) ^ 3)⁻¹ := by
      rw [show (-1 : ℝ) - 2 = -(3 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hpos),
        Real.rpow_natCast]
    rw [hr1, hr2]
    field_simp [hne]
    ring
  -- Step 2: Evaluate `hessian I (f_M⁻¹) x em em` along the geodesic `γ(t) = riemannianExp I M x (t • em)`!
  let γ : ℝ → M := fun t => riemannianExp I M x (t • em)
  let c : ℝ → F_sp := fun t => Φ (γ t)
  have hγ_sm : ContMDiffAt 𝓘(ℝ) I 2 γ 0 :=
    (contMDiffAt_riemannianExp_smul_zero x em).of_le (by simp)
  have hγ0 : γ 0 = x := by simp [γ]
  have hc_sm : ContDiffAt ℝ 2 c 0 := by
    have h := ((hΦ_sm (γ 0)).of_le (by simp)).comp 0 hγ_sm
    exact contMDiffAt_iff_contDiffAt.mp h
  have hG_at_c0 : ContDiffAt ℝ 2 G (c 0) := by
    simpa only [c, hγ0] using (hG_at x).of_le (by simp)
  have hhess_G : hessian I (fun y => (f_M y)⁻¹) x em em =
      fderiv ℝ (fderiv ℝ G) (Φ x) (deriv c 0) (deriv c 0) +
        fderiv ℝ G (Φ x) (deriv (deriv c) 0) := by
    have hgeod := TauCeti.Manifold.deriv_deriv_comp_riemannianExp
      (I := I) (f := fun y => (f_M y)⁻¹) ((hinv_sm x).of_le (by simp)) em
    rw [← hgeod]
    change deriv (deriv (G ∘ c)) 0 = _
    rw [deriv2_comp_curve hG_at_c0 hc_sm]
    simp only [c, hγ0]
  -- Helper: extract 1st and 2nd derivatives of `α ∘ γ : ℝ → E_amb` via inner products against `a : E_amb`.
  have hvec_deriv1 : ∀ (α : M → E_amb), ContMDiff I J ∞ α →
      deriv (fun t => α (γ t)) 0 = mvfderiv I α x em := fun α hα => by
    have hαγ : ContDiffAt ℝ 2 (fun t => α (γ t)) 0 :=
      contMDiffAt_iff_contDiffAt.mp (((hα (γ 0)).of_le (by simp)).comp 0 hγ_sm)
    apply ext_inner_right ℝ
    intro a
    let L_a : E_amb →L[ℝ] ℝ := (innerSL ℝ).flip a
    have hd1 : HasDerivAt (fun t => ⟪α (γ t), a⟫_ℝ) ⟪deriv (fun t => α (γ t)) 0, a⟫_ℝ 0 :=
      L_a.hasFDerivAt.comp_hasDerivAt 0 (hαγ.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : HasDerivAt (fun t => ⟪α (γ t), a⟫_ℝ) (mvfderiv I (fun y => ⟪α y, a⟫_ℝ) x em) 0 :=
      TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul
        ((L_a.contDiff.contMDiff.comp hα).mdifferentiable (by simp) x) em
    have heq := hd1.unique hd2
    rw [heq]
    change mfderiv I 𝓘(ℝ) (L_a ∘ α) x em = _
    rw [mfderiv_comp_apply x L_a.mdifferentiableAt (hα.mdifferentiable (by simp) x) em,
      mfderiv_eq_fderiv, L_a.fderiv]; rfl
  have hvec_deriv2 : ∀ (α : M → E_amb), ContMDiff I J ∞ α →
      ∀ (v₂ : E_amb), (∀ a : E_amb, hessian I (fun y => ⟪α y, a⟫_ℝ) x em em = ⟪v₂, a⟫_ℝ) →
      deriv (deriv (fun t => α (γ t))) 0 = v₂ := fun α hα v₂ hv₂ => by
    have hαγ : ContDiffAt ℝ 2 (fun t => α (γ t)) 0 :=
      contMDiffAt_iff_contDiffAt.mp (((hα (γ 0)).of_le (by simp)).comp 0 hγ_sm)
    apply ext_inner_right ℝ
    intro a
    let L_a : E_amb →L[ℝ] ℝ := (innerSL ℝ).flip a
    have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => ⟪α y, a⟫_ℝ) := L_a.contDiff.contMDiff.comp hα
    have hgeod := TauCeti.Manifold.deriv_deriv_comp_riemannianExp
      (I := I) (f := fun y => ⟪α y, a⟫_ℝ) ((hφ_sm x).of_le (by simp)) em
    have hev : deriv (fun t => ⟪α (γ t), a⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)]
        fun t => ⟪deriv (fun r => α (γ r)) t, a⟫_ℝ := by
      filter_upwards [hαγ.eventually (by norm_num)] with t ht
      exact (L_a.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hd_diff : DifferentiableAt ℝ (deriv (fun r => α (γ r))) 0 :=
      hs_deriv_diff_of_contDiffAt2 hαγ
    have hd2 : HasDerivAt (fun t => ⟪deriv (fun r => α (γ r)) t, a⟫_ℝ)
        ⟪deriv (deriv (fun r => α (γ r))) 0, a⟫_ℝ 0 :=
      L_a.hasFDerivAt.comp_hasDerivAt 0 hd_diff.hasDerivAt
    rw [← hv₂ a, ← hgeod]
    change _ = deriv (deriv (fun t => ⟪α (γ t), a⟫_ℝ)) 0
    rw [hev.deriv_eq, hd2.deriv]
  -- Compute `deriv c 0` and `deriv (deriv c) 0` explicitly!
  let dfk : Fin n → E_amb := fun k => mfderiv I J f x (vQ k)
  let df_m : E_amb := dfk m
  have hdf_m_norm : ‖df_m‖ = 1 := by
    have h1 : ⟪df_m, df_m⟫_ℝ = ⟪em, em⟫_ℝ := euclidean_hf_inner I hf x em em
    have h2 : ⟪em, em⟫_ℝ = 1 := by
      have := orthonormal_iff_ite.mp vQ.orthonormal m m
      simp [em] at this ⊢
    nlinarith [norm_nonneg df_m, real_inner_self_eq_norm_sq df_m]
  have hν_norm : ‖ν x‖ = 1 := by
    nlinarith [norm_nonneg (ν x), real_inner_self_eq_norm_sq (ν x), hν_unit x]
  have hf_d1 : deriv (fun t => f (γ t)) 0 = df_m := hvec_deriv1 f f.contMDiff
  have hν_d1 : deriv (fun t => ν (γ t)) 0 = lam m • df_m := by
    rw [hvec_deriv1 ν hν_sm]
    exact euclidean_weingarten_principal I hn hf hν_sm hν_nor hν_unit hQ hdiag m
  have hs_d1 : deriv (fun t => s (γ t)) 0 = lam m * ⟪f x, df_m⟫_ℝ := by
    have h1 := TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul
      (hs_sm.mdifferentiable (by simp) x) em
    rw [h1.deriv]
    exact euclidean_support_mvfderiv_principal I hn hf hν_sm hν_nor hν_unit hQ hdiag m
  have hmm : h.toFun x em em = lam m := by
    have h1 : h.toFun x em em = rotMat Q (hT.val x) m m := by
      dsimp only [em, vQ, hT, SmoothBilinSection.toSmoothSymTensor]
      rw [rotateBasis_apply, rotMat_apply]
      simpa only [Matrix.of_apply] using
        hs_bilin_sum_sum (h.toFun x) (fun p => Q p m) (fun q => Q q m)
          (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
  have hf_d2 : deriv (deriv (fun t => f (γ t))) 0 = -(lam m) • ν x :=
    hvec_deriv2 f f.contMDiff (-(lam m) • ν x) fun a => by
      rw [euclidean_coord_hessian I hn hf hν_sm hν_nor hν_unit a x em em]
      change -h.toFun x em em * ⟪ν x, a⟫_ℝ = _
      rw [hmm, real_inner_smul_left]
  let gvec_s : ℝ := ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * ⟪f x, dfk k⟫_ℝ
  let gvec_ν : E_amb := ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k • dfk k
  have hν_d2 : deriv (deriv (fun t => ν (γ t))) 0 = gvec_ν - (lam m) ^ 2 • ν x :=
    hvec_deriv2 ν hν_sm (gvec_ν - (lam m) ^ 2 • ν x) fun a => by
      rw [euclidean_gaussMap_coord_hessian I hn hf hν_sm hν_nor hν_unit hQ hdiag a m,
        inner_sub_left, real_inner_smul_left]
      change (∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * ⟪dfk k, a⟫_ℝ) -
          (lam m) ^ 2 * ⟪ν x, a⟫_ℝ =
        ⟪∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k • dfk k, a⟫_ℝ - (lam m) ^ 2 * ⟪ν x, a⟫_ℝ
      rw [sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]
  have hs_d2 : deriv (deriv (fun t => s (γ t))) 0 = gvec_s + lam m - (lam m) ^ 2 * s x := by
    rw [TauCeti.Manifold.deriv_deriv_comp_riemannianExp ((hs_sm x).of_le (by simp)) em]
    exact euclidean_support_hessian_principal I hn hf hν_sm hν_nor hν_unit hQ hdiag m
  -- Combine into product derivatives of `c(t) = (f (γ t), s (γ t), ν (γ t))`!
  have hfγ_sm : ContDiffAt ℝ 2 (fun t => f (γ t)) 0 :=
    contMDiffAt_iff_contDiffAt.mp (((f.contMDiff (γ 0)).of_le (by simp)).comp 0 hγ_sm)
  have hsγ_sm : ContDiffAt ℝ 2 (fun t => s (γ t)) 0 :=
    contMDiffAt_iff_contDiffAt.mp (((hs_sm (γ 0)).of_le (by simp)).comp 0 hγ_sm)
  have hνγ_sm : ContDiffAt ℝ 2 (fun t => ν (γ t)) 0 :=
    contMDiffAt_iff_contDiffAt.mp (((hν_sm (γ 0)).of_le (by simp)).comp 0 hγ_sm)
  have hdc_eq : deriv c 0 = (df_m, lam m * ⟪f x, df_m⟫_ℝ, lam m • df_m) := by
    have hd := ((hfγ_sm.differentiableAt (by norm_num)).hasDerivAt).prodMk
      (((hsγ_sm.differentiableAt (by norm_num)).hasDerivAt).prodMk
        ((hνγ_sm.differentiableAt (by norm_num)).hasDerivAt))
    rw [hd.deriv, hf_d1, hs_d1, hν_d1]
  have hd2c_eq : deriv (deriv c) 0 =
      (-(lam m) • ν x, gvec_s + lam m - (lam m) ^ 2 * s x, gvec_ν - (lam m) ^ 2 • ν x) := by
    have hev : deriv c =ᶠ[𝓝 (0 : ℝ)] fun t =>
        (deriv (fun r => f (γ r)) t, deriv (fun r => s (γ r)) t, deriv (fun r => ν (γ r)) t) := by
      filter_upwards [hfγ_sm.eventually (by norm_num), hsγ_sm.eventually (by norm_num),
        hνγ_sm.eventually (by norm_num)] with t h1 h2 h3
      exact ((h1.differentiableAt (by norm_num)).hasDerivAt.prodMk
        ((h2.differentiableAt (by norm_num)).hasDerivAt.prodMk
          (h3.differentiableAt (by norm_num)).hasDerivAt)).deriv
    have hd_f : DifferentiableAt ℝ (deriv (fun r => f (γ r))) 0 :=
      hs_deriv_diff_of_contDiffAt2 hfγ_sm
    have hd_s : DifferentiableAt ℝ (deriv (fun r => s (γ r))) 0 :=
      hs_deriv_diff_of_contDiffAt2 hsγ_sm
    have hd_ν : DifferentiableAt ℝ (deriv (fun r => ν (γ r))) 0 :=
      hs_deriv_diff_of_contDiffAt2 hνγ_sm
    rw [hev.deriv_eq, (hd_f.hasDerivAt.prodMk (hd_s.hasDerivAt.prodMk hd_ν.hasDerivAt)).deriv,
      hf_d2, hs_d2, hν_d2]
  -- Step 3: Split `deriv c 0 = u₀ + lam m • w₁` and `deriv (deriv c) 0 = lam m • a_lam + a_grad`!
  let u₀ : F_sp := (df_m, 0, 0)
  let w₁ : F_sp := (0, ⟪f x, df_m⟫_ℝ, df_m)
  let a_lam : F_sp := (-ν x, 1 - lam m * s x, -(lam m) • ν x)
  let a_grad : F_sp := (0, gvec_s, gvec_ν)
  have hdc_split : deriv c 0 = u₀ + lam m • w₁ := by
    rw [hdc_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change df_m = df_m + lam m • (0 : E_amb); simp
    · change lam m * ⟪f x, df_m⟫_ℝ = (0 : ℝ) + lam m * ⟪f x, df_m⟫_ℝ; ring
    · change lam m • df_m = (0 : E_amb) + lam m • df_m; simp
  have hd2c_split : deriv (deriv c) 0 = lam m • a_lam + a_grad := by
    rw [hd2c_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -(lam m) • ν x = lam m • (-ν x) + 0
      rw [add_zero, smul_neg, neg_smul]
    · change gvec_s + lam m - (lam m) ^ 2 * s x = lam m * (1 - lam m * s x) + gvec_s
      ring
    · change gvec_ν - (lam m) ^ 2 • ν x = lam m • (-(lam m) • ν x) + gvec_ν
      rw [neg_smul, smul_neg, smul_smul, ← sq, sub_eq_add_neg, add_comm]
  -- Convexity term: `fderiv ℝ (fderiv ℝ G) (Φ x) u₀ u₀ ≥ 0`!
  have hconv_term : 0 ≤ fderiv ℝ (fderiv ℝ G) (Φ x) u₀ u₀ := by
    obtain ⟨U_c, hUc_open, hfx_Uc, hUc_conv⟩ := hF_conv x
    have hG_part_sm : ContDiffAt ℝ 2 (fun y => (F_amb (y, s x, ν x))⁻¹) (f x) :=
      ContDiffAt.comp (g := G) (f := fun y => (y, s x, ν x)) (f x)
        ((hG_at x).of_le (by simp))
        (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have hnn := second_dir_deriv_nonneg_of_convexOn hUc_open hfx_Uc hUc_conv hG_part_sm df_m
    have heq := deriv2_comp_first_slot (G := G) (p₀ := f x) (r₀ := s x) (ξ₀ := ν x) (w := df_m)
      ((hG_at x).of_le (by simp))
    simpa only [G, Φ, s, u₀, heq] using hnn
  -- Norm bounds on `u₀`, `w₁`, `a_lam`, `a_grad`!
  have hu₀_norm : ‖u₀‖ ≤ 1 := by
    dsimp only [u₀]
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only
    rw [hdf_m_norm, norm_zero, norm_zero, max_self, max_eq_left zero_le_one]
  have hinner_f_df : |⟪f x, df_m⟫_ℝ| ≤ Bnorm := by
    calc |⟪f x, df_m⟫_ℝ| ≤ ‖f x‖ * ‖df_m‖ := abs_real_inner_le_norm _ _
      _ = ‖f x‖ := by rw [hdf_m_norm, mul_one]
      _ ≤ Bnorm := hfnorm_le
  have hw₁_norm : ‖w₁‖ ≤ K_w := by
    dsimp only [w₁, K_w]
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only
    rw [norm_zero, Real.norm_eq_abs, hdf_m_norm]
    exact max_le (le_trans zero_le_one (le_max_right _ _))
      (max_le (le_trans hinner_f_df (le_max_left _ _)) (le_max_right _ _))
  have ha_lam_norm : ‖a_lam‖ ≤ 1 + Mh * Bs + Mh := by
    dsimp only [a_lam]
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only
    rw [norm_neg, hν_norm, Real.norm_eq_abs, norm_smul, norm_neg, Real.norm_eq_abs, hν_norm, mul_one]
    have h1 : |1 - lam m * s x| ≤ 1 + Mh * Bs := by
      have hm := mul_le_mul hlam_le hs_le (abs_nonneg _) hMh_nn
      calc |1 - lam m * s x| ≤ |1| + |lam m * s x| := abs_sub _ _
        _ = 1 + |lam m| * |s x| := by rw [abs_one, abs_mul]
        _ = 1 + lam m * |s x| := by rw [abs_of_nonneg (hlam_nn m)]
        _ ≤ 1 + Mh * Bs := by linarith
    have h2 : |lam m| ≤ Mh := by rwa [abs_of_nonneg (hlam_nn m)]
    refine max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
  let gradNorm : ℝ := Real.sqrt (∑ a : Fin n, (rotTensor3 Q (hT.deriv1 x) m m a) ^ 2)
  have hgradNorm_nn : 0 ≤ gradNorm := Real.sqrt_nonneg _
  have hgn_ν : ‖gvec_ν‖ ≤ gradNorm := by
    have hsq : ‖gvec_ν‖ ^ 2 = ∑ k : Fin n, (rotTensor3 Q (hT.deriv1 x) m m k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [gvec_ν]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [real_inner_smul_left, real_inner_smul_right]
        have h1 : ⟪dfk k, dfk k⟫_ℝ = 1 := by
          have ha : ⟪dfk k, dfk k⟫_ℝ = ⟪vQ k, vQ k⟫_ℝ := euclidean_hf_inner I hf x (vQ k) (vQ k)
          rw [ha, orthonormal_iff_ite.mp vQ.orthonormal k k]; simp
        rw [h1]; ring
      · intro j _ hjk
        rw [real_inner_smul_left, real_inner_smul_right]
        have h0 : ⟪dfk k, dfk j⟫_ℝ = 0 := by
          have ha : ⟪dfk k, dfk j⟫_ℝ = ⟪vQ k, vQ j⟫_ℝ := euclidean_hf_inner I hf x (vQ k) (vQ j)
          rw [ha, orthonormal_iff_ite.mp vQ.orthonormal k j]; simp [Ne.symm hjk]
        rw [h0]; ring
      · intro h0; exact (h0 (Finset.mem_univ k)).elim
    rw [← Real.sqrt_sq (norm_nonneg gvec_ν), hsq]
  have hgn_s : |gvec_s| ≤ Bnorm * gradNorm := by
    have hrew : gvec_s = ⟪f x, gvec_ν⟫_ℝ := by
      dsimp only [gvec_s, gvec_ν]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
    rw [hrew]
    calc |⟪f x, gvec_ν⟫_ℝ| ≤ ‖f x‖ * ‖gvec_ν‖ := abs_real_inner_le_norm _ _
      _ ≤ Bnorm * gradNorm := mul_le_mul hfnorm_le hgn_ν (norm_nonneg _) hBnorm_nn
  have ha_grad_norm : ‖a_grad‖ ≤ max Bnorm 1 * gradNorm := by
    dsimp only [a_grad]
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only
    rw [norm_zero, Real.norm_eq_abs]
    refine max_le (mul_nonneg (by positivity) hgradNorm_nn) (max_le ?_ ?_)
    · exact le_trans hgn_s (mul_le_mul_of_nonneg_right (le_max_left _ _) hgradNorm_nn)
    · exact le_trans hgn_ν (by
        calc gradNorm = 1 * gradNorm := (one_mul _).symm
          _ ≤ max Bnorm 1 * gradNorm :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hgradNorm_nn)
  -- Step 4: Expand `fderiv (fderiv G) (Φ x) (u₀ + lam m • w₁) (u₀ + lam m • w₁) + fderiv G (Φ x) (lam m • a_lam + a_grad)`!
  let D2 := fderiv ℝ (fderiv ℝ G) (Φ x)
  let D1 := fderiv ℝ G (Φ x)
  have hD2_symm : D2 u₀ w₁ = D2 w₁ u₀ :=
    (hG_at x).isSymmSndFDerivAt (by simp) |>.eq u₀ w₁
  have hexpand :
      D2 (deriv c 0) (deriv c 0) + D1 (deriv (deriv c) 0) =
      D2 u₀ u₀ + lam m * (2 * D2 u₀ w₁ + lam m * D2 w₁ w₁ + D1 a_lam) + D1 a_grad := by
    rw [hdc_split, hd2c_split, map_add D2, hs_clm_add_apply, map_smul D2, hs_clm_smul_apply,
      map_add, map_add, map_smul, map_smul, map_add D1, map_smul D1,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hD2_symm]
    ring
  have hterm_u0w1 : |D2 u₀ w₁| ≤ BG2 * K_w := by
    calc |D2 u₀ w₁| = ‖D2 u₀ w₁‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D2 u₀‖ * ‖w₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2‖ * ‖u₀‖) * ‖w₁‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (BG2 * 1) * K_w :=
        mul_le_mul (mul_le_mul hD2G_le hu₀_norm (norm_nonneg _) hBG2_nn) hw₁_norm
          (norm_nonneg _) (by positivity)
      _ = BG2 * K_w := by ring
  have hterm_w1w1 : |D2 w₁ w₁| ≤ BG2 * K_w ^ 2 := by
    calc |D2 w₁ w₁| = ‖D2 w₁ w₁‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D2 w₁‖ * ‖w₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2‖ * ‖w₁‖) * ‖w₁‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (BG2 * K_w) * K_w :=
        mul_le_mul (mul_le_mul hD2G_le hw₁_norm (norm_nonneg _) hBG2_nn) hw₁_norm
          (norm_nonneg _) (by positivity)
      _ = BG2 * K_w ^ 2 := by ring
  have hterm_alam : |D1 a_lam| ≤ BG1 * (1 + Mh * Bs + Mh) := by
    calc |D1 a_lam| = ‖D1 a_lam‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D1‖ * ‖a_lam‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ BG1 * (1 + Mh * Bs + Mh) :=
        mul_le_mul hDG_le ha_lam_norm (norm_nonneg _) hBG1_nn
  have hterm_agrad : |D1 a_grad| ≤ BG1 * max Bnorm 1 * gradNorm := by
    calc |D1 a_grad| = ‖D1 a_grad‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D1‖ * ‖a_grad‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ BG1 * (max Bnorm 1 * gradNorm) :=
        mul_le_mul hDG_le ha_grad_norm (norm_nonneg _) hBG1_nn
      _ = BG1 * max Bnorm 1 * gradNorm := by ring
  have hG_lb :
      hessian I (fun y => (f_M y)⁻¹) x em em ≥
        -(BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh)) * lam m -
          (BG1 * max Bnorm 1) * gradNorm := by
    rw [hhess_G]
    change D2 (deriv c 0) (deriv c 0) + D1 (deriv (deriv c) 0) ≥ _
    rw [hexpand]
    have h1 : -(BG2 * K_w) ≤ D2 u₀ w₁ := neg_le_of_abs_le hterm_u0w1
    have h2 : -(BG2 * K_w ^ 2) ≤ D2 w₁ w₁ := neg_le_of_abs_le hterm_w1w1
    have h3 : -(BG1 * (1 + Mh * Bs + Mh)) ≤ D1 a_lam := neg_le_of_abs_le hterm_alam
    have h4 : -(BG1 * max Bnorm 1 * gradNorm) ≤ D1 a_grad := neg_le_of_abs_le hterm_agrad
    have h2' : -(Mh * (BG2 * K_w ^ 2)) ≤ lam m * D2 w₁ w₁ := by
      have ha : -(lam m * (BG2 * K_w ^ 2)) ≤ lam m * D2 w₁ w₁ := by
        have := mul_le_mul_of_nonneg_left h2 (hlam_nn m); linarith
      have hb : lam m * (BG2 * K_w ^ 2) ≤ Mh * (BG2 * K_w ^ 2) :=
        mul_le_mul_of_nonneg_right hlam_le (by positivity)
      linarith
    have hcomb : -(BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh)) ≤
        2 * D2 u₀ w₁ + lam m * D2 w₁ w₁ + D1 a_lam := by linarith
    have hlam_term : -(BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh)) * lam m ≤
        lam m * (2 * D2 u₀ w₁ + lam m * D2 w₁ w₁ + D1 a_lam) := by
      have := mul_le_mul_of_nonneg_right hcomb (hlam_nn m); linarith
    linarith
  -- Step 5: Multiply by `(f_M x)^2 ≤ Bf^2` and finish!
  have hfM_sq_le : (f_M x) ^ 2 ≤ Bf ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (hF_pos x)) hfM_le 2
  have hfM_sq_nn : 0 ≤ (f_M x) ^ 2 := sq_nonneg _
  change _ + 0 * f_M x ≥ _
  rw [zero_mul, add_zero, hhess_inv]
  have hmul_lb := mul_le_mul_of_nonneg_left hG_lb hfM_sq_nn
  have hB1 : (f_M x) ^ 2 * ((BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh)) * lam m) ≤
      c_lam * lam m := by
    have : (f_M x) ^ 2 * ((BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh)) * lam m) ≤
        Bf ^ 2 * ((BG2 * (2 * K_w + Mh * K_w ^ 2) + BG1 * (1 + Mh * Bs + Mh)) * lam m) :=
      mul_le_mul_of_nonneg_right hfM_sq_le (mul_nonneg (by positivity) (hlam_nn m))
    dsimp only [c_lam]; linarith
  have hB2 : (f_M x) ^ 2 * ((BG1 * max Bnorm 1) * gradNorm) ≤ c_grad * gradNorm := by
    have : (f_M x) ^ 2 * ((BG1 * max Bnorm 1) * gradNorm) ≤
        Bf ^ 2 * ((BG1 * max Bnorm 1) * gradNorm) :=
      mul_le_mul_of_nonneg_right hfM_sq_le (mul_nonneg (by positivity) hgradNorm_nn)
    dsimp only [c_grad]; linarith
  have hc1_lam : c_lam * lam m ≤ c₁ * lam m :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hlam_nn m)
  have hc1_grad : c_grad * gradNorm ≤ c₁ * gradNorm :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hgradNorm_nn
  dsimp only [gradNorm] at hmul_lb hB2 hc1_grad
  linarith

/-- Radial projection from `ℝ^{n+1} \ {0}` onto the unit sphere `RoundSphere n`, returning a
fixed basepoint at `0` so it is a total function `ℝ^{n+1} → RoundSphere n`. -/
def radialToSphere {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) : RoundSphere n :=
  if hy : y = 0 then
    ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0⟩
  else
    ⟨‖y‖⁻¹ • y, by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)⟩

/-- `radialToSphere` is `C^∞` at every nonzero point `y ≠ 0` of `ℝ^{n+1}`. -/
theorem contMDiffAt_radialToSphere {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) ∞ (radialToSphere (n := n)) y := by
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let U : TopologicalSpace.Opens E_amb := ⟨{z : E_amb | z ≠ 0}, isOpen_ne⟩
  have hnorm_sm : ContMDiff 𝓘(ℝ, E_amb) 𝓘(ℝ, E_amb) ∞
      (fun z : U => ‖z.1‖⁻¹ • z.1) := by
    intro z
    have hz_ne : z.1 ≠ 0 := z.2
    have h1 : ContDiffAt ℝ ∞ (fun w : E_amb => ‖w‖⁻¹ • w) z.1 :=
      ((contDiffAt_norm ℝ hz_ne).inv (norm_ne_zero_iff.mpr hz_ne)).smul contDiffAt_id
    exact h1.contMDiffAt.comp z (contMDiff_subtypeVal z)
  have hmem : ∀ z : U, ‖z.1‖⁻¹ • z.1 ∈ Metric.sphere (0 : E_amb) 1 := fun z => by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)
  have hcod : ContMDiff 𝓘(ℝ, E_amb) (𝓡 n) ∞
      (Set.codRestrict (fun z : U => ‖z.1‖⁻¹ • z.1) (Metric.sphere (0 : E_amb) 1) hmem) :=
    ContMDiff.codRestrict_sphere hnorm_sm hmem
  have heq : Set.codRestrict (fun z : U => ‖z.1‖⁻¹ • z.1) (Metric.sphere (0 : E_amb) 1) hmem =
      fun z : U => radialToSphere (n := n) z.1 := by
    funext z
    apply Subtype.ext
    have hz : z.1 ≠ 0 := z.2
    simp [Set.codRestrict, radialToSphere, hz]
  rw [heq] at hcod
  exact (contMDiffAt_subtype_iff (U := U) (f := radialToSphere (n := n)) (x := ⟨y, hy⟩)).mp
    (hcod ⟨y, hy⟩)

/-- **Bryan–Ivaki–Scheuer Corollary 2.6 (Curvature Measures Type Equations in `ℝ^{n+1}`)**:
Let `M^n ↪ ℝ^{n+1}` be a compact connected nonempty boundaryless smooth locally convex
`Γ`-admissible hypersurface enclosing the origin (`∀ x, 0 < ⟪f x, ν x⟫`), solving
`Ψ(h) = ⟪f x, ν x⟫^p * ‖f x‖^{-(n+1)/k} * φ(‖f x‖⁻¹ • f x)^{1/k}`
for a smooth positive function `φ : RoundSphere n → ℝ`, `p : ℝ`, and `k ≥ 1`.
If `y ↦ ‖y‖^{(n+1)/k} * φ(‖y‖⁻¹ • y)^{-1/k}` is locally convex on `ℝ^{n+1} \ {0}`, then
**`M` is strictly convex everywhere** (`∀ x v, v ≠ 0 → 0 < h x v v`)!

**Zero postulated bridges**: proves Codazzi, Gauss, `[BIS6, p. 15]`, constant rank, AND
existence of a strictly convex point at a global maximizer of `(1/2) ‖f x‖^2` from first
principles! -/
theorem corollary_2_6_curvature_measures_euclidean [ConnectedSpace M] [CompactSpace M]
    [Nonempty M] {n k : ℕ} (hn : Module.finrank ℝ EM = n) (hk : 1 ≤ k) (p : ℝ)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    (hs_pos : ∀ x : M, 0 < ⟪f x, ν x⟫_ℝ)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (hpsd : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun x v v)
    (hadm : ∀ x : M,
      sortedEig (((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val_symm x) ∈
        Γ.carrier)
    {φ : RoundSphere n → ℝ} (hφ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ z, 0 < φ z)
    (hconv : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 →
      ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen U ∧ y ∈ U ∧
        ConvexOn ℝ U (fun z =>
          ‖z‖ ^ (((n + 1 : ℕ) : ℝ) / (k : ℝ)) *
            (φ (radialToSphere z)) ^ (-(1 : ℝ) / (k : ℝ))))
    (hpde : ∀ x : M,
      Ψ.val (((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
        ⟪f x, ν x⟫_ℝ ^ p * ‖f x‖ ^ (-(((n + 1 : ℕ) : ℝ) / (k : ℝ))) *
          (φ (radialToSphere (f x))) ^ ((1 : ℝ) / (k : ℝ))) :
    ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun x v v := by
  have _ := hk
  let E_amb := EuclideanSpace ℝ (Fin (n + 1))
  let Ω : Set (E_amb × ℝ × E_amb) := {q | q.1 ≠ 0 ∧ 0 < q.2.1}
  have hΩ_open : IsOpen Ω :=
    ((isOpen_ne (x := (0 : E_amb))).preimage continuous_fst).inter
      ((isOpen_Ioi (a := (0 : ℝ))).preimage (continuous_fst.comp continuous_snd))
  let F_amb : E_amb × ℝ × E_amb → ℝ := fun q =>
    q.2.1 ^ p * ‖q.1‖ ^ (-(((n + 1 : ℕ) : ℝ) / (k : ℝ))) *
      (φ (radialToSphere q.1)) ^ ((1 : ℝ) / (k : ℝ))
  have hF_sm : ContDiffOn ℝ ∞ F_amb Ω := by
    intro q hq
    have hq1_ne : q.1 ≠ 0 := hq.1
    have hq2_pos : 0 < q.2.1 := hq.2
    have hr_sm : ContDiffAt ℝ ∞ (fun w : E_amb × ℝ × E_amb => w.2.1 ^ p) q :=
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hq2_pos)).comp q
        (contDiffAt_fst.comp q contDiffAt_snd)
    have hnorm_sm : ContDiffAt ℝ ∞ (fun w : E_amb × ℝ × E_amb =>
        ‖w.1‖ ^ (-(((n + 1 : ℕ) : ℝ) / (k : ℝ)))) q :=
      (Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hq1_ne)).comp q
        ((contDiffAt_norm ℝ hq1_ne).comp q contDiffAt_fst)
    have hφrad_sm : ContDiffAt ℝ ∞ (fun w : E_amb × ℝ × E_amb =>
        (φ (radialToSphere w.1)) ^ ((1 : ℝ) / (k : ℝ))) q := by
      have h1 : ContMDiffAt 𝓘(ℝ, E_amb) 𝓘(ℝ) ∞ (fun z : E_amb => φ (radialToSphere z)) q.1 :=
        (hφ_sm (radialToSphere q.1)).comp q.1 (contMDiffAt_radialToSphere hq1_ne)
      have h2 : ContDiffAt ℝ ∞ (fun z : E_amb => φ (radialToSphere z)) q.1 :=
        contMDiffAt_iff_contDiffAt.mp h1
      have h3 : ContDiffAt ℝ ∞ (fun z : E_amb => (φ (radialToSphere z)) ^ ((1 : ℝ) / (k : ℝ))) q.1 :=
        ContDiffAt.comp (g := fun t : ℝ => t ^ ((1 : ℝ) / (k : ℝ)))
          (f := fun z : E_amb => φ (radialToSphere z)) q.1
          (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (hφ_pos (radialToSphere q.1)))) h2
      exact h3.comp q contDiffAt_fst
    exact ((hr_sm.mul hnorm_sm).mul hφrad_sm).contDiffWithinAt
  have hf_ne : ∀ x : M, f x ≠ 0 := fun x => by
    intro h0
    have := hs_pos x
    rw [h0, inner_zero_left] at this
    exact lt_irrefl 0 this
  have hF_mem : ∀ x : M, (f x, ⟪f x, ν x⟫_ℝ, ν x) ∈ Ω := fun x => ⟨hf_ne x, hs_pos x⟩
  have hF_pos : ∀ x : M, 0 < F_amb (f x, ⟪f x, ν x⟫_ℝ, ν x) := fun x => by
    dsimp only [F_amb]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hs_pos x) p)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hf_ne x)) _))
      (Real.rpow_pos_of_pos (hφ_pos _) _)
  have hF_conv : ∀ x : M, ∃ U : Set E_amb, IsOpen U ∧ f x ∈ U ∧
      ConvexOn ℝ U (fun y => (F_amb (y, ⟪f x, ν x⟫_ℝ, ν x))⁻¹) := fun x => by
    obtain ⟨U₀, hU₀o, hfx_U₀, hU₀_conv⟩ := hconv (f x) (hf_ne x)
    -- Shrink `U₀` to an open ball `U = Metric.ball (f x) δ ⊆ U₀ ∩ {y | y ≠ 0}` so `U` is convex & excludes `0`!
    have hmem : U₀ ∩ {y : E_amb | y ≠ 0} ∈ 𝓝 (f x) :=
      (hU₀o.inter isOpen_ne).mem_nhds ⟨hfx_U₀, hf_ne x⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨Metric.ball (f x) δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
    have hsub_U₀ : Metric.ball (f x) δ ⊆ U₀ := fun y hy => (hδ_sub hy).1
    have hsub_ne : ∀ y ∈ Metric.ball (f x) δ, y ≠ 0 := fun y hy => (hδ_sub hy).2
    have hbase : ConvexOn ℝ (Metric.ball (f x) δ) (fun z =>
        ‖z‖ ^ (((n + 1 : ℕ) : ℝ) / (k : ℝ)) * (φ (radialToSphere z)) ^ (-(1 : ℝ) / (k : ℝ))) :=
      hU₀_conv.subset hsub_U₀ (convex_ball (f x) δ)
    have hscaled : ConvexOn ℝ (Metric.ball (f x) δ) (fun z =>
        ⟪f x, ν x⟫_ℝ ^ (-p) * (‖z‖ ^ (((n + 1 : ℕ) : ℝ) / (k : ℝ)) *
          (φ (radialToSphere z)) ^ (-(1 : ℝ) / (k : ℝ)))) :=
      hbase.smul (le_of_lt (Real.rpow_pos_of_pos (hs_pos x) (-p)))
    refine ⟨convex_ball (f x) δ, fun y hy z hz a b ha hb hab => ?_⟩
    have heq_on : ∀ w ∈ Metric.ball (f x) δ,
        (F_amb (w, ⟪f x, ν x⟫_ℝ, ν x))⁻¹ =
          ⟪f x, ν x⟫_ℝ ^ (-p) * (‖w‖ ^ (((n + 1 : ℕ) : ℝ) / (k : ℝ)) *
            (φ (radialToSphere w)) ^ (-(1 : ℝ) / (k : ℝ))) := fun w hw => by
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (hsub_ne w hw)
      dsimp only [F_amb]
      rw [mul_inv, mul_inv, Real.rpow_neg (le_of_lt (hs_pos x)),
        ← Real.rpow_neg (le_of_lt hw_pos), neg_neg,
        show -(1 : ℝ) / (k : ℝ) = -((1 : ℝ) / (k : ℝ)) by ring,
        Real.rpow_neg (le_of_lt (hφ_pos (radialToSphere w)))]
      ring
    have hcomb_mem : a • y + b • z ∈ Metric.ball (f x) δ :=
      (convex_ball (f x) δ) hy hz ha hb hab
    dsimp only
    rw [heq_on _ hcomb_mem, heq_on _ hy, heq_on _ hz]
    exact hscaled.2 hy hz ha hb hab
  -- Constant rank from Theorem 2.5 in `ℝ^{n+1}`!
  have hconst_rank := theorem_2_5_euclidean_hypersurface I hn hf hν_sm hν_nor hν_unit Ψ
    hpsd hadm hΩ_open F_amb hF_sm hF_mem hF_pos hF_conv hpde
  -- Strict convexity at a global maximizer `y₀` of `(1/2) ‖f x‖^2`!
  obtain ⟨y₀, hy₀_pos⟩ := euclidean_exists_posDef_of_compact I hn hf hν_sm hν_nor hν_unit hs_pos
  let h := scalarSFFSection I 𝓘(ℝ, _) hf (contMDiff_pullback_section_of_euclidean I f hν_sm)
  have hker_y₀ : Module.finrank ℝ (LinearMap.ker (h.toFun y₀).toLinearMap) = 0 := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h0 : h.toFun y₀ v v = 0 := by
      have := congrArg (fun L : TangentSpace I y₀ →L[ℝ] ℝ => L v) hv
      simpa using this
    exact lt_irrefl 0 (h0 ▸ hy₀_pos v hne)
  intro x v hv
  have hker_x : LinearMap.ker (h.toFun x).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp ((hconst_rank x y₀).trans hker_y₀)
  have hnonneg : 0 ≤ h.toFun x v v := hpsd x v
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exfalso
    have hv_ker : v ∈ LinearMap.ker (h.toFun x).toLinearMap := by
      rw [LinearMap.mem_ker]
      ext w
      change h.toFun x v w = 0
      -- Cauchy-Schwarz for symmetric positive semidefinite bilinear forms!
      have hquad : ∀ t : ℝ, 0 ≤ h.toFun x (t • v + w) (t • v + w) := fun t => hpsd x (t • v + w)
      have hexp : ∀ t : ℝ, h.toFun x (t • v + w) (t • v + w) =
          2 * t * h.toFun x v w + h.toFun x w w := fun t => by
        rw [map_add (h.toFun x), hs_clm_add_apply, map_smul (h.toFun x), hs_clm_smul_apply,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          h.symm x w v, ← hzero]
        ring
      by_contra hvw
      have hbad := hquad (-(h.toFun x w w + 1) / (2 * h.toFun x v w))
      rw [hexp] at hbad
      have h2ne : 2 * h.toFun x v w ≠ 0 := mul_ne_zero two_ne_zero hvw
      have hval : 2 * (-(h.toFun x w w + 1) / (2 * h.toFun x v w)) * h.toFun x v w +
          h.toFun x w w = -1 := by
        field_simp [h2ne]; ring
      linarith
    rw [hker_x, Submodule.mem_bot] at hv_ker
    exact hv hv_ker
  · exact hpos

end EuclideanSubmanifoldCalculus

end EuclideanHypersurface

end

end CrtViscosity
