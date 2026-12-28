import CrtViscosity.Applications.HypersurfaceApps
import PaperLib.Geometry.PseudoRiemannian.MetricHessian
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Height and support functions in Theorem 2.5

For an ambient scalar function, the Gauss formula gives the Hessian of its
restriction to a spacelike hypersurface. When the ambient Hessian is a multiple
of the metric, the Weingarten formula gives the differential of its normal derivative.
-/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity.Spaceform

noncomputable section

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- The ambient Hessian for a nondegenerate metric of either signature. -/
abbrev ambientHessian (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (b : N → ℝ)
    (y : N) := gN.metricHessian b y

/-- The normal derivative of an ambient function along the immersion. -/
def normalHeight (f : C^∞⟮I, M; J, N⟯)
    (ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x)
    (b : N → ℝ) (x : M) : ℝ := mvfderiv J b (f x) (ν x)

omit [T2Space M] [T2Space N] [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
theorem contMDiff_normalHeight (f : C^∞⟮I, M; J, N⟯)
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    {b : N → ℝ} (hb : ContMDiff J 𝓘(ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ) ∞ (normalHeight I J f ν b) := by
  have hν := (Bundle.Pullback.contMDiff_mk_iff (E := TangentSpace J) (F := EN)
    (s := ν) f f.contMDiff).mp hν_sm
  exact (hb.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hν

omit [T2Space M] [T2Space N] [FiniteDimensional ℝ EM]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
/-- Differentiate the differential of an ambient function paired with a field along the
immersion. The two summands come from the ambient Hessian and the pullback connection. -/
theorem mvfderiv_differential_along
    (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)
    {x : M} {b : N → ℝ} (hb : ContMDiffAt J 𝓘(ℝ) 2 b (f x))
    {W : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (W y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv J b (f y) (W y)) x u =
      ambientHessian J gN b (f x) (mfderiv I J f x u) (W x) +
        mvfderiv J b (f x) (gN.leviCivitaConnection.pullback I f W x u) := by
  let V : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := fun y ↦ lorentzGrad gN b (f y)
  have hgrad : MDiffAt (T% (lorentzGrad gN b)) (f x) :=
    (gN.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hb)).mdifferentiableAt (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x := by
    rw [mdifferentiableAt_section_iff (IB := I) (F := EN) (s := V)]
    exact ((mdifferentiableAt_section_iff (IB := J) (F := EN) (s := lorentzGrad gN b)).mp
      hgrad).comp x hf
  have hprod := mvfderiv_gN_pullback_eq
    gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible f hV hW u
  dsimp only [V] at hprod
  rw [pullback_comp_apply gN.leviCivitaConnection f hf hgrad u] at hprod
  have hpair : (fun y ↦ gN (f y) (lorentzGrad gN b (f y)) (W y)) =
      fun y ↦ mvfderiv J b (f y) (W y) :=
    funext fun y ↦ apply_lorentzGrad_apply gN b (f y) (W y)
  rw [hpair] at hprod
  exact hprod.trans (congrArg (_ + ·)
    (apply_lorentzGrad_apply gN b (f x) (gN.leviCivitaConnection.pullback I f W x u)))

/-- The Weingarten formula gives the differential of the support function
when the ambient Hessian of the height is a multiple of the metric. -/
theorem mvfderiv_normalHeight {n : ℕ}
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
    {b ρ : N → ℝ} (hb : ContMDiff J 𝓘(ℝ) ∞ b)
    (hb_hess : ∀ (y : N) (u v : TangentSpace J y),
      ambientHessian J gN b y u v = ρ y * gN y u v)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (normalHeight I J f ν b) x u =
      (scalarSFFSection I J hf hν_sm).toFun x u (mgradient I (b ∘ f) x) := by
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  have hν := hν_sm.mdifferentiable (by simp) x
  unfold normalHeight
  erw [mvfderiv_differential_along I J gN f ((hb (f x)).of_le (by simp)) hν u,
    hb_hess, gN.apply_comm (f x) (mfderiv I J f x u) (ν x), hν_nor x u, mul_zero, zero_add,
    pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn gN.leviCivitaConnection gM gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hf hν_nor hν u,
    normalConn_unitNormal_eq_zero I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x u, add_zero,
    map_neg, ← mvfderiv_comp_apply x (hb.mdifferentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x), ← inner_mgradient, real_inner_comm]
  let w := mgradient I (b ∘ f) x
  rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x _ w]
  change -(gM x (submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x (ν x) u) w) =
    -gN (f x) (secondFundForm gN.leviCivitaConnection gM gN f x u w) (ν x)
  exact congrArg Neg.neg
    (gM_submanifoldShapeOp_eq_gN_secondFundForm gN.leviCivitaConnection gM gN f hf x (ν x) u w)

/-- Hessian of a restricted function. The sign of the normal term is fixed by
the convention for the second fundamental form and by the causal character of the normal. -/
theorem hessian_comp_immersion {n : ℕ}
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
    {x : M} {b : N → ℝ} (hb : ContMDiffAt J 𝓘(ℝ) 2 b (f x))
    (u v : TangentSpace I x) :
    hessian I (b ∘ f) x u v =
      ambientHessian J gN b (f x) (mfderiv I J f x u) (mfderiv I J f x v) -
        σ * (scalarSFFSection I J hf hν_sm).toFun x u v * normalHeight I J f ν b x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let gM := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let Y : Π y : M, TangentSpace I y := FiberBundle.extend EM v
  have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend I EM v
  have hYx : Y x = v := FiberBundle.extend_apply_self _ _
  have hbf := hb.comp x ((f.contMDiff x).of_le (by simp))
  have hhess := hessian_apply_eq_mvfderiv_sub x hbf (FiberBundle.extend EM u) Y hY
  simp only [FiberBundle.extend_apply_self, hYx] at hhess
  have hdiff : (fun y ↦ mvfderiv I (b ∘ f) y (Y y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv J b (f y) (pushforwardVec f Y y) := by
    filter_upwards [f.contMDiff.continuous.continuousAt.tendsto.eventually
      (hb.eventually_mdifferentiableAt (by simp))] with y hy
    exact mvfderiv_comp_apply y hy (f.contMDiff.mdifferentiable (by simp) y) (Y y)
  erw [hhess, hdiff.mvfderiv_eq (I := I),
    mvfderiv_differential_along I J gN f hb (mdifferentiableAt_pushforwardVec f hY) u,
    pullback_pushforwardVec_eq_add_secondFundForm gN.leviCivitaConnection gM gN f hf hY u,
    inducedConn_eq_leviCivitaConnection I J hf hY u,
    secondFundForm_eq_neg_smul_unitNormal I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit x u (Y x),
    mvfderiv_comp_apply x (hb.mdifferentiableAt (by simp)) (f.contMDiff.mdifferentiable (by simp) x),
    map_add, map_smul, smul_eq_mul]
  unfold pushforwardVec normalHeight
  rw [hYx]
  ring

end

end CrtViscosity.Spaceform
