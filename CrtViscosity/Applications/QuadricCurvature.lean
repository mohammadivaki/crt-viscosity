import CrtViscosity.Applications.QuadricHeight

/-!
# Curvature of the model space forms in Theorem 2.5

Commuting two covariant derivatives of the gradient of a linear height gives
the curvature identity. The differentials of linear heights separate tangent
vectors because the immersion is isometric.
-/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace CrtViscosity.Spaceform

noncomputable section

attribute [local instance] CrtViscosity.instContMDiffLeviCivitaNondegenerate

variable {EN HN N E : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Commutation for the gradient of a function satisfying Hess a = -τ a g. -/
theorem curvatureTensor_gradient
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {a : N → ℝ} {τ : ℝ} (ha : ContMDiff J 𝓘(ℝ) ∞ a)
    (hh : ∀ (x : N) (u v : TangentSpace J x),
      ambientHessian J gN a x u v = (-τ * a x) * gN x u v)
    (x : N) (u v : TangentSpace J x) :
    gN.leviCivitaConnection.curvatureTensor x u v (lorentzGrad gN a x) =
      τ • (mvfderiv J a x v • u - mvfderiv J a x u • v) := by
  let D := gN.leviCivitaConnection
  let A := -τ • ContinuousLinearMap.id ℝ ℝ
  let ρ := A ∘ a
  have hρ : MDifferentiableAt J 𝓘(ℝ) ρ x :=
    (A.contDiff.contMDiff.comp ha).mdifferentiable (by simp) x
  have hρ' (w : TangentSpace J x) : mvfderiv J ρ x w = -τ * mvfderiv J a x w :=
    A.mvfderiv_comp_apply (ha.mdifferentiable (by simp) x) w
  have hD (y : N) (w : TangentSpace J y) : D (lorentzGrad gN a) y w = ρ y • w := by
    refine sub_eq_zero.mp ((gN.nondegenerate y).1 _ (fun z ↦ ?_))
    change gN y (D (lorentzGrad gN a) y w - ρ y • w) z = 0
    rw [map_sub, map_smul]
    change ambientHessian J gN a y w z - (-τ * a y) * gN y w z = 0
    exact sub_eq_zero.mpr (hh y w z)
  have hfield (X : Π y : N, TangentSpace J y) :
      (fun y ↦ D (lorentzGrad gN a) y (X y)) = ρ • X := funext fun y ↦ hD y (X y)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq J EN ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq J EN ∞ v
  have hX' := hX.mdifferentiable (by simp) x
  have hY' := hY.mdifferentiable (by simp) x
  have htor := D.torsion_eq_zero_iff.mp
    gN.isLeviCivitaConnection_leviCivitaConnection.torsion hX' hY'
  rw [D.curvatureTensor_apply x hX hY (contMDiff_lorentzGrad gN ha), curvatureOperator_apply,
    hfield Y, hfield X, hD, ← htor,
    D.isCovariantDerivativeOnUniv.leibniz_apply hY' hρ (X x),
    D.isCovariantDerivativeOnUniv.leibniz_apply hX' hρ (Y x), hρ', hρ']
  module

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear height equations imply the full space form curvature identity. -/
theorem curvatureTensor_of_linear_heights
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    {τ : ℝ} (hh : ∀ (L : E →L[ℝ] ℝ) (x : N) (u v : TangentSpace J x),
      ambientHessian J gN (L ∘ b) x u v = (-τ * L (b x)) * gN x u v)
    (x : N) (u v w : TangentSpace J x) :
    gN.leviCivitaConnection.curvatureTensor x u v w =
      τ • (gN x v w • u - gN x u w • v) := by
  let R := gN.leviCivitaConnection.curvatureTensor x u v
  have hinj : Injective (mvfderiv J b x) := hg.injective_mfderiv x
  apply hinj
  refine sub_eq_zero.mp (hd.1 _ (fun z ↦ ?_))
  rw [hs.eq]
  let L := B z
  let a := L ∘ b
  have ha : ContMDiff J 𝓘(ℝ) ∞ a := L.contDiff.contMDiff.comp b.contMDiff
  have hskew := gN.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg
    x u v w (lorentzGrad gN a x)
  rw [apply_apply_lorentzGrad gN a x _,
    curvatureTensor_gradient J ha (hh L) x u v, map_smul, map_sub, map_smul, map_smul,
    gN.apply_comm x w u, gN.apply_comm x w v] at hskew
  change L (mvfderiv J b x (R w) -
      mvfderiv J b x (τ • (gN x v w • u - gN x u w • v))) = 0
  have hchain (q : TangentSpace J x) : L (mvfderiv J b x q) = mvfderiv J a x q :=
    (L.mvfderiv_comp_apply (b.contMDiff.mdifferentiable (by simp) x) q).symm
  rw [map_sub, hchain, hchain, map_smul, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul] at hskew ⊢
  change mvfderiv J a x (R w) = _ at hskew
  rw [hskew]
  ring

variable [FiniteDimensional ℝ E]

/-- The curvature tensor of a unit quadric, with either sign. -/
theorem curvatureTensor_quadric
    (hdim : Module.finrank ℝ E = Module.finrank ℝ EN + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    {τ : ℝ} (hτ : τ ^ 2 = 1) (hquad : ∀ x : N, B (b x) (b x) = τ)
    (x : N) (u v w : TangentSpace J x) :
    gN.leviCivitaConnection.curvatureTensor x u v w =
      τ • (gN x v w • u - gN x u w • v) :=
  curvatureTensor_of_linear_heights J hg
    (ambientHessian_quadric_linear J hdim hg hτ hquad) x u v w

/-- The curvature tensor of the flat model, written with curvature parameter zero. -/
theorem curvatureTensor_flat
    (hdim : Module.finrank ℝ E = Module.finrank ℝ EN)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    (x : N) (u v w : TangentSpace J x) :
    gN.leviCivitaConnection.curvatureTensor x u v w =
      (0 : ℝ) • (gN x v w • u - gN x u w • v) := by
  refine curvatureTensor_of_linear_heights J hg ?_ x u v w
  intro L y a c
  rw [ambientHessian_flat_linear J hdim hg, neg_zero, zero_mul, zero_mul]

end

end CrtViscosity.Spaceform
