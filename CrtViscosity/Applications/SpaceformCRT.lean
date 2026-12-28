import CrtViscosity.Applications.SpaceformEstimate
import CrtViscosity.Applications.QuadricCurvature

/-!
# Theorem 2.5 for the sphere, hyperbolic space and de Sitter space

We use the unit quadric models. The bilinear form B may have either signature.
The normal, viewed as a vector in the ambient linear space, is the dual point.
The support function is its pairing with a fixed covector, corresponding to the
choice of pole and sign. For example, a pole e determines L(z) = -B(e,z).
Both arguments are fixed when taking the ambient Hessian in x.
-/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity

noncomputable section

open Spaceform
variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Dual point in the linear model of a nonflat space form. -/
def dualNormal {d : ℕ} (f : C^∞⟮I, M; J, N⟯)
    (ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x)
    (b : C^∞⟮J, N; 𝓘(ℝ, Coord d), Coord d⟯) (x : M) : Coord d :=
  mvfderiv J b (f x) (ν x)

/-- In the unit quadric models the support function is the normal derivative
of the linear height associated to the chosen pole. -/
def quadricSupport {d : ℕ} (f : C^∞⟮I, M; J, N⟯)
    (ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x)
    (b : C^∞⟮J, N; 𝓘(ℝ, Coord d), Coord d⟯) (L : Coord d →L[ℝ] ℝ) (x : M) :=
  normalHeight I J f ν (L ∘ b) x

/-- Theorem 2.5 for spherical, hyperbolic and de Sitter ambient spaces.
The ambient convexity condition is imposed at the hypersurface. -/
theorem theorem_2_5_quadric_hypersurface [ConnectedSpace M] {n d : ℕ}
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    (hdim : finrank ℝ (Coord d) = finrank ℝ EN + 1)
    {B : Coord d →L[ℝ] Coord d →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm}
    {hd : B.toBilinForm.Nondegenerate} {b : C^∞⟮J, N; 𝓘(ℝ, Coord d), Coord d⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    {τ : ℝ} (hτ : τ ^ 2 = 1) (hquad : ∀ x : N, B (b x) (b x) = τ)
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1)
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
    (L : Coord d →L[ℝ] ℝ) (F : Coord d × ℝ × Coord d → ℝ)
    (hF : ∀ x, ContDiffAt ℝ ∞ F
      (b (f x), quadricSupport I J f ν b L x, dualNormal I J f ν b x))
    (hpos : ∀ x, 0 < F (b (f x), quadricSupport I J f ν b L x, dualNormal I J f ν b x))
    (hpde : ∀ x, Ψ.val (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).val x) =
      F (b (f x), quadricSupport I J f ν b L x, dualNormal I J f ν b x))
    (hamb : ∀ (x : M) (u : TangentSpace J (f x)),
      0 ≤ ambientHessian J gN
        (fun y => (F (b y, quadricSupport I J f ν b L x, dualNormal I J f ν b x))⁻¹) (f x) u u +
        τ * (F (b (f x), quadricSupport I J f ν b L x, dualNormal I J f ν b x))⁻¹ *
          gN (f x) u u) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I J hf hν_sm).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I J hf hν_sm).toFun y).toLinearMap) := by
  let ρ := fun y => (-τ) • b y
  have hρ : Continuous ρ := b.contMDiff.continuous.const_smul (-τ)
  have hh (i : Fin d) (y : N) (u v : TangentSpace J y) :
      ambientHessian J gN (fun t => b t i) y u v = ρ y i * gN y u v :=
    ambientHessian_quadric_linear J hdim hg hτ hquad (ContinuousLinearMap.proj i) y u v
  have hncoord (x : M) : dualNormal I J f ν b x = normalCoords I J f ν b x := by
    funext i
    exact ((ContinuousLinearMap.proj i : Coord d →L[ℝ] ℝ).mvfderiv_comp_apply
      (b.contMDiff.mdifferentiable (by simp) (f x)) (ν x)).symm
  have hscoord (x : M) : quadricSupport I J f ν b L x = L (normalCoords I J f ν b x) := by
    rw [← hncoord]
    exact L.mvfderiv_comp_apply (b.contMDiff.mdifferentiable (by simp) (f x)) (ν x)
  let j : Coord d × Coord d → Coord d × ℝ × Coord d := fun p => (p.1, L p.2, p.2)
  have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk ((L.contDiff.comp contDiff_snd).prodMk contDiff_snd)
  simp only [hscoord, hncoord] at hF hpos hpde hamb
  refine constant_rank_of_heights I J hn hNdim hf hσ_sq
    (curvatureTensor_quadric J hdim hg hτ hquad) hν_sm hν_nor hν_unit Ψ hpsd hadm
    b.contMDiff hρ hh (F ∘ j) ?_ hpos hpde hamb
  intro x
  exact (hF x).comp (f := j) _ hj.contDiffAt

end
end CrtViscosity
