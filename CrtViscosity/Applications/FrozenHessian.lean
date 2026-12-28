import CrtViscosity.Applications.SpaceformBounds
import CrtViscosity.Applications.SpaceformHeight

/-!
# The ambient Hessian with the normal argument fixed

To apply the ambient inequality in Theorem 2.5 we first hold the second
argument of G fixed. The Gauss formula then gives the correction involving
the second fundamental form.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity.Spaceform

noncomputable section

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Apply the Gauss formula to the ambient function `p ↦ G (b p, z)`. -/
theorem frozen_hessian {n d : ℕ}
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
    {b : N → Coord d} (hb : ContMDiff J 𝓘(ℝ, Coord d) ∞ b)
    {G : Coord d × Coord d → ℝ} (z : Coord d) (x : M) (e : TangentSpace I x)
    (hG : ContDiffAt ℝ 2 G (b (f x), z)) :
    let Y := b ∘ f
    let w := (coordD I Y x e, (0 : Coord d))
    let l := (scalarSFFSection I J hf hν_sm).toFun x e e
    let Z : Coord d := fun i => normalHeight I J f ν (fun p => b p i) x
    fderiv ℝ (fderiv ℝ G) (Y x, z) w w + fderiv ℝ G (Y x, z) (coordDD I Y x e, 0) =
      ambientHessian J gN (fun y => G (b y,z)) (f x) (mfderiv I J f x e) (mfderiv I J f x e) -
        σ * l * fderiv ℝ G (Y x,z) (Z,0) := by
  let j : Coord d → Coord d × Coord d := fun u => (u,z)
  have hj : ContDiffAt ℝ 2 j (b (f x)) := contDiffAt_id.prodMk contDiffAt_const
  have hGj : ContDiffAt ℝ 2 (G ∘ j) (b (f x)) := hG.comp (f := j) (b (f x)) hj
  have hGb : ContMDiffAt J 𝓘(ℝ) 2 (fun p => G (b p, z)) (f x) :=
    hGj.contMDiffAt.comp _ ((hb (f x)).of_le (by simp))
  have hZ : mvfderiv J b (f x) (ν x) =
      (fun i => normalHeight I J f ν (fun p => b p i) x : Coord d) := by
    funext i
    exact ((ContinuousLinearMap.proj i : Coord d →L[ℝ] ℝ).mvfderiv_comp_apply
      (hb.mdifferentiable (by simp) (f x)) (ν x)).symm
  have hnormal : normalHeight I J f ν (fun p => G (b p,z)) x =
      fderiv ℝ G (b (f x),z) ((fun i => normalHeight I J f ν (fun p => b p i) x : Coord d),0) := by
    change mvfderiv J ((G ∘ j) ∘ b) (f x) (ν x) = _
    erw [TauCeti.mvfderiv_comp_apply_of_differentiableAt (hGj.differentiableAt (by norm_num))
      (hb.mdifferentiable (by simp) (f x)), hZ]
    have hd := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp (f := j) (b (f x))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (b (f x)) z)
    rw [show fderiv ℝ (G ∘ j) (b (f x)) = _ from hd.fderiv]
    rfl
  have hd0 : coordD I (fun _ : M => z) x e = 0 := by
    funext i
    simp [coordD, mvfderiv_const]
  have hdd0 : coordDD I (fun _ : M => z) x e = 0 := by
    funext i
    change hessian I (fun _ : M => z i) x e e = 0
    have hc : ContMDiffAt I 𝓘(ℝ) 2 (fun _ : M => z i) x := contMDiffAt_const
    rw [← TauCeti.Manifold.deriv_deriv_comp_riemannianExp hc e]
    simp
  have hp := hessian_pair I (hb.comp f.contMDiff) (contMDiff_const (c := z)) x e hG
  dsimp only at hp
  rw [hd0, hdd0] at hp
  have hi := hessian_comp_immersion I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit hGb e e
  rw [hnormal] at hi
  exact hp.symm.trans hi

end

end CrtViscosity.Spaceform
