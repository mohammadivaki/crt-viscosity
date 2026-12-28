import CrtViscosity.Applications.HypersurfaceApps

/-! Second derivatives of a function of position and normal coordinates. -/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity.Spaceform

noncomputable section

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]

variable {d : ℕ}

abbrev Coord (d : ℕ) := Fin d → ℝ

def coordD (A : M → Coord d) (x : M) (v : TangentSpace I x) : Coord d :=
  fun i => mvfderiv I (fun y => A y i) x v

def coordDD (A : M → Coord d) (x : M) (v : TangentSpace I x) : Coord d :=
  fun i => hessian I (fun y => A y i) x v v

private lemma projection_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : M → E) (hA : ContMDiff I 𝓘(ℝ, E) ∞ A)
    (x : M) (v : TangentSpace I x) (L : E →L[ℝ] ℝ) :
    let c : ℝ → E := fun t => A (riemannianExp I M x (t • v))
    L (deriv c 0) = mvfderiv I (L ∘ A) x v ∧
    L (deriv (deriv c) 0) = hessian I (L ∘ A) x v v := by
  let γ : ℝ → M := fun t => riemannianExp I M x (t • v)
  let c : ℝ → E := fun t => A (γ t)
  have hc : ContDiffAt ℝ 2 c 0 :=
    contMDiffAt_iff_contDiffAt.mp (((hA (γ 0)).of_le (by simp)).comp 0
      ((contMDiffAt_riemannianExp_smul_zero x v).of_le (by simp)))
  have hLA : ContMDiff I 𝓘(ℝ) ∞ (L ∘ A) := L.contDiff.contMDiff.comp hA
  constructor
  · have hd : HasDerivAt (fun t => L (c t)) (mvfderiv I (L ∘ A) x v) 0 :=
      TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul (hLA.mdifferentiable (by simp) x) v
    exact (L.hasFDerivAt.comp_hasDerivAt 0 (hc.differentiableAt (by norm_num)).hasDerivAt).unique hd
  · have hev : deriv (fun t => L (c t)) =ᶠ[𝓝 (0 : ℝ)] fun t => L (deriv c t) := by
      filter_upwards [hc.eventually (by norm_num)] with t ht
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hd : HasDerivAt (fun t => L (deriv c t)) (L (deriv (deriv c) 0)) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 (hs_deriv_diff_of_contDiffAt2 hc).hasDerivAt
    rw [← TauCeti.Manifold.deriv_deriv_comp_riemannianExp ((hLA x).of_le (by simp)) v]
    change _ = deriv (deriv (fun t => L (c t))) 0
    rw [hev.deriv_eq, hd.deriv]

theorem hessian_pair {Y Z : M → Coord d}
    (hY : ContMDiff I 𝓘(ℝ, Coord d) ∞ Y) (hZ : ContMDiff I 𝓘(ℝ, Coord d) ∞ Z)
    {G : Coord d × Coord d → ℝ} (x : M) (v : TangentSpace I x)
    (hG : ContDiffAt ℝ 2 G (Y x, Z x)) :
    hessian I (fun y => G (Y y, Z y)) x v v =
      let w := (coordD I Y x v, coordD I Z x v)
      fderiv ℝ (fderiv ℝ G) (Y x, Z x) w w +
        fderiv ℝ G (Y x, Z x) (coordDD I Y x v, coordDD I Z x v) := by
  let A := fun y => (Y y, Z y)
  have hA : ContMDiff I 𝓘(ℝ, Coord d × Coord d) ∞ A := hY.prodMk_space hZ
  let γ : ℝ → M := fun t => riemannianExp I M x (t • v)
  let c : ℝ → Coord d × Coord d := fun t => A (γ t)
  have hc : ContDiffAt ℝ 2 c 0 :=
    contMDiffAt_iff_contDiffAt.mp (((hA (γ 0)).of_le (by simp)).comp 0
      ((contMDiffAt_riemannianExp_smul_zero x v).of_le (by simp)))
  have hc0 : c 0 = (Y x, Z x) := by simp [c, γ, A]
  have h₁ (i : Fin d) := projection_jet I A hA x v
    ((ContinuousLinearMap.proj i : Coord d →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _))
  have h₂ (i : Fin d) := projection_jet I A hA x v
    ((ContinuousLinearMap.proj i : Coord d →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
  have hvel : deriv c 0 = (coordD I Y x v, coordD I Z x v) :=
    Prod.ext (funext fun i => (h₁ i).1) (funext fun i => (h₂ i).1)
  have hacc : deriv (deriv c) 0 = (coordDD I Y x v, coordDD I Z x v) :=
    Prod.ext (funext fun i => (h₁ i).2) (funext fun i => (h₂ i).2)
  have hGA : ContMDiffAt I 𝓘(ℝ) 2 (G ∘ A) x :=
    (contMDiffAt_iff_contDiffAt.mpr hG).comp x ((hA x).of_le (by simp))
  change hessian I (G ∘ A) x v v = _
  rw [← TauCeti.Manifold.deriv_deriv_comp_riemannianExp hGA v]
  change deriv (deriv (G ∘ c)) 0 = _
  rw [deriv2_comp_curve (by rwa [hc0]) hc, hc0, hvel, hacc]

end
end CrtViscosity.Spaceform
