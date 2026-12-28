import CrtViscosity.CRT.SmoothPartial

/-!
# The derivatives in Definitions 1.3 and 1.4
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

namespace SmoothPointwiseCurvatureFn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} {Γ : CurvatureCone n}

private lemma cont_eps {A : Matrix (Fin n) (Fin n) ℝ}
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (h : ContinuousAt f A) :
    ContinuousAt (fun ε : ℝ => f (A + ε • 1)) 0 := by
  refine ContinuousAt.comp (f := fun ε : ℝ => A + ε • 1) (g := f) ?_
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  simpa using h

/-- All derivatives used in the viscosity argument are computed from
the smooth operator. The spatial derivatives hold the matrix fixed. -/
def toCore (F : SmoothPointwiseCurvatureFn I M n Γ) (hn : Module.finrank ℝ E = n) :
    PointwiseCurvatureCore (tauCetiRiemannianManifold (M := M) I hn) Γ where
  val := F.val
  dA := F.dA
  d2A := F.d2A
  dx := fun A => (tauCetiRiemannianManifold I hn).grad (F.val A)
  dxdA := F.dxdA hn
  d2x := fun A x => (tauCetiRiemannianManifold I hn).hess (F.val A) x
  Phi := F.Phi
  dA_symm := fun A x => matGrad_isHermitian (fun B => F.val B x) A
  strictly_elliptic := fun A hA x ha => F.strictly_elliptic A hA ha x
  dA_diag_in_eigenframe A Q x lam hQ hQ' hdiag i j hij := by
    let ψ := fun B => F.val B x
    by_cases hdiff : DifferentiableAt ℝ ψ (rotMat Q A)
    · exact matGrad_diag_in_eigenframe (Ψ := ψ) (F.orth_inv x) hQ hQ' hdiag hdiff hij
    · have hndiffA : ¬ DifferentiableAt ℝ ψ A := fun hA => by
        apply hdiff
        have hcomp : ψ ∘ rotMatCLM Qᵀ = ψ := funext fun X =>
          F.orth_inv x X Qᵀ (by simpa using hQ') (by simpa using hQ)
        have hrot : rotMatCLM Qᵀ (rotMat Q A) = A := by
          simp only [rotMatCLM_apply, rotMat, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, Matrix.mul_one]
        rw [← hcomp]
        exact (hrot.symm ▸ hA).comp (rotMat Q A) (rotMatCLM Qᵀ).differentiableAt
      change rotMat Q (matGrad ψ A) i j = 0
      simp [matGrad, rotMat_apply, fderiv_zero_of_not_differentiableAt hndiffA]
  dA_cont_eps A hA had x i j := cont_eps (f := fun B => F.dA B x i j) (A := A)
    ((F.smooth_dA A hA had x i j).continuousAt.comp (f := fun B => (B,x))
      (continuousAt_id.prodMk continuousAt_const))
  d2A_cont_eps A hA had x i j r s := cont_eps (f := fun B => F.d2A B x i j r s) (A := A)
    ((F.cont_d2A A hA had x i j r s).comp (f := fun B => (B,x))
      (continuousAt_id.prodMk continuousAt_const))
  Phi_cont_eps A hA had x i j r s := cont_eps (F.phi_cont A hA had x i j r s)
  phi_inverse_concave := F.phi_inverse_concave

end SmoothPointwiseCurvatureFn

end CrtViscosity
