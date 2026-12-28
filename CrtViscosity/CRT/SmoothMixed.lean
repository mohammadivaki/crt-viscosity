import CrtViscosity.CRT.SmoothCore

/-!
# The mixed derivative in the proof of Theorem 3.4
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

variable (F : SmoothPointwiseCurvatureFn I M n Γ) (hn : Module.finrank ℝ E = n)

private lemma deriv_rotated_dA (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (had : sortedEig hA ∈ Γ.carrier) (x : M) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (k i j : Fin n) :
    let v := rotateBasis (tangentBasisAt I hn x) Q hQ k
    let γ : ℝ → M := fun t => riemannianExp I M x (t • v)
    HasDerivAt (fun t => rotMat Q (F.dA A (γ t)) i j)
      (rotTensor3 Q (F.dxdA hn A x) k i j) 0 := by
  intro v γ
  have hd (p q : Fin n) :
      HasDerivAt (fun t => F.dA A (γ t) p q)
        (∑ r, Q r k * F.dxdA hn A x r p q) 0 := by
    have hs : ContMDiffAt I 𝓘(ℝ) 2 (fun y => F.dA A y p q) x :=
      (F.smooth_dA A hA had x p q).comp x (f := fun y => (A,y))
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have h := TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul
      (hs.mdifferentiableAt (by norm_num)) v
    simpa only [v, γ, dxdA, rotateBasis_apply, map_sum, map_smul, smul_eq_mul] using h
  have he : rotTensor3 Q (F.dxdA hn A x) k i j =
      ∑ p, ∑ q, Q p i * Q q j * (∑ r, Q r k * F.dxdA hn A x r p q) := by
    unfold rotTensor3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  simp only [rotMat_apply, he]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
    (hd p q).const_mul (Q p i * Q q j)

/-- Differentiate the contraction of the matrix gradient against a fixed
symmetric matrix along the geodesic in the direction of the kth basis vector. -/
lemma mixed_deriv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (had : sortedEig hA ∈ Γ.carrier) (x : M) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (k : Fin n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    let v := rotateBasis (tangentBasisAt I hn x) Q hQ k
    let γ : ℝ → M := fun t => riemannianExp I M x (t • v)
    deriv (fun t => fderiv ℝ (fun Z => F.val Z (γ t)) (rotMat Q A) B) 0 =
      ∑ i, ∑ j, rotTensor3 Q (F.dxdA hn A x) k i j * B i j := by
  intro v γ
  have heq : (fun t => fderiv ℝ (fun Z => F.val Z (γ t)) (rotMat Q A) B) =
      fun t => ∑ i, ∑ j, rotMat Q (F.dA A (γ t)) i j * B i j := by
    funext t
    rw [fderiv_apply_hermitian _ _ hB]
    have had' : sortedEig (rotMat_isHermitian Q hA) ∈ Γ.carrier := by
      rwa [sortedEig_rotMat hA hQ hQ']
    have hd := (F.smooth_matrix _ _ had' (γ t)).differentiableAt (by norm_num)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [matGrad_rotMat (Ψ := fun Z => F.val Z (γ t)) (F.orth_inv _) hQ hQ' hd]
    rfl
  rw [heq]
  apply HasDerivAt.deriv
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (F.deriv_rotated_dA hn A hA had x hQ k i j).mul_const (B i j)

end SmoothPointwiseCurvatureFn

end CrtViscosity
