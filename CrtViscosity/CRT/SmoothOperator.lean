import CrtViscosity.CRT.IntrinsicCRT

/-!
# Pointwise curvature functions on a Riemannian manifold

We use the matrix representation of Definition 1.3, p. 4. In an orthonormal
frame, the matrix argument is identified with the endomorphism associated
to a symmetric bilinear form. Orthogonal invariance removes the dependence
on this choice of frame.

In Definition 1.4 only continuity of the squared norm of Φ and continuity
in the matrix variable at each fixed point will be needed. The first
condition makes sense even in a discontinuous field of orthonormal bases.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Definitions 1.3 and 1.4. The matrix derivatives are Fréchet derivatives
in symmetric directions, with the point on the manifold held fixed. -/
structure SmoothPointwiseCurvatureFn (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ) (Γ : CurvatureCone n) where
  val : Matrix (Fin n) (Fin n) ℝ → M → ℝ
  smooth : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x,
    ContMDiffAt ((𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)).prod I) 𝓘(ℝ) ∞
      (Function.uncurry val) (A,x)
  orth_inv : ∀ x A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → val (rotMat Q A) x = val A x
  strictly_elliptic : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x,
    (matGrad (fun B => val B x) A).PosDef
  Phi : Matrix (Fin n) (Fin n) ℝ → M → Fin n → Fin n → Fin n → Fin n → ℝ
  phi_norm_cont : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x,
    ContinuousAt (fun z : Matrix (Fin n) (Fin n) ℝ × M =>
      ∑ i, ∑ j, ∑ r, ∑ s, (Phi z.1 z.2 i j r s) ^ 2) (A,x)
  phi_cont : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x i j r s,
    ContinuousAt (fun B => Phi B x i j r s) A
  phi_inverse_concave : ∀ (B Q : Matrix (Fin n) (Fin n) ℝ) (x : M) (μ : Fin n → ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q B = Matrix.diagonal μ → (∀ j, 0 < μ j) →
    ∀ η : Fin n → Fin n → ℝ, (∀ a b, η a b = η b a) →
      (∑ i, ∑ j, ∑ r, ∑ s,
        rotTensor4 Q (matHess (fun A => val A x) B) i j r s * η i j * η r s) +
        2 * (∑ i, ∑ j, rotMat Q (matGrad (fun A => val A x) B) i i * η i j ^ 2 / μ j) ≥
      ∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (Phi B x) i j r s * η i j * η r s

namespace SmoothPointwiseCurvatureFn

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {Γ : CurvatureCone n} (F : SmoothPointwiseCurvatureFn I M n Γ)

def dA (A : Matrix (Fin n) (Fin n) ℝ) (x : M) := matGrad (fun B => F.val B x) A

def d2A (A : Matrix (Fin n) (Fin n) ℝ) (x : M) := matHess (fun B => F.val B x) A

variable [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (hn : Module.finrank ℝ E = n)

def dxdA (A : Matrix (Fin n) (Fin n) ℝ) (x : M) (k i j : Fin n) :=
  mvfderiv I (fun y => F.dA A y i j) x (tangentBasisAt I hn x k)

end SmoothPointwiseCurvatureFn

end CrtViscosity
