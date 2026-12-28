import CrtViscosity.CRT.SmoothOperator

/-!
# Regularity of the matrix derivatives
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

namespace SmoothPointwiseCurvatureFn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {Γ : CurvatureCone n}

private theorem smooth_partial {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ∞ω}
    (f : V → M → W) (A : V) (x : M)
    (hf : ContMDiffAt ((𝓘(ℝ,V)).prod I) 𝓘(ℝ,W) ∞ (Function.uncurry f) (A,x))
    (hm : m + 1 ≤ ∞) :
    ContMDiffAt ((𝓘(ℝ,V)).prod I) 𝓘(ℝ, V →L[ℝ] W) m
      (fun z => fderiv ℝ (fun b => f b z.2) z.1) (A,x) := by
  let g (z : V × M) (B : V) := f B z.2
  have hg : ContMDiffAt (((𝓘(ℝ,V)).prod I).prod 𝓘(ℝ,V)) 𝓘(ℝ,W) ∞
      (Function.uncurry g) ((A,x),A) :=
    hf.comp ((A,x),A) (f := fun z : (V × M) × V => (z.2,z.1.2))
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have hd := ContMDiffAt.mfderiv g Prod.fst hg (contMDiffAt_fst (n := m)) hm
  rw [inTangentCoordinates_model_space (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,W)) Prod.fst
    (fun x => g x x.1) (fun x => mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (g x) x.1) (A,x)] at hd
  have heq : (fun z : V × M => (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (g z) z.1 : V →L[ℝ] W)) =
      (fun z : V × M => fderiv ℝ (fun b => f b z.2) z.1) := by
    funext z
    ext v
    rw [mfderiv_eq_fderiv]
    rfl
  rw [heq] at hd
  exact hd

variable (F : SmoothPointwiseCurvatureFn I M n Γ)

lemma smooth_dA (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (had : sortedEig hA ∈ Γ.carrier) (x : M) (i j : Fin n) :
    ContMDiffAt ((𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)).prod I) 𝓘(ℝ) 2
      (fun z => F.dA z.1 z.2 i j) (A,x) := by
  exact (smooth_partial F.val A x (F.smooth A hA had x) (m := 2) (by decide)).clm_apply
    (contMDiffAt_const (c := symUnit i j))

lemma cont_d2A (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (had : sortedEig hA ∈ Γ.carrier) (x : M) (i j r s : Fin n) :
    ContinuousAt (fun z : Matrix (Fin n) (Fin n) ℝ × M => F.d2A z.1 z.2 i j r s) (A,x) := by
  have hd := smooth_partial F.val A x (F.smooth A hA had x) (m := ∞) (by simp)
  have hdd := smooth_partial (fun B y => fderiv ℝ (fun Z => F.val Z y) B)
    A x hd (m := ∞) (by simp)
  exact ((hdd.clm_apply (contMDiffAt_const (c := symUnit i j))).clm_apply
    (contMDiffAt_const (c := symUnit r s))).continuousAt

omit [IsManifold I ∞ M] in
lemma smooth_matrix (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (had : sortedEig hA ∈ Γ.carrier) (x : M) :
    ContDiffAt ℝ 2 (fun B => F.val B x) A := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact ((F.smooth A hA had x).comp A (f := fun B => (B,x))
    (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by decide)

end SmoothPointwiseCurvatureFn

end CrtViscosity
