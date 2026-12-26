import CrtViscosity.Curvature.InverseConcave
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace CrtViscosity

/-! # Concrete Non-Vacuity Instantiations

This module constructs concrete, axiom-free (`0 sorry`s) instances of the abstract geometric
and analytic structures in this formalization, confirming that every interface is inhabited
and non-vacuous:

1. `euclideanRiemannianManifold n`: Euclidean space `ℝ^n` as a `RiemannianManifold` with
   zero Riemann curvature, `C^2` functions, Fréchet gradient, and symmetrized Fréchet Hessian.
2. `traceCone n hn`: the Garding cone `Γ₁ = {λ ∈ ℝ^n | ∑ λ_i > 0}` as a `CurvatureCone n`.
3. `traceCurvatureFn n hn`: `Ψ(A) = tr(A)` as a `HomogeneousCurvatureFn n (traceCone n hn)`,
   with a direct algebraic proof of the 2D inverse-concavity ray inequality (Assumption 2.1).
-/

/-- Helper: concrete Euclidean local chart covering all of `ℝ^n` via the identity map. -/
noncomputable def euclideanChart (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    LocalRiemannianChart (EuclideanSpace ℝ (Fin n)) n
      (fun f x => ContDiffAt ℝ 2 f x)
      (fun f x i => fderiv ℝ f x (stdBasis i))
      (fun f x => Matrix.of fun i j =>
        (fderiv ℝ (fderiv ℝ f) x (stdBasis i) (stdBasis j) +
          fderiv ℝ (fderiv ℝ f) x (stdBasis j) (stdBasis i)) / 2)
      x₀ where
  U := Set.univ
  hU_open := isOpen_univ
  hx₀U := trivial
  V := Set.univ
  hV_open := isOpen_univ
  hV_conn := isPreconnected_univ
  φ := Homeomorph.refl _
  P := fun _ => 1
  Γ := fun _ _ _ _ => 0
  hbounds K _ _ := by
    refine ⟨1, 1, 0, zero_lt_one, zero_lt_one, le_refl 0, fun y _ => ⟨?_, ?_, ?_⟩⟩
    · intro v
      have hsum : ∑ i : Fin n, (∑ p : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) p i * v p) ^ 2 =
          ∑ i : Fin n, (v i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro p _ hpi; simp [Matrix.one_apply, hpi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum, one_pow, one_mul, EuclideanSpace.norm_sq_eq]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
    · intro p i
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · intro p q r; simp
  hpullback ξ_c y hy hξ_c := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) =>
        if hz : z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) then ξ_c z else 0) = ξ_c := by
      funext z; simp
    have hsymm : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis i) (stdBasis j) =
        fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis j) (stdBasis i) := fun i j =>
      (hξ_c.isSymmSndFDerivAt (by norm_num)).eq (stdBasis i) (stdBasis j)
    refine ⟨by simpa [hfun] using hξ_c, ?_, ?_⟩
    · intro i
      simp only [Homeomorph.refl_apply, Homeomorph.refl_symm, id_eq]
      rw [hfun, Finset.sum_eq_single i]
      · simp
      · intro p _ hpi; rw [Matrix.one_apply_ne hpi, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro i j
      simp only [Homeomorph.refl_apply, Homeomorph.refl_symm, id_eq, Matrix.of_apply, zero_mul,
        Finset.sum_const_zero, sub_zero]
      rw [hfun]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have heq := hsymm i j
          simp only [Matrix.one_apply_eq, one_mul]
          linarith
        · intro q _ hqj; rw [Matrix.one_apply_ne hqj, mul_zero, zero_mul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro p _ hpi
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [Matrix.one_apply_ne hpi, zero_mul, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Concrete `RiemannianManifold` instance for flat Euclidean space `ℝ^n`. -/
noncomputable def euclideanRiemannianManifold (n : ℕ) :
    RiemannianManifold (EuclideanSpace ℝ (Fin n)) n where
  Rm := fun _ _ _ _ _ => 0
  Rm_antisymm12 := fun _ _ _ _ _ => by simp
  Rm_antisymm34 := fun _ _ _ _ _ => by simp
  Rm_pair_symm := fun _ _ _ _ _ => rfl
  IsSmoothFun := fun f x => ContDiffAt ℝ 2 f x
  grad := fun f x i => fderiv ℝ f x (stdBasis i)
  hess := fun f x => Matrix.of fun i j =>
    (fderiv ℝ (fderiv ℝ f) x (stdBasis i) (stdBasis j) +
      fderiv ℝ (fderiv ℝ f) x (stdBasis j) (stdBasis i)) / 2
  hess_symm := fun f x => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    ring
  isSmoothFun_zero := fun _ => contDiffAt_const
  grad_zero := fun x i => by simp [fderiv_const]
  hess_zero := fun x i j => by
    simp only [Matrix.of_apply]
    have hf : (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ))) = 0 := by
      funext z; exact fderiv_const_apply (0 : ℝ)
    rw [hf]
    have hf2 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x = 0 := by
      change fderiv ℝ (fun _ => (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x = 0
      exact fderiv_const_apply _
    simp [hf2]
  chartAt := euclideanChart n

/-- The first Garding cone `Γ₁ = {λ ∈ ℝ^n | ∑ λ_i > 0}` as a concrete `CurvatureCone n`. -/
def traceCone (n : ℕ) (hn : 1 ≤ n) : CurvatureCone n where
  carrier := {lam : Fin n → ℝ | 0 < ∑ i : Fin n, lam i}
  isOpen := by
    have hcont : Continuous (fun lam : Fin n → ℝ => ∑ i : Fin n, lam i) := by fun_prop
    exact (isOpen_Ioi (a := (0 : ℝ))).preimage hcont
  convex := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have hrew : ∑ i : Fin n, (a * x i + b * y i) =
        a * (∑ i : Fin n, x i) + b * (∑ i : Fin n, y i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrew]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 : 0 < a * ∑ i, x i := mul_pos ha' hx
      have h2 : 0 ≤ b * ∑ i, y i := mul_nonneg hb (le_of_lt hy)
      linarith
  contains_pos := fun lam hpos => by
    simp only [Set.mem_ofPred_eq]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => hpos i) hne
  symm := fun lam σ hlam => by
    simp only [Set.mem_ofPred_eq, Function.comp_apply] at hlam ⊢
    rwa [Equiv.sum_comp σ lam]

/-- Concrete `HomogeneousCurvatureFn` instance for `Ψ(A) = tr(A)` on the Garding cone `Γ₁`,
satisfying all of Assumption 2.1 including normalization `Ψ(I) = n` and inverse concavity. -/
noncomputable def traceCurvatureFn (n : ℕ) (hn : 1 ≤ n) :
    HomogeneousCurvatureFn n (traceCone n hn) where
  val A := A.trace
  dA _ := 1
  d2A _ _ _ _ _ := 0
  dA_symm _ := Matrix.isHermitian_one
  pos A hA hadm := by
    simp only [traceCone, Set.mem_ofPred_eq] at hadm
    have htr : A.trace = ∑ i : Fin n, sortedEig hA i := by
      have hQ' := sortedEigenMat_mul_transpose hA
      have hdiag := rotMat_sortedEigenMat hA
      calc
        A.trace = (A * (sortedEigenMat hA * (sortedEigenMat hA)ᵀ)).trace := by rw [hQ', Matrix.mul_one]
        _ = (sortedEigenMat hA * (sortedEigenMat hA)ᵀ * A).trace := Matrix.trace_mul_comm _ _
        _ = (sortedEigenMat hA * ((sortedEigenMat hA)ᵀ * A)).trace := by rw [Matrix.mul_assoc]
        _ = ((sortedEigenMat hA)ᵀ * A * sortedEigenMat hA).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (sortedEig hA)).trace := by rw [← rotMat, hdiag]
        _ = ∑ i : Fin n, sortedEig hA i := by simp [Matrix.trace, Matrix.diag]
    rwa [htr]
  strictly_elliptic _ _ _ := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
    simp only [Matrix.one_mulVec, star_trivial, dotProduct]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  dA_diag_in_eigenframe _ Q _ hQ _ _ i j hij := by
    have h1 : rotMat Q (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simp [rotMat, hQ]
    rw [h1, Matrix.one_apply_ne hij]
  euler_one_homog A Q lam hQ hQ' hdiag _ _ := by
    have h1 : rotMat Q (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simp [rotMat, hQ]
    rw [h1]
    have htr : A.trace = ∑ i : Fin n, lam i := by
      calc
        A.trace = (A * (Q * Qᵀ)).trace := by rw [hQ', Matrix.mul_one]
        _ = (Q * Qᵀ * A).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (Qᵀ * A)).trace := by rw [Matrix.mul_assoc]
        _ = (Qᵀ * A * Q).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal lam).trace := by rw [← rotMat, hdiag]
        _ = ∑ i : Fin n, lam i := by simp [Matrix.trace, Matrix.diag]
    rw [htr]
    refine Finset.sum_congr rfl fun i _ => by simp
  normalized := by simp [Matrix.trace, Matrix.diag]
  dA_cont_eps _ _ _ _ _ := continuousAt_const
  d2A_cont_eps _ _ _ _ _ _ _ := continuousAt_const
  val_cont_eps A _ _ := by
    have hfun : (fun ε : ℝ => (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).trace) =
        fun ε => A.trace + ε * (n : ℝ) := by
      funext ε
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    rw [hfun]
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  inv_convex_ray B Q μ hQ hQ' hdiag hμ η _ r := by
    have h1 : rotMat Q (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simp [rotMat, hQ]
    have h0 : ∀ i j p q : Fin n, rotTensor4 Q (fun _ _ _ _ => (0 : ℝ)) i j p q = 0 := fun _ _ _ _ => by
      simp [rotTensor4]
    have hBtr : B.trace = ∑ i : Fin n, μ i := by
      calc
        B.trace = (B * (Q * Qᵀ)).trace := by rw [hQ', Matrix.mul_one]
        _ = (Q * Qᵀ * B).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (Qᵀ * B)).trace := by rw [Matrix.mul_assoc]
        _ = (Qᵀ * B * Q).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal μ).trace := by rw [← rotMat, hdiag]
        _ = ∑ i : Fin n, μ i := by simp [Matrix.trace, Matrix.diag]
    have hηtr : ∑ i : Fin n, ∑ j : Fin n, rotMat Q (1 : Matrix (Fin n) (Fin n) ℝ) i j * η i j =
        ∑ i : Fin n, η i i := by
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hquad_ge : ∑ i : Fin n, (η i i) ^ 2 / μ i ≤
        ∑ i : Fin n, ∑ j : Fin n, rotMat Q (1 : Matrix (Fin n) (Fin n) ℝ) i i * (η i j) ^ 2 / μ j := by
      rw [h1]
      refine Finset.sum_le_sum fun i _ => ?_
      have hterm : (η i i) ^ 2 / μ i = (1 : Matrix (Fin n) (Fin n) ℝ) i i * (η i i) ^ 2 / μ i := by simp
      rw [hterm]
      exact Finset.single_le_sum (f := fun j : Fin n => (1 : Matrix (Fin n) (Fin n) ℝ) i i * (η i j) ^ 2 / μ j)
        (fun j _ => by simp only [Matrix.one_apply_eq, one_mul]; exact div_nonneg (sq_nonneg _) (le_of_lt (hμ j)))
        (Finset.mem_univ i)
    have hsq_sum : 0 ≤ 2 * ∑ i : Fin n, (r * μ i - η i i) ^ 2 / μ i :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hμ i)))
    have hexp : 2 * ∑ i : Fin n, (r * μ i - η i i) ^ 2 / μ i =
        2 * r ^ 2 * (∑ i : Fin n, μ i) - 4 * r * (∑ i : Fin n, η i i) +
          2 * ∑ i : Fin n, (η i i) ^ 2 / μ i := by
      have hterm : ∀ i : Fin n, (r * μ i - η i i) ^ 2 / μ i =
          r ^ 2 * μ i - 2 * r * η i i + (η i i) ^ 2 / μ i := fun i => by
        have hμne : μ i ≠ 0 := ne_of_gt (hμ i)
        field_simp [hμne]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simp_rw [h0, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hBtr, hηtr]
    linarith

end CrtViscosity
