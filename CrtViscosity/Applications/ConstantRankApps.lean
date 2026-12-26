import CrtViscosity.Curvature.InverseConcave
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace CrtViscosity

/-! # Applications of the Viscosity Constant Rank Theorem (Bryan–Ivaki–Scheuer, Sections 1 & 2)

This module proves every application theorem and corollary from Sections 1 and 2 of
Paul Bryan, Mohammad N. Ivaki, and Julian Scheuer,
*Constant rank theorems for curvature problems via a viscosity approach*,
Calc. Var. PDE (2023), arXiv:2012.03867:

- **Theorem 1.2** (`theorem_1_2_homogeneous_crt`): Homogeneous CRT (`[CGM07, Thm. 1.4]`).
- **Theorem 2.2** (`theorem_2_2_lp_christoffel_minkowski` & `theorem_2_2_sphere_full_rank`):
  $L_p$-Christoffel–Minkowski on $\mathbb{H}^n$ and $\mathbb{S}^n$, plus full rank on $\mathbb{S}^n$.
- **Theorem 1.1** (`theorem_1_1_guan_ma_christoffel_minkowski`):
  Guan–Ma full rank theorem for $\sigma_k(\nabla^2 s + s g) = \phi$ on $\mathbb{S}^n$.
- **Theorem 2.4** (`theorem_2_4_nonhomogeneous_curvature` & `theorem_2_4_sphere_full_rank`):
  Non-homogeneous $\sum_{k=1}^\ell \psi_k \sigma_k = \phi$ on $\mathbb{S}^n$.
- **Theorem 2.5** (`theorem_2_5_spaceform_hypersurface`):
  Prescribed curvature $\Psi(\kappa) = f(x, s, \nu)$ on spacelike hypersurfaces in spaceforms.
- **Corollary 2.6** (`corollary_2_6_curvature_measures`):
  Curvature measures type equations in $\mathbb{R}^{n+1}$ (strict convexity).
-/

/-! ## Shared Geometric, Linearity, & Continuity Helpers -/

private theorem continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem continuousAt_finset_sum_0 {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) 0) :
    ContinuousAt (fun ε : ℝ => ∑ i ∈ s, f i ε) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t ha ih =>
    have hrew : (fun ε : ℝ => ∑ i ∈ insert a t, f i ε) = fun ε => f a ε + ∑ i ∈ t, f i ε := by
      funext ε; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Antisymmetry in slots 1–2 forces the diagonal component `R_{mmmm}` to vanish in any frame `Q`. -/
theorem rotTensor4_diag_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hanti : ∀ p q r s, R p q r s = -R q p r s) (m : Fin n) :
    rotTensor4 Q R m m m m = 0 := by
  have h : rotTensor4 Q R m m m m = -rotTensor4 Q R m m m m := by
    unfold rotTensor4
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hanti q p r s]; ring
  linarith

/-- Linearity of `rotMat` over finite sums. -/
theorem rotMat_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rotMat Q (Matrix.of fun a b => ∑ k ∈ s, A k a b) i j =
      ∑ k ∈ s, rotMat Q (A k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rotMat_apply]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    simp only [rotMat_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rotMat`. -/
theorem rotMat_const_mul {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i j : Fin n) :
    rotMat Q (Matrix.of fun a b => c * A a b) i j = c * rotMat Q A i j := by
  simp only [rotMat_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Linearity of `rotTensor3` over finite sums. -/
theorem rotTensor3_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : ι → Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) :
    rotTensor3 Q (fun a b c => ∑ r ∈ s, T r a b c) i j k =
      ∑ r ∈ s, rotTensor3 Q (T r) i j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rotTensor3]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    simp only [rotTensor3, mul_add, Finset.sum_add_distrib]

/-- Outer product `c * v_a * A_{bc}` under `rotTensor3`. -/
theorem rotTensor3_outer {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (c : ℝ)
    (m i j : Fin n) :
    rotTensor3 Q (fun a b d => v a * (c * A b d)) m i j =
      rotVec Q v m * (c * rotMat Q A i j) := by
  simp only [rotTensor3, rotVec, rotMat_apply]
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Linearity of `rotTensor4` over finite sums. -/
theorem rotTensor4_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : ι → Fin n → Fin n → Fin n → Fin n → ℝ) (i j r s' : Fin n) :
    rotTensor4 Q (fun a b c d => ∑ k ∈ s, T k a b c d) i j r s' =
      ∑ k ∈ s, rotTensor4 Q (T k) i j r s' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rotTensor4]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    simp only [rotTensor4, mul_add, Finset.sum_add_distrib]

/-- Additivity of `rotTensor4`. -/
theorem rotTensor4_add {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T₁ T₂ : Fin n → Fin n → Fin n → Fin n → ℝ) (i j r s : Fin n) :
    rotTensor4 Q (fun a b c d => T₁ a b c d + T₂ a b c d) i j r s =
      rotTensor4 Q T₁ i j r s + rotTensor4 Q T₂ i j r s := by
  simp only [rotTensor4, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rotTensor4`. -/
theorem rotTensor4_const_mul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) (i j r s : Fin n) :
    rotTensor4 Q (fun a b c' d => c * T a b c' d) i j r s = c * rotTensor4 Q T i j r s := by
  simp only [rotTensor4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Outer square `c * A_{ab} * A_{cd}` under `rotTensor4`. -/
theorem rotTensor4_outer_sq {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i j r s : Fin n) :
    rotTensor4 Q (fun a b u v => c * A a b * A u v) i j r s =
      c * rotMat Q A i j * rotMat Q A r s := by
  simp only [rotTensor4, rotMat_apply]
  have h1 : c * (∑ p, ∑ q, Q p i * Q q j * A p q) = ∑ p, ∑ q, c * (Q p i * Q q j * A p q) := by
    simp_rw [Finset.mul_sum]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Contraction of an outer square `c * M_{ij} * M_{rs}` with `η_{ij} * η_{rs}`. -/
theorem sum4_outer_sq {n : ℕ} (M η : Fin n → Fin n → ℝ) (c : ℝ) :
    ∑ i, ∑ j, ∑ r, ∑ s, c * M i j * M r s * η i j * η r s =
      c * (∑ i, ∑ j, M i j * η i j) ^ 2 := by
  symm
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Pulling a finite sum outside a 4-fold sum over `Fin n`. -/
theorem sum4_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ r, ∑ u, ∑ k ∈ s, f k i j r u) =
      ∑ k ∈ s, ∑ i, ∑ j, ∑ r, ∑ u, f k i j r u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]

/-- Pulling a finite sum outside a 2-fold sum over `Fin n`. -/
theorem sum2_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k ∈ s, f k i j) = ∑ k ∈ s, ∑ i, ∑ j, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]

/-- Non-negativity of diagonal entries of a positive semidefinite matrix in an orthonormal eigenframe. -/
theorem posSemidef_diag_nonneg {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hpsd : A.PosSemidef) (hdiag : rotMat Q A = Matrix.diagonal lam) (i : Fin n) :
    0 ≤ lam i := by
  have hrot_psd : (rotMat Q A).PosSemidef := by
    have h := hpsd.conjTranspose_mul_mul_same Q
    simpa [rotMat, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  rw [hdiag] at hrot_psd
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hrot_psd).2 (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using hq

/-- Helper: given a `HomogeneousCurvatureFn` `Ψ` and a smooth RHS function `f : M → ℝ`
with covariant derivatives `df`, `d2f`, build the `PointwiseCurvatureFn` `F(A, x) = Ψ(A) - f(x)`
with Andrews' `Φ^{ij,kl} η_{ij} η_{kl} = (2 / Ψ) (Ψ^{ij} η_{ij})^2`. -/
noncomputable def mkHomogeneousF {M : Type*} [TopologicalSpace M] {n : ℕ}
    (RM : RiemannianManifold M n) (Γ : CurvatureCone n)
    (Ψ : HomogeneousCurvatureFn n Γ)
    (f : M → ℝ) (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (hlocal_bnds : ∀ (α : SmoothSymTensor RM),
      (∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α.val x) i j| ≤ LamF) ∧
            (∀ i j r s, |Ψ.d2A (α.val x) i j r s| ≤ Mbound) ∧
            (∀ i j r s, |(2 / Ψ.val (α.val x)) * Ψ.dA (α.val x) i j * Ψ.dA (α.val x) r s| ≤ Mbound) ∧
            (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
            (∀ a b c, |α.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (α : SmoothSymTensor RM), (∀ x, Ψ.val (α.val x) - f x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s,
            rotTensor4 Q (Ψ.d2A (α.val x)) i j r s *
              rotTensor3 Q (α.deriv1 x) i j k * rotTensor3 Q (α.deriv1 x) r s k) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor4 Q (α.deriv2 x) i j k k) -
        rotMat Q (Matrix.of (d2f x)) k k = 0) :
    PointwiseCurvatureFn RM Γ where
  val A x := Ψ.val A - f x
  dA A _ := Ψ.dA A
  d2A A _ := Ψ.d2A A
  dx _ x := fun k => -(df x k)
  dxdA _ _ := fun _ _ _ => 0
  d2x _ x := fun k l => -(d2f x k l)
  Phi A _ := fun i j r s => (2 / Ψ.val A) * Ψ.dA A i j * Ψ.dA A r s
  dA_symm A _ := Ψ.dA_symm A
  strictly_elliptic A hA _ hadm := Ψ.strictly_elliptic A hA hadm
  dA_diag_in_eigenframe A Q _ lam hQ hQ' hdiag := Ψ.dA_diag_in_eigenframe A Q lam hQ hQ' hdiag
  dA_cont_eps A hA hadm _ := Ψ.dA_cont_eps A hA hadm
  d2A_cont_eps A hA hadm _ := Ψ.d2A_cont_eps A hA hadm
  Phi_cont_eps A hA hadm _ i j r s := by
    have hval := Ψ.val_cont_eps A hA hadm
    have hne : Ψ.val (A + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := by
      simpa using ne_of_gt (Ψ.pos A hA hadm)
    have hdiv : ContinuousAt (fun ε : ℝ => 2 / Ψ.val (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ))) 0 :=
      continuousAt_const.div hval hne
    exact (hdiv.mul (Ψ.dA_cont_eps A hA hadm i j)).mul (Ψ.dA_cont_eps A hA hadm r s)
  local_bounds α hadm x₀ := by
    obtain ⟨U, hUo, hx₀, lamF, LamF, Mb, h1, h2, h3, hU⟩ := hlocal_bnds α hadm x₀
    refine ⟨U, hUo, hx₀, lamF, LamF, Mb, h1, h2, h3, fun x hx => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hU x hx
    exact ⟨a1, a2, a3, a4, fun _ _ _ => by simpa using h3, a5, a6⟩
  phi_inverse_concave B Q _ μ hQ hQ' hdiag hμ η hη := by
    have hB : B.IsHermitian := by
      have hB_eq : B = Q * Matrix.diagonal μ * Qᵀ := by
        calc
          B = 1 * B * 1 := by simp
          _ = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQ']
          _ = Q * (Qᵀ * B * Q) * Qᵀ := by simp [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal μ * Qᵀ := by rw [← rotMat, hdiag]
      rw [hB_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hand := andrews_inverse_concavity Ψ B Q hB μ hQ hQ' hdiag hμ η hη
    have hPhi_eq :
        ∑ i, ∑ j, ∑ r, ∑ s,
          rotTensor4 Q (fun a b c d => (2 / Ψ.val B) * Ψ.dA B a b * Ψ.dA B c d) i j r s * η i j * η r s =
        (2 / Ψ.val B) * (∑ i, ∑ j, rotMat Q (Ψ.dA B) i j * η i j) ^ 2 := by
      simp_rw [rotTensor4_outer_sq]
      exact sum4_outer_sq (rotMat Q (Ψ.dA B)) η (2 / Ψ.val B)
    rw [hPhi_eq]
    exact hand
  pde_deriv2 α hpde x Q hQ hQ' k := by
    have h := hpde_d2 α hpde x Q hQ hQ' k
    have hdxdA0 : ∀ i j : Fin n, rotTensor3 Q (fun _ _ _ => (0 : ℝ)) k i j = 0 := fun i j => by
      simp [rotTensor3]
    have hd2x_neg : rotMat Q (Matrix.of fun a b => -(d2f x a b)) k k =
        -rotMat Q (Matrix.of (d2f x)) k k := by
      simp only [rotMat_apply, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
    simp_rw [hdxdA0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hd2x_neg]
    linarith

/-- Helper: positive-definite matrix at some point + constant kernel dimension implies positive
definiteness (`PosDef`, i.e., `dim ker = 0`) everywhere on `M`. -/
theorem posDef_everywhere_of_const_ker {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {α : SmoothSymTensor RM}
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hconst : ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))))
    {y₀ : M} (hy₀ : (α.val y₀).PosDef) :
    ∀ x : M, (α.val x).PosDef := by
  have hker_y0 : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y₀))) = 0 := by
    rw [finrank_ker_eq_card_zero_eigs (α.val_symm y₀), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hpos : 0 < sortedEig (α.val_symm y₀) i := by
      simpa [sortedEig] using hy₀.eigenvalues_pos (sortedPerm (α.val_symm y₀) i)
    exact ne_of_gt hpos
  intro x
  have hker_x : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) = 0 := by
    rw [hconst x y₀, hker_y0]
  rw [finrank_ker_eq_card_zero_eigs (α.val_symm x), Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hker_x
  rw [(α.val_symm x).posDef_iff_eigenvalues_pos]
  intro i
  let j := (sortedPerm (α.val_symm x)).symm i
  have hne : sortedEig (α.val_symm x) j ≠ 0 := hker_x (Finset.mem_univ j)
  have hnn : 0 ≤ sortedEig (α.val_symm x) j := posSemidef_sortedEig_nonneg (hpsd x) j
  have hpos : 0 < sortedEig (α.val_symm x) j := lt_of_le_of_ne hnn (Ne.symm hne)
  simpa [sortedEig, j] using hpos

/-- Compactness lemma for spherical Hessians `r_{𝕊^n}[s] = ∇^2 s + s g`:
if `M` is compact and nonempty, `s > 0` is continuous, and at any global minimum `y₀` of `s`
the Hessian `∇^2 s(y₀)` is positive semidefinite, then `r_{𝕊^n}[s](y₀)` is positive definite. -/
theorem exists_posDef_of_compact_sphere_hess {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] {n : ℕ}
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM)
    (s : M → ℝ) (hs_cont : Continuous s) (hs_pos : ∀ x, 0 < s x)
    (d2s : M → Matrix (Fin n) (Fin n) ℝ)
    (hα_eq : ∀ x, α.val x = d2s x + s x • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hmin_hess : ∀ y₀ : M, IsMinOn s Set.univ y₀ → (d2s y₀).PosSemidef) :
    ∃ y₀ : M, (α.val y₀).PosDef := by
  obtain ⟨y₀, _, hy₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hs_cont.continuousOn
  refine ⟨y₀, ?_⟩
  have hpsd_H : (d2s y₀).PosSemidef := hmin_hess y₀ hy₀_min
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨α.val_symm y₀, fun v hv => ?_⟩
  rw [hα_eq y₀, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ star v ⬝ᵥ (d2s y₀ *ᵥ v) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_H).2 v
  have h2 : 0 < star v ⬝ᵥ v := by
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [star_trivial, dotProduct]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have h3 : 0 < s y₀ * (star v ⬝ᵥ v) := mul_pos (hs_pos y₀) h2
  linarith

/-- Helper: evaluate `omegaF` for `mkHomogeneousF` in an orthonormal eigenframe `Q` of `α(x)`. -/
private theorem omegaF_mkHomogeneousF_eval {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    (α : SmoothSymTensor RM)
    (f : M → ℝ) (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α'.val x) i j| ≤ LamF) ∧
            (∀ i j r s, |Ψ.d2A (α'.val x) i j r s| ≤ Mbound) ∧
            (∀ i j r s, |(2 / Ψ.val (α'.val x)) * Ψ.dA (α'.val x) i j * Ψ.dA (α'.val x) r s| ≤ Mbound) ∧
            (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM), (∀ x, Ψ.val (α'.val x) - f x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s,
            rotTensor4 Q (Ψ.d2A (α'.val x)) i j r s *
              rotTensor3 Q (α'.deriv1 x) i j k * rotTensor3 Q (α'.deriv1 x) r s k) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α'.val x)) i j * rotTensor4 Q (α'.deriv2 x) i j k k) -
        rotMat Q (Matrix.of (d2f x)) k k = 0)
    (x : M) (hΨ_eq : Ψ.val (α.val x) = f x)
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (hdiag : rotMat Q (α.val x) = Matrix.diagonal lam)
    (m : Fin n)
    (hpde_d1_m : ∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor3 Q (α.deriv1 x) i j m =
      rotVec Q (df x) m) :
    omegaF (mkHomogeneousF RM Γ Ψ f df d2f hlocal_bnds hpde_d2) (α.val x) Q x
      (fun a b => rotTensor3 Q (α.deriv1 x) a b m) m =
    2 * (f x)⁻¹ * (rotVec Q (df x) m) ^ 2 - rotMat Q (Matrix.of (d2f x)) m m +
      ∑ i : Fin n, rotMat Q (Ψ.dA (α.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m := by
  let F := mkHomogeneousF RM Γ Ψ f df d2f hlocal_bnds hpde_d2
  have hF1_diag : ∀ i j : Fin n, i ≠ j → rotMat Q (Ψ.dA (α.val x)) i j = 0 :=
    Ψ.dA_diag_in_eigenframe (α.val x) Q lam hQ hQ' hdiag
  have hPhi_val :
      ∑ i, ∑ j, ∑ r, ∑ s,
        rotTensor4 Q (F.Phi (α.val x) x) i j r s *
          rotTensor3 Q (α.deriv1 x) i j m * rotTensor3 Q (α.deriv1 x) r s m =
      2 * (f x)⁻¹ * (rotVec Q (df x) m) ^ 2 := by
    have hfac : ∀ i j r s : Fin n,
        rotTensor4 Q (F.Phi (α.val x) x) i j r s =
        (2 / f x) * rotMat Q (Ψ.dA (α.val x)) i j * rotMat Q (Ψ.dA (α.val x)) r s := fun i j r s => by
      change rotTensor4 Q (fun a b c d => (2 / Ψ.val (α.val x)) * Ψ.dA (α.val x) a b * Ψ.dA (α.val x) c d) i j r s = _
      rw [hΨ_eq, rotTensor4_outer_sq]
    simp_rw [hfac]
    rw [sum4_outer_sq (rotMat Q (Ψ.dA (α.val x))) (fun i j => rotTensor3 Q (α.deriv1 x) i j m) (2 / f x),
      hpde_d1_m, div_eq_mul_inv]
  have hd2x_val : rotMat Q (Matrix.of (F.d2x (α.val x) x)) m m =
      -rotMat Q (Matrix.of (d2f x)) m m := by
    simp only [F, mkHomogeneousF, rotMat_apply, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
  have hdxdA_val : ∑ i, ∑ j, rotTensor3 Q (F.dxdA (α.val x) x) m i j *
      rotTensor3 Q (α.deriv1 x) i j m = 0 := by
    simp [F, mkHomogeneousF, rotTensor3]
  have hcurv_eq :
      ∑ i, ∑ j, ∑ p, rotMat Q (F.dA (α.val x) x) i j * rotMat Q (α.val x) p i *
        rotTensor4 Q (RM.Rm x) p m j m =
      ∑ i : Fin n, rotMat Q (Ψ.dA (α.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag, Finset.sum_eq_single i]
      · simp [F, mkHomogeneousF]
      · intro p _ hp; simp [hp]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro j _ hj
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : rotMat Q (F.dA (α.val x) x) i j = 0 := hF1_diag i j hj.symm
      simp [h0]
    · intro h; exact (h (Finset.mem_univ i)).elim
  change (∑ i, ∑ j, ∑ r, ∑ s,
      rotTensor4 Q (F.Phi (α.val x) x) i j r s *
        rotTensor3 Q (α.deriv1 x) i j m * rotTensor3 Q (α.deriv1 x) r s m) +
    rotMat Q (Matrix.of (F.d2x (α.val x) x)) m m +
    2 * (∑ i, ∑ j, rotTensor3 Q (F.dxdA (α.val x) x) m i j * rotTensor3 Q (α.deriv1 x) i j m) +
    ∑ i, ∑ j, ∑ p, rotMat Q (F.dA (α.val x) x) i j * rotMat Q (α.val x) p i *
      rotTensor4 Q (RM.Rm x) p m j m = _
  rw [hPhi_val, hd2x_val, hdxdA_val, hcurv_eq]
  ring

/-! ## Theorem 1.2: Homogeneous Constant Rank Theorem (`[CGM07, Thm. 1.4]`) -/

/-- **Bryan–Ivaki–Scheuer Theorem 1.2 (Homogeneous CRT, Caffarelli–Guan–Ma [CGM07, Thm. 1.4])**:
Suppose `α` is a Codazzi, non-negative, `Γ`-admissible symmetric `2`-tensor on a connected
Riemannian manifold `(M, g, ∇)` with sectional curvature bounded below by `τ(x)`, satisfying
`Ψ(α, g) = f > 0` where `Ψ` is one-homogeneous, inverse concave, and strictly elliptic
(Assumption 2.1), and `∇^2(f⁻¹) + τ f⁻¹ g ≥ 0`.
Then `α` has **constant rank** on `M`. -/
theorem theorem_1_2_homogeneous_crt {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (f : M → ℝ) (hf_pos : ∀ x, 0 < f x)
    (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (hpde : ∀ x, Ψ.val (α.val x) = f x)
    (hpde_d1 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      ∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor3 Q (α.deriv1 x) i j m = rotVec Q (df x) m)
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM), (∀ x, Ψ.val (α'.val x) - f x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s,
            rotTensor4 Q (Ψ.d2A (α'.val x)) i j r s *
              rotTensor3 Q (α'.deriv1 x) i j k * rotTensor3 Q (α'.deriv1 x) r s k) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α'.val x)) i j * rotTensor4 Q (α'.deriv2 x) i j k k) -
        rotMat Q (Matrix.of (d2f x)) k k = 0)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α'.val x) i j| ≤ LamF) ∧
            (∀ i j r s, |Ψ.d2A (α'.val x) i j r s| ≤ Mbound) ∧
            (∀ i j r s, |(2 / Ψ.val (α'.val x)) * Ψ.dA (α'.val x) i j * Ψ.dA (α'.val x) r s| ≤ Mbound) ∧
            (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (τ : M → ℝ)
    (hτ_loc_bnd : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ Mτ : ℝ, 0 ≤ Mτ ∧ ∀ x ∈ U, |τ x| ≤ Mτ)
    (hsec_lb : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → τ x ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (hinv_conv : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ -(f x)⁻¹ ^ 2 * rotMat Q (Matrix.of (d2f x)) m m +
          2 * (f x)⁻¹ ^ 3 * (rotVec Q (df x) m) ^ 2 + τ x * (f x)⁻¹) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) := by
  let F := mkHomogeneousF RM Γ Ψ f df d2f hlocal_bnds hpde_d2
  refine theorem_1_5_nonhomogeneous_crt F α hcod hpsd hadm (fun x => by simp [F, mkHomogeneousF, hpde x]) ?_
  intro x₀
  obtain ⟨U₁, hU₁o, hx₀₁, lamF, LamF, Mb, hlamF, hLamF, hMb, hU₁⟩ := hlocal_bnds α hadm x₀
  obtain ⟨U₂, hU₂o, hx₀₂, Mτ, hMτ, hU₂⟩ := hτ_loc_bnd x₀
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hx₀₁, hx₀₂⟩, Mτ * ((n : ℝ) ^ 2 * LamF), by positivity, ?_⟩
  intro x ⟨hx₁, hx₂⟩ Q lam hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _⟩ := hU₁ x hx₁
  have hτ_bnd : |τ x| ≤ Mτ := hU₂ x hx₂
  have hΨ_eq : Ψ.val (α.val x) = f x := hpde x
  have hfpos : 0 < f x := hf_pos x
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (Ψ.dA (α.val x)) i i ∧
      rotMat Q (Ψ.dA (α.val x)) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := posSemidef_diag_nonneg (hpsd x) hdiag
  have homega_eq := omegaF_mkHomogeneousF_eval Ψ α f df d2f hlocal_bnds hpde_d2
    x hΨ_eq Q lam hQ hQ' hdiag m (hpde_d1 x Q hQ hQ' m)
  have hRm_mm : rotTensor4 Q (RM.Rm x) m m m m = 0 :=
    rotTensor4_diag_zero Q (RM.Rm x) (RM.Rm_antisymm12 x) m
  have hcurv_lb :
      ∑ i : Fin n, rotMat Q (Ψ.dA (α.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m ≥
      τ x * f x - τ x * rotMat Q (Ψ.dA (α.val x)) m m * lam m := by
    have heuler : ∑ i : Fin n, rotMat Q (Ψ.dA (α.val x)) i i * lam i = f x := by
      rw [← hΨ_eq]
      exact Ψ.euler_one_homog (α.val x) Q lam hQ hQ' hdiag (α.val_symm x) (hadm x)
    have hsplit : τ x * f x - τ x * rotMat Q (Ψ.dA (α.val x)) m m * lam m =
        ∑ i : Fin n, if i = m then 0 else τ x * (rotMat Q (Ψ.dA (α.val x)) i i * lam i) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
        ext i; simp [Finset.mem_erase]
      rw [hcompl, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ m), heuler]
      ring
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases him : i = m
    · subst him; simp [hRm_mm]
    · simp only [him, ↓reduceIte]
      have hsec := hsec_lb x Q hQ hQ' i m him
      have hnn : 0 ≤ rotMat Q (Ψ.dA (α.val x)) i i * lam i :=
        mul_nonneg (le_trans (le_of_lt hlamF) (hF1_bnds i).1) (hlam_nn i)
      have hmul := mul_le_mul_of_nonneg_left hsec hnn
      linarith
  have htau_psi_bnd :
      -(Mτ * ((n : ℝ) ^ 2 * LamF)) * lam m ≤ -(τ x * rotMat Q (Ψ.dA (α.val x)) m m * lam m) := by
    have h1 : τ x ≤ Mτ := (abs_le.mp hτ_bnd).2
    have h2 : 0 ≤ rotMat Q (Ψ.dA (α.val x)) m m := le_trans (le_of_lt hlamF) (hF1_bnds m).1
    have h3 : rotMat Q (Ψ.dA (α.val x)) m m ≤ (n : ℝ) ^ 2 * LamF := (hF1_bnds m).2
    have h4 : τ x * rotMat Q (Ψ.dA (α.val x)) m m ≤ Mτ * ((n : ℝ) ^ 2 * LamF) := by
      calc
        τ x * rotMat Q (Ψ.dA (α.val x)) m m ≤ Mτ * rotMat Q (Ψ.dA (α.val x)) m m :=
          mul_le_mul_of_nonneg_right h1 h2
        _ ≤ Mτ * ((n : ℝ) ^ 2 * LamF) := mul_le_mul_of_nonneg_left h3 hMτ
    have h5 := mul_le_mul_of_nonneg_right h4 (hlam_nn m)
    linarith
  have hinv_ge0 : 0 ≤ 2 * (f x)⁻¹ * (rotVec Q (df x) m) ^ 2 -
      rotMat Q (Matrix.of (d2f x)) m m + τ x * f x := by
    have h1 := hinv_conv x Q hQ hQ' m
    have h2 := inv_hess_identity (f := f x) (f1 := rotVec Q (df x) m)
      (f2 := rotMat Q (Matrix.of (d2f x)) m m) (τ := τ x) (ne_of_gt hfpos)
    have h3 : 0 ≤ (f x) ^ 2 * (-(f x)⁻¹ ^ 2 * rotMat Q (Matrix.of (d2f x)) m m +
        2 * (f x)⁻¹ ^ 3 * (rotVec Q (df x) m) ^ 2 + τ x * (f x)⁻¹) :=
      mul_nonneg (sq_nonneg _) h1
    linarith
  have hdrop_sqrt : -(Mτ * ((n : ℝ) ^ 2 * LamF)) *
      (lam m + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) m m a) ^ 2)) ≤
      -(Mτ * ((n : ℝ) ^ 2 * LamF)) * lam m := by
    have : 0 ≤ (Mτ * ((n : ℝ) ^ 2 * LamF)) *
        Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) m m a) ^ 2) := by positivity
    linarith
  change omegaF (mkHomogeneousF RM Γ Ψ f df d2f hlocal_bnds hpde_d2) (α.val x) Q x _ m ≥ _
  rw [homega_eq]
  linarith

/-! ## Theorem 2.2: $L_p$-Christoffel–Minkowski Type Equations on $\mathbb{H}^n$ and $\mathbb{S}^n$ -/

/-- Exact power-rewriting lemma for Theorem 2.2:
if `s > 0`, `φ > 0`, `Ψval > 0`, `k ≥ 1`, and `s^(1 - p) * Ψval^k = φ`, then
`Ψval = φ^(1/k) * s^(q - 1)` where `q = (p + k - 1) / k`. -/
theorem lp_cm_pde_equiv {k : ℕ} (hk : 1 ≤ k) {p s φ Ψval : ℝ}
    (hs : 0 < s) (hφ : 0 < φ) (hΨ : 0 < Ψval)
    (hpde : s ^ (1 - p) * Ψval ^ k = φ) :
    Ψval = φ ^ ((1 : ℝ) / (k : ℝ)) * s ^ ((p + (k : ℝ) - 1) / (k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hΨk : Ψval ^ (k : ℝ) = φ * s ^ (p - 1) := by
    rw [Real.rpow_natCast]
    have hmul : s ^ (p - 1) * (s ^ (1 - p) * Ψval ^ k) = s ^ (p - 1) * φ := by rw [hpde]
    have hcancel : s ^ (p - 1) * s ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hs]
      have : (p - 1) + (1 - p) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : s ^ (p - 1) * (s ^ (1 - p) * Ψval ^ k) = Ψval ^ k := by
      rw [← mul_assoc, hcancel, one_mul]
    linarith
  calc
    Ψval = (Ψval ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_mul (le_of_lt hΨ)]
          have : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_ne]
          rw [this, Real.rpow_one]
    _ = (φ * s ^ (p - 1)) ^ ((1 : ℝ) / (k : ℝ)) := by rw [hΨk]
    _ = φ ^ ((1 : ℝ) / (k : ℝ)) * (s ^ (p - 1)) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.mul_rpow (le_of_lt hφ) (le_of_lt (Real.rpow_pos_of_pos hs _))
    _ = φ ^ ((1 : ℝ) / (k : ℝ)) * s ^ ((p + (k : ℝ) - 1) / (k : ℝ) - 1) := by
          rw [← Real.rpow_mul (le_of_lt hs)]
          congr 2
          field_simp [hk_ne]
          ring

/-- RHS shorthand `f = φ^(1/k) * s^((p + k - 1)/k - 1)` for Theorem 2.2. -/
noncomputable def lpCmRHS {M : Type*} (k : ℕ) (p : ℝ) (φ s : M → ℝ) (x : M) : ℝ :=
  (φ x) ^ ((1 : ℝ) / (k : ℝ)) * (s x) ^ ((p + (k : ℝ) - 1) / (k : ℝ) - 1)

/-- **Bryan–Ivaki–Scheuer Theorem 2.2 ($L_p$-Christoffel–Minkowski Type Equations,
`FRT for p-CM`)**:
On a connected constant-curvature space `(M, g, ∇)` with curvature `τM ∈ {-1, 1}`
(modeling `ℍ^n` for `τM = -1` and `𝕊^n` for `τM = 1`), let `Ψ` satisfy Assumption 2.1,
`k ≥ 1`, `p ≠ 0`, and `0 < φ, s` smooth such that `r_M[s] = τM ∇^2 s + s g ≥ 0` is Codazzi,
`Γ`-admissible, and satisfies `s^(1 - p) * Ψ(r_M[s])^k = φ`.
If either (`τM = -1` and `p + k - 1 < 0`) or (`τM = 1` and `p ≥ 1`), and
`r_M[φ^(-1 / (p + k - 1))] ≥ 0`, then `r_M[s]` has **constant rank** on `M`. -/
theorem theorem_2_2_lp_christoffel_minkowski {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {n : ℕ} {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    {k : ℕ} (hk : 1 ≤ k) {p τM : ℝ}
    (hcases : (τM = -1 ∧ p + (k : ℝ) - 1 < 0) ∨ (τM = 1 ∧ 1 ≤ p))
    (hsec : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → τM ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (s φ : M → ℝ) (hs_cont : Continuous s) (hφ_cont : Continuous φ)
    (hs_pos : ∀ x, 0 < s x) (hφ_pos : ∀ x, 0 < φ x)
    (ds : M → Fin n → ℝ) (d2s : M → Fin n → Fin n → ℝ)
    (du : M → Fin n → ℝ) (d2u : M → Fin n → Fin n → ℝ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hα_rM : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (α.val x) = Matrix.diagonal lam →
      ∀ m : Fin n, lam m = τM * rotMat Q (Matrix.of (d2s x)) m m + s x)
    (hpde : ∀ x, (s x) ^ (1 - p) * (Ψ.val (α.val x)) ^ k = φ x)
    (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (hdf_eq : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
      let u := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      let sq1 := (s x) ^ (q - 1)
      rotVec Q (df x) m =
        rotVec Q (du x) m * sq1 + (q - 1) * u * sq1 * (rotVec Q (ds x) m / s x))
    (hd2f_eq : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
      let u := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      let sq1 := (s x) ^ (q - 1)
      rotMat Q (Matrix.of (d2f x)) m m =
        rotMat Q (Matrix.of (d2u x)) m m * sq1 +
        2 * (q - 1) * rotVec Q (du x) m * sq1 * (rotVec Q (ds x) m / s x) +
        (q - 1) * u * sq1 * (rotMat Q (Matrix.of (d2s x)) m m / s x) +
        (q - 1) * (q - 2) * u * sq1 * (rotVec Q (ds x) m / s x) ^ 2)
    (hpde_d1 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      ∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor3 Q (α.deriv1 x) i j m = rotVec Q (df x) m)
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM), (∀ x, Ψ.val (α'.val x) - lpCmRHS k p φ s x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s',
            rotTensor4 Q (Ψ.d2A (α'.val x)) i j r s' *
              rotTensor3 Q (α'.deriv1 x) i j m * rotTensor3 Q (α'.deriv1 x) r s' m) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α'.val x)) i j * rotTensor4 Q (α'.deriv2 x) i j m m) -
        rotMat Q (Matrix.of (d2f x)) m m = 0)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α'.val x) i j| ≤ LamF) ∧
            (∀ i j r s', |Ψ.d2A (α'.val x) i j r s'| ≤ Mbound) ∧
            (∀ i j r s', |(2 / Ψ.val (α'.val x)) * Ψ.dA (α'.val x) i j * Ψ.dA (α'.val x) r s'| ≤ Mbound) ∧
            (∀ i j r l, |RM.Rm x i j r l| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (hr_phi_nonneg : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
      let u := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      let v := u ^ (-(1 / q))
      0 ≤ τM * (-(1 / q) * v * (rotMat Q (Matrix.of (d2u x)) m m / u) +
          (1 / q) * (1 / q + 1) * v * (rotVec Q (du x) m / u) ^ 2) + v) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) := by
  let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ2 : τM ^ 2 = 1 := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hq_sign : (τM = 1 ∧ 0 < q) ∨ (τM = -1 ∧ q < 0) := by
    rcases hcases with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
    · right; exact ⟨rfl, div_neg_of_neg_of_pos hlt hk_pos⟩
    · left; exact ⟨rfl, div_pos (by linarith) hk_pos⟩
  have hq_ne : q ≠ 0 := by
    rcases hq_sign with ⟨_, h⟩ | ⟨_, h⟩
    · exact ne_of_gt h
    · exact ne_of_lt h
  have hq_ratio_nn : 0 ≤ (q - 1) / q := by
    rcases hcases with ⟨_, hlt⟩ | ⟨_, hge⟩
    · have hqneg : q < 0 := div_neg_of_neg_of_pos hlt hk_pos
      exact div_nonneg_of_nonpos (by linarith) (le_of_lt hqneg)
    · have hqge1 : 1 ≤ q := by rw [le_div_iff₀ hk_pos]; linarith
      exact div_nonneg (by linarith) (by linarith)
  have hpde_f : ∀ x, Ψ.val (α.val x) = lpCmRHS k p φ s x := fun x =>
    lp_cm_pde_equiv hk (hs_pos x) (hφ_pos x) (Ψ.pos (α.val x) (α.val_symm x) (hadm x)) (hpde x)
  let F := mkHomogeneousF RM Γ Ψ (lpCmRHS k p φ s) df d2f hlocal_bnds hpde_d2
  refine theorem_1_5_nonhomogeneous_crt F α hcod hpsd hadm
    (fun x => by simp [F, mkHomogeneousF, hpde_f x]) ?_
  intro x₀
  obtain ⟨U₁, hU₁o, hx₀₁, lamF, LamF, Mb, hlamF, hLamF, hMb, hU₁⟩ := hlocal_bnds α hadm x₀
  have hfs_cont : Continuous (fun x => lpCmRHS k p φ s x * (s x)⁻¹) := by
    have h1 : Continuous (fun x => (φ x) ^ ((1 : ℝ) / (k : ℝ))) :=
      hφ_cont.rpow_const fun x => Or.inl (ne_of_gt (hφ_pos x))
    have h2 : Continuous (fun x => (s x) ^ (q - 1)) :=
      hs_cont.rpow_const fun x => Or.inl (ne_of_gt (hs_pos x))
    have h3 : Continuous (fun x => (s x)⁻¹) := hs_cont.inv₀ fun x => ne_of_gt (hs_pos x)
    exact (h1.mul h2).mul h3
  let Mfs : ℝ := lpCmRHS k p φ s x₀ * (s x₀)⁻¹ + 1
  have hMfs_nn : 0 ≤ Mfs := by
    have h1 : 0 < (φ x₀) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos (hφ_pos x₀) _
    have h2 : 0 < (s x₀) ^ (q - 1) := Real.rpow_pos_of_pos (hs_pos x₀) _
    have h3 : 0 < (s x₀)⁻¹ := inv_pos.mpr (hs_pos x₀)
    have : 0 < lpCmRHS k p φ s x₀ * (s x₀)⁻¹ := mul_pos (mul_pos h1 h2) h3
    linarith
  let U₂ : Set M := {x : M | lpCmRHS k p φ s x * (s x)⁻¹ < Mfs}
  have hU₂o : IsOpen U₂ := isOpen_Iio.preimage hfs_cont
  have hx₀₂ : x₀ ∈ U₂ := by simp [U₂, Mfs]
  let cω : ℝ := |τM| * ((n : ℝ) ^ 2 * LamF) + |τM * (q - 1)| * Mfs
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hx₀₁, hx₀₂⟩, cω, by positivity, ?_⟩
  intro x ⟨hx₁, hx₂⟩ Q lam hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _⟩ := hU₁ x hx₁
  have hfs_lt : lpCmRHS k p φ s x * (s x)⁻¹ < Mfs := hx₂
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (Ψ.dA (α.val x)) i i ∧
      rotMat Q (Ψ.dA (α.val x)) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := posSemidef_diag_nonneg (hpsd x) hdiag
  have homega_eq := omegaF_mkHomogeneousF_eval Ψ α (lpCmRHS k p φ s) df d2f hlocal_bnds hpde_d2
    x (hpde_f x) Q lam hQ hQ' hdiag m (hpde_d1 x Q hQ hQ' m)
  have hRm_mm : rotTensor4 Q (RM.Rm x) m m m m = 0 :=
    rotTensor4_diag_zero Q (RM.Rm x) (RM.Rm_antisymm12 x) m
  have hcurv_lb :
      ∑ i : Fin n, rotMat Q (Ψ.dA (α.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m ≥
      τM * lpCmRHS k p φ s x - τM * rotMat Q (Ψ.dA (α.val x)) m m * lam m := by
    have heuler : ∑ i : Fin n, rotMat Q (Ψ.dA (α.val x)) i i * lam i = lpCmRHS k p φ s x := by
      rw [← hpde_f x]
      exact Ψ.euler_one_homog (α.val x) Q lam hQ hQ' hdiag (α.val_symm x) (hadm x)
    have hsplit : τM * lpCmRHS k p φ s x - τM * rotMat Q (Ψ.dA (α.val x)) m m * lam m =
        ∑ i : Fin n, if i = m then 0 else τM * (rotMat Q (Ψ.dA (α.val x)) i i * lam i) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
        ext i; simp [Finset.mem_erase]
      rw [hcompl, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ m), heuler]
      ring
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases him : i = m
    · subst him; simp [hRm_mm]
    · simp only [him, ↓reduceIte]
      have hsec' := hsec x Q hQ hQ' i m him
      have hnn : 0 ≤ rotMat Q (Ψ.dA (α.val x)) i i * lam i :=
        mul_nonneg (le_trans (le_of_lt hlamF) (hF1_bnds i).1) (hlam_nn i)
      have hmul := mul_le_mul_of_nonneg_left hsec' hnn
      linarith
  let u : ℝ := (φ x) ^ ((1 : ℝ) / (k : ℝ))
  let sq1 : ℝ := (s x) ^ (q - 1)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (hφ_pos x) _
  have hsq1_pos : 0 < sq1 := Real.rpow_pos_of_pos (hs_pos x) _
  have hf_pos : 0 < lpCmRHS k p φ s x := mul_pos hu_pos hsq1_pos
  have hid := lp_cm_identity (τ := τM) (q := q) (u := u) (s := s x)
    (u1 := rotVec Q (du x) m) (u2 := rotMat Q (Matrix.of (d2u x)) m m)
    (s1 := rotVec Q (ds x) m) (s2 := rotMat Q (Matrix.of (d2s x)) m m)
    hτ2 hq_ne (ne_of_gt hu_pos) (ne_of_gt (hs_pos x)) sq1 (ne_of_gt hsq1_pos)
  dsimp only at hid
  rw [← hdf_eq x Q hQ hQ' m, ← hd2f_eq x Q hQ hQ' m] at hid
  have hconv_term : 0 ≤ τM * q * u + ((q + 1) / q) * ((rotVec Q (du x) m) ^ 2 / u) -
      rotMat Q (Matrix.of (d2u x)) m m :=
    lp_cm_convexity_sign hq_sign hu_pos (Real.rpow_pos_of_pos hu_pos _) (hr_phi_nonneg x Q hQ hQ' m)
  have hterm1 : 0 ≤ (τM * q * u + ((q + 1) / q) * ((rotVec Q (du x) m) ^ 2 / u) -
      rotMat Q (Matrix.of (d2u x)) m m) * sq1 :=
    mul_nonneg hconv_term (le_of_lt hsq1_pos)
  have hterm2 : 0 ≤ ((q - 1) / q) * (rotVec Q (du x) m / u + q * rotVec Q (ds x) m / s x) ^ 2 * lpCmRHS k p φ s x :=
    mul_nonneg (mul_nonneg hq_ratio_nn (sq_nonneg _)) (le_of_lt hf_pos)
  have hr_eq : τM * rotMat Q (Matrix.of (d2s x)) m m + s x = lam m := (hα_rM x Q lam hQ hQ' hdiag m).symm
  have hterm3 : τM * (q - 1) * lpCmRHS k p φ s x * (s x)⁻¹ * (τM * rotMat Q (Matrix.of (d2s x)) m m + s x) ≤
      (|τM * (q - 1)| * Mfs) * lam m := by
    rw [hr_eq]
    have h1 : τM * (q - 1) ≤ |τM * (q - 1)| := le_abs_self _
    have hfs_nn : 0 ≤ lpCmRHS k p φ s x * (s x)⁻¹ :=
      mul_nonneg (le_of_lt hf_pos) (inv_nonneg.mpr (le_of_lt (hs_pos x)))
    have h2 : (τM * (q - 1)) * (lpCmRHS k p φ s x * (s x)⁻¹) ≤ |τM * (q - 1)| * Mfs :=
      calc
        (τM * (q - 1)) * (lpCmRHS k p φ s x * (s x)⁻¹) ≤ |τM * (q - 1)| * (lpCmRHS k p φ s x * (s x)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 hfs_nn
        _ ≤ |τM * (q - 1)| * Mfs := mul_le_mul_of_nonneg_left (le_of_lt hfs_lt) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right h2 (hlam_nn m)
    linarith
  have htau_psi_bnd :
      -(|τM| * ((n : ℝ) ^ 2 * LamF)) * lam m ≤ -(τM * rotMat Q (Ψ.dA (α.val x)) m m * lam m) := by
    have h1 : τM ≤ |τM| := le_abs_self _
    have h2 : 0 ≤ rotMat Q (Ψ.dA (α.val x)) m m := le_trans (le_of_lt hlamF) (hF1_bnds m).1
    have h3 : rotMat Q (Ψ.dA (α.val x)) m m ≤ (n : ℝ) ^ 2 * LamF := (hF1_bnds m).2
    have h4 : τM * rotMat Q (Ψ.dA (α.val x)) m m ≤ |τM| * ((n : ℝ) ^ 2 * LamF) := by
      calc
        τM * rotMat Q (Ψ.dA (α.val x)) m m ≤ |τM| * rotMat Q (Ψ.dA (α.val x)) m m :=
          mul_le_mul_of_nonneg_right h1 h2
        _ ≤ |τM| * ((n : ℝ) ^ 2 * LamF) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right h4 (hlam_nn m)
    linarith
  have hdrop_sqrt : -cω * (lam m + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) m m a) ^ 2)) ≤
      -cω * lam m := by
    have : 0 ≤ cω * Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) m m a) ^ 2) := by positivity
    linarith
  change omegaF (mkHomogeneousF RM Γ Ψ (lpCmRHS k p φ s) df d2f hlocal_bnds hpde_d2) (α.val x) Q x _ m ≥ _
  rw [homega_eq]
  have hlet_eq : u * sq1 = lpCmRHS k p φ s x := rfl
  rw [hlet_eq] at hid
  simp only [cω] at hdrop_sqrt ⊢
  linarith

/-- Second half of **Bryan–Ivaki–Scheuer Theorem 2.2**: on compact `𝕊^n` (`τM = 1`, `p ≥ 1`),
`r_{𝕊^n}[s]` is strictly positive definite everywhere! -/
theorem theorem_2_2_sphere_full_rank {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [CompactSpace M] [Nonempty M]
    {n : ℕ} {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    (hsec : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (s φ : M → ℝ) (hs_cont : Continuous s) (hφ_cont : Continuous φ)
    (hs_pos : ∀ x, 0 < s x) (hφ_pos : ∀ x, 0 < φ x)
    (ds : M → Fin n → ℝ) (d2s : M → Fin n → Fin n → ℝ)
    (hmin_hess : ∀ y₀ : M, IsMinOn s Set.univ y₀ → (Matrix.of (d2s y₀)).PosSemidef)
    (du : M → Fin n → ℝ) (d2u : M → Fin n → Fin n → ℝ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hα_eq : ∀ x, α.val x = Matrix.of (d2s x) + s x • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hpde : ∀ x, (s x) ^ (1 - p) * (Ψ.val (α.val x)) ^ k = φ x)
    (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (hdf_eq : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
      let u := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      let sq1 := (s x) ^ (q - 1)
      rotVec Q (df x) m =
        rotVec Q (du x) m * sq1 + (q - 1) * u * sq1 * (rotVec Q (ds x) m / s x))
    (hd2f_eq : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
      let u := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      let sq1 := (s x) ^ (q - 1)
      rotMat Q (Matrix.of (d2f x)) m m =
        rotMat Q (Matrix.of (d2u x)) m m * sq1 +
        2 * (q - 1) * rotVec Q (du x) m * sq1 * (rotVec Q (ds x) m / s x) +
        (q - 1) * u * sq1 * (rotMat Q (Matrix.of (d2s x)) m m / s x) +
        (q - 1) * (q - 2) * u * sq1 * (rotVec Q (ds x) m / s x) ^ 2)
    (hpde_d1 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      ∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor3 Q (α.deriv1 x) i j m = rotVec Q (df x) m)
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM), (∀ x, Ψ.val (α'.val x) - lpCmRHS k p φ s x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s',
            rotTensor4 Q (Ψ.d2A (α'.val x)) i j r s' *
              rotTensor3 Q (α'.deriv1 x) i j m * rotTensor3 Q (α'.deriv1 x) r s' m) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α'.val x)) i j * rotTensor4 Q (α'.deriv2 x) i j m m) -
        rotMat Q (Matrix.of (d2f x)) m m = 0)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α'.val x) i j| ≤ LamF) ∧
            (∀ i j r s', |Ψ.d2A (α'.val x) i j r s'| ≤ Mbound) ∧
            (∀ i j r s', |(2 / Ψ.val (α'.val x)) * Ψ.dA (α'.val x) i j * Ψ.dA (α'.val x) r s'| ≤ Mbound) ∧
            (∀ i j r l, |RM.Rm x i j r l| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (hr_phi_nonneg : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let q : ℝ := (p + (k : ℝ) - 1) / (k : ℝ)
      let u := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      let v := u ^ (-(1 / q))
      0 ≤ (1 : ℝ) * (-(1 / q) * v * (rotMat Q (Matrix.of (d2u x)) m m / u) +
          (1 / q) * (1 / q + 1) * v * (rotVec Q (du x) m / u) ^ 2) + v) :
    ∀ x : M, (α.val x).PosDef := by
  have hα_rM : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (α.val x) = Matrix.diagonal lam →
      ∀ m : Fin n, lam m = (1 : ℝ) * rotMat Q (Matrix.of (d2s x)) m m + s x := by
    intro x Q lam hQ _ hdiag m
    have h1 : rotMat Q (α.val x) = rotMat Q (Matrix.of (d2s x)) + s x • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hα_eq x]
      simp only [rotMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hQ]
    have hm := congrFun (congrFun (hdiag.symm.trans h1) m) m
    simpa [Matrix.diagonal_apply, Matrix.one_apply] using hm
  have hconst := theorem_2_2_lp_christoffel_minkowski Ψ hk (Or.inr ⟨rfl, hp⟩) hsec s φ
    hs_cont hφ_cont hs_pos hφ_pos ds d2s du d2u α hcod hpsd hadm hα_rM hpde df d2f
    hdf_eq hd2f_eq hpde_d1 hpde_d2 hlocal_bnds hr_phi_nonneg
  obtain ⟨y₀, hy₀⟩ := exists_posDef_of_compact_sphere_hess α s hs_cont hs_pos
    (fun x => Matrix.of (d2s x)) hα_eq hmin_hess
  exact posDef_everywhere_of_const_ker hpsd hconst hy₀

/-! ## Theorem 1.1: Guan–Ma Full Rank Theorem for the Christoffel–Minkowski Problem -/

/-- **Bryan–Ivaki–Scheuer Theorem 1.1 (`[Guan2003a, Thm. 1.2]`)**:
On the compact connected unit sphere `(𝕊^n, g, ∇)`, suppose `1 ≤ k ≤ n - 1` and `0 < s, φ`
satisfy `∇^2(φ^(-1/k)) + φ^(-1/k) g ≥ 0`, `0 ≤ r := ∇^2 s + s g ∈ Γ_k`, and `σ_k(r) = φ`
(equivalently `Ψ(r)^k = φ` where `Ψ = σ_k^(1/k)` satisfies Assumption 2.1).
Then `r` is **positive definite** everywhere on `𝕊^n`. -/
theorem theorem_1_1_guan_ma_christoffel_minkowski {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] [CompactSpace M] [Nonempty M]
    {n : ℕ} {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    {k : ℕ} (hk : 1 ≤ k)
    (hsec : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (s φ : M → ℝ) (hs_cont : Continuous s) (hφ_cont : Continuous φ)
    (hs_pos : ∀ x, 0 < s x) (hφ_pos : ∀ x, 0 < φ x)
    (d2s : M → Fin n → Fin n → ℝ)
    (hmin_hess : ∀ y₀ : M, IsMinOn s Set.univ y₀ → (Matrix.of (d2s y₀)).PosSemidef)
    (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hα_eq : ∀ x, α.val x = Matrix.of (d2s x) + s x • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hpde : ∀ x, (Ψ.val (α.val x)) ^ k = φ x)
    (hpde_d1 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      ∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor3 Q (α.deriv1 x) i j m = rotVec Q (df x) m)
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM), (∀ x, Ψ.val (α'.val x) - (φ x) ^ ((1 : ℝ) / (k : ℝ)) = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s',
            rotTensor4 Q (Ψ.d2A (α'.val x)) i j r s' *
              rotTensor3 Q (α'.deriv1 x) i j m * rotTensor3 Q (α'.deriv1 x) r s' m) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α'.val x)) i j * rotTensor4 Q (α'.deriv2 x) i j m m) -
        rotMat Q (Matrix.of (d2f x)) m m = 0)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α'.val x) i j| ≤ LamF) ∧
            (∀ i j r s', |Ψ.d2A (α'.val x) i j r s'| ≤ Mbound) ∧
            (∀ i j r s', |(2 / Ψ.val (α'.val x)) * Ψ.dA (α'.val x) i j * Ψ.dA (α'.val x) r s'| ≤ Mbound) ∧
            (∀ i j r l, |RM.Rm x i j r l| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (hinv_conv : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      let f := (φ x) ^ ((1 : ℝ) / (k : ℝ))
      0 ≤ -f⁻¹ ^ 2 * rotMat Q (Matrix.of (d2f x)) m m +
          2 * f⁻¹ ^ 3 * (rotVec Q (df x) m) ^ 2 + f⁻¹) :
    ∀ x : M, (α.val x).PosDef := by
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hq1 : ((1 : ℝ) + (k : ℝ) - 1) / (k : ℝ) = 1 := by field_simp [hk_ne]; ring
  have hrhs_eq : ∀ x, lpCmRHS k 1 φ s x = (φ x) ^ ((1 : ℝ) / (k : ℝ)) := fun x => by
    simp only [lpCmRHS, hq1, sub_self, Real.rpow_zero, mul_one]
  refine theorem_2_2_sphere_full_rank Ψ hk (le_refl (1 : ℝ)) hsec s φ
    hs_cont hφ_cont hs_pos hφ_pos (fun _ _ => 0) d2s hmin_hess df d2f α hcod hpsd hadm hα_eq
    (fun x => by simpa using hpde x) df d2f
    (fun x Q _ _ m => by dsimp only; rw [hq1]; simp)
    (fun x Q _ _ m => by dsimp only; rw [hq1]; simp)
    hpde_d1
    (fun α' hα' x Q hQ hQ' m => hpde_d2 α' (fun z => by simpa [hrhs_eq z] using hα' z) x Q hQ hQ' m)
    hlocal_bnds
    (fun x Q hQ hQ' m => by
      dsimp only
      rw [hq1]
      have hfpos : 0 < (φ x) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos (hφ_pos x) _
      have hfne : (φ x) ^ ((1 : ℝ) / (k : ℝ)) ≠ 0 := ne_of_gt hfpos
      have hv_eq : ((φ x) ^ ((1 : ℝ) / (k : ℝ))) ^ (-(1 / (1 : ℝ))) =
          ((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ := by
        rw [div_one, Real.rpow_neg_one]
      rw [hv_eq]
      have h1 := hinv_conv x Q hQ hQ' m
      dsimp only at h1
      have halg : (1 : ℝ) * (-(1 / 1) * ((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ *
          (rotMat Q (Matrix.of (d2f x)) m m / (φ x) ^ ((1 : ℝ) / (k : ℝ))) +
          (1 / 1) * (1 / 1 + 1) * ((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ *
            (rotVec Q (df x) m / (φ x) ^ ((1 : ℝ) / (k : ℝ))) ^ 2) +
          ((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ =
          -((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ ^ 2 * rotMat Q (Matrix.of (d2f x)) m m +
          2 * ((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ ^ 3 * (rotVec Q (df x) m) ^ 2 +
          ((φ x) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ := by
        field_simp [hfne]
        ring
      linarith)

/-! ## Theorem 2.4: Non-Homogeneous Curvature Equation `∑_{k=1}^ℓ ψ_k σ_k = φ` on `𝕊^n` -/

/-- Core non-homogeneous `PointwiseCurvatureCore` `F(A, x) = ∑_{j < ℓ} ψ_j(x) Ψ_j(A)^(j+1) - φ(x)`
with `Φ^{pq,rs} = ∑_{j < ℓ} ((j+2)/(j+1)) ψ_j(x) σ_j^{pq} σ_j^{rs} / σ_j` from
Bryan–Ivaki–Scheuer Theorem 2.4 (Eq. (2.13)–(2.14)), requiring no universal `local_bounds`/`pde_deriv2`. -/
noncomputable def mkNonHomogSumFCore {M : Type*} [TopologicalSpace M] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (RM : RiemannianManifold M n) (Γ : CurvatureCone n)
    (Ψ : Fin ℓ → HomogeneousCurvatureFn n Γ)
    (ψ : Fin ℓ → M → ℝ) (hψ_pos : ∀ j x, 0 < ψ j x)
    (dψ : Fin ℓ → M → Fin n → ℝ) (d2ψ : Fin ℓ → M → Fin n → Fin n → ℝ)
    (φ : M → ℝ) (dφ : M → Fin n → ℝ) (d2φ : M → Fin n → Fin n → ℝ) :
    PointwiseCurvatureCore RM Γ where
  val A x := (∑ j : Fin ℓ, ψ j x * (Ψ j).val A ^ (j.val + 1)) - φ x
  dA A x := Matrix.of fun a b =>
    ∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b)
  d2A A x a b c d :=
    ∑ j : Fin ℓ, ψ j x *
      (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
        ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
          (Ψ j).dA A a b * (Ψ j).dA A c d)
  dx A x m := (∑ j : Fin ℓ, dψ j x m * (Ψ j).val A ^ (j.val + 1)) - dφ x m
  dxdA A x m a b :=
    ∑ j : Fin ℓ, dψ j x m * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b)
  d2x A x a b := (∑ j : Fin ℓ, d2ψ j x a b * (Ψ j).val A ^ (j.val + 1)) - d2φ x a b
  Phi A x a b c d :=
    ∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
      ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b) *
        (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A c d) /
        ((Ψ j).val A ^ (j.val + 1)))
  dA_symm A x := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym := congrFun (congrFun ((Ψ j).dA_symm A) a) b
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hsym
    rw [hsym]
  strictly_elliptic A hA x hadm := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsym := congrFun (congrFun ((Ψ j).dA_symm A) a) b
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hsym
      rw [hsym]
    · have hexp : star v ⬝ᵥ ((Matrix.of fun a b =>
          ∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b)) *ᵥ v) =
          ∑ j : Fin ℓ, ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val *
            (star v ⬝ᵥ ((Ψ j).dA A *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
        calc
          ∑ a, v a * ∑ b, (∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b)) * v b
              = ∑ a, ∑ b, ∑ j : Fin ℓ, v a * (ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b) * v b) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ j : Fin ℓ, ∑ a, ∑ b, v a * (ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b) * v b) :=
                sum2_finset_sum _ _
          _ = ∑ j : Fin ℓ, ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val *
                ∑ a, v a * ∑ b, (Ψ j).dA A a b * v b := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
      have hquad_pos : ∀ j : Fin ℓ, 0 < ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val *
          (star v ⬝ᵥ ((Ψ j).dA A *ᵥ v)) := fun j => by
        have h1 : 0 < ψ j x := hψ_pos j x
        have h2 : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have h3 : 0 < (Ψ j).val A ^ j.val := pow_pos ((Ψ j).pos A hA hadm) _
        have h4 : 0 < star v ⬝ᵥ ((Ψ j).dA A *ᵥ v) :=
          (Matrix.posDef_iff_dotProduct_mulVec.mp ((Ψ j).strictly_elliptic A hA hadm)).2 hv
        positivity
      rw [hexp]
      exact Finset.sum_pos (fun j _ => hquad_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  dA_diag_in_eigenframe A Q x lam hQ hQ' hdiag i r hir := by
    have hpull : rotMat Q (Matrix.of fun a b =>
        ∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b)) i r =
        ∑ j : Fin ℓ, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val) *
          rotMat Q ((Ψ j).dA A) i r := by
      have hrew : (Matrix.of fun a b =>
          ∑ j : Fin ℓ, ψ j x * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b)) =
          Matrix.of fun a b => ∑ j : Fin ℓ,
            (Matrix.of fun u v => (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val) * (Ψ j).dA A u v) a b := by
        ext a b; simp only [Matrix.of_apply]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, rotMat_finset_sum]
      refine Finset.sum_congr rfl fun j _ => rotMat_const_mul Q ((Ψ j).dA A) _ i r
    rw [hpull]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(Ψ j).dA_diag_in_eigenframe A Q lam hQ hQ' hdiag i r hir, mul_zero]
  dA_cont_eps A hA hadm x a b := by
    simp only [Matrix.of_apply]
    refine continuousAt_finset_sum_0 Finset.univ _ fun j _ => ?_
    exact continuousAt_const.mul
      ((continuousAt_const.mul (((Ψ j).val_cont_eps A hA hadm).pow j.val)).mul
        ((Ψ j).dA_cont_eps A hA hadm a b))
  d2A_cont_eps A hA hadm x a b c d := by
    refine continuousAt_finset_sum_0 Finset.univ _ fun j _ => ?_
    refine continuousAt_const.mul (ContinuousAt.add ?_ ?_)
    · exact (continuousAt_const.mul (((Ψ j).val_cont_eps A hA hadm).pow j.val)).mul
        ((Ψ j).d2A_cont_eps A hA hadm a b c d)
    · exact (((continuousAt_const.mul continuousAt_const).mul
        (((Ψ j).val_cont_eps A hA hadm).pow (j.val - 1))).mul
        ((Ψ j).dA_cont_eps A hA hadm a b)).mul
        ((Ψ j).dA_cont_eps A hA hadm c d)
  Phi_cont_eps A hA hadm x a b c d := by
    refine continuousAt_finset_sum_0 Finset.univ _ fun j _ => ?_
    have hval := (Ψ j).val_cont_eps A hA hadm
    have hσne : (Ψ j).val (A + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ (j.val + 1) ≠ 0 := by
      simpa using ne_of_gt (pow_pos ((Ψ j).pos A hA hadm) (j.val + 1))
    have h1 : ContinuousAt (fun ε : ℝ =>
        ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ j.val *
          (Ψ j).dA (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) a b) 0 :=
      (continuousAt_const.mul (hval.pow j.val)).mul ((Ψ j).dA_cont_eps A hA hadm a b)
    have h2 : ContinuousAt (fun ε : ℝ =>
        ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ j.val *
          (Ψ j).dA (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) c d) 0 :=
      (continuousAt_const.mul (hval.pow j.val)).mul ((Ψ j).dA_cont_eps A hA hadm c d)
    exact continuousAt_const.mul ((h1.mul h2).div (hval.pow (j.val + 1)) hσne)
  phi_inverse_concave B Q x μ hQ hQ' hdiag hμ η hη := by
    have hB : B.IsHermitian := by
      have hB_eq : B = Q * Matrix.diagonal μ * Qᵀ := by
        calc
          B = 1 * B * 1 := by simp
          _ = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQ']
          _ = Q * (Qᵀ * B * Q) * Qᵀ := by simp [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal μ * Qᵀ := by rw [← rotMat, hdiag]
      rw [hB_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hB_adm : sortedEig hB ∈ Γ.carrier := by
      apply Γ.contains_pos
      intro i
      have hB_pos : B.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hB, fun v hv => ?_⟩
        let w : Fin n → ℝ := Qᵀ *ᵥ v
        have hw_ne : w ≠ 0 := by
          intro hw0; apply hv
          have : Q *ᵥ w = 0 := by simp [hw0]
          simpa [w, Matrix.mulVec_mulVec, hQ'] using this
        have hquad : star v ⬝ᵥ (B *ᵥ v) = ∑ j : Fin n, μ j * (w j) ^ 2 := by
          have hB_eq : B = Q * Matrix.diagonal μ * Qᵀ := by
            calc
              B = 1 * B * 1 := by simp
              _ = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQ']
              _ = Q * (Qᵀ * B * Q) * Qᵀ := by simp [Matrix.mul_assoc]
              _ = Q * Matrix.diagonal μ * Qᵀ := by rw [← rotMat, hdiag]
          have h1 : B *ᵥ v = Q *ᵥ (Matrix.diagonal μ *ᵥ w) := by
            rw [hB_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [h1, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          change w ⬝ᵥ (Matrix.diagonal μ *ᵥ w) = _
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hquad]
        have hex : ∃ j : Fin n, w j ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hμ j)) (sq_nonneg _))
          ⟨j₀, Finset.mem_univ j₀, mul_pos (hμ j₀) (sq_pos_of_ne_zero hj₀)⟩
      simpa [sortedEig] using hB_pos.eigenvalues_pos (sortedPerm hB i)
    -- Clean linearity decomposition using `rotTensor4_finset_sum`, `rotTensor4_outer_sq`, `sum4_outer_sq`!
    have hterm_d2A : ∀ i r u v : Fin n,
        rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x *
          (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).d2A B a b c d +
            ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val B ^ (j.val - 1) *
              (Ψ j).dA B a b * (Ψ j).dA B c d)) i r u v =
        ∑ j : Fin ℓ,
          ((ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) * rotTensor4 Q ((Ψ j).d2A B) i r u v +
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val B ^ (j.val - 1)) *
              rotMat Q ((Ψ j).dA B) i r * rotMat Q ((Ψ j).dA B) u v) := fun i r u v => by
      rw [rotTensor4_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun a b c d => ψ j x *
          (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).d2A B a b c d +
            ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val B ^ (j.val - 1) *
              (Ψ j).dA B a b * (Ψ j).dA B c d)) =
          (fun a b c d =>
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) * (Ψ j).d2A B a b c d +
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val B ^ (j.val - 1)) *
              (Ψ j).dA B a b * (Ψ j).dA B c d) := by
        funext a b c d; ring
      rw [hrew, rotTensor4_add, rotTensor4_const_mul, rotTensor4_outer_sq]
    have hterm_dA : ∀ i : Fin n,
        rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x *
          (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B a b)) i i =
        ∑ j : Fin ℓ, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) *
          rotMat Q ((Ψ j).dA B) i i := fun i => by
      have hrew : (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x *
          (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B a b)) =
          Matrix.of fun a b => ∑ j : Fin ℓ,
            (Matrix.of fun u v => (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) * (Ψ j).dA B u v) a b := by
        ext a b; simp only [Matrix.of_apply]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, rotMat_finset_sum]
      refine Finset.sum_congr rfl fun j _ => rotMat_const_mul Q ((Ψ j).dA B) _ i i
    have hterm_Phi : ∀ i r u v : Fin n,
        rotTensor4 Q (fun a b c d =>
          ∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
            ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B a b) *
              (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B c d) /
              ((Ψ j).val B ^ (j.val + 1)))) i r u v =
        ∑ j : Fin ℓ,
          (((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) ^ 2 / ((Ψ j).val B ^ (j.val + 1))) *
          rotMat Q ((Ψ j).dA B) i r * rotMat Q ((Ψ j).dA B) u v := fun i r u v => by
      rw [rotTensor4_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun a b c d => ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
          ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B a b) *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B c d) /
            ((Ψ j).val B ^ (j.val + 1)))) =
          (fun a b c d =>
            (((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
              (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) ^ 2 / ((Ψ j).val B ^ (j.val + 1))) *
            (Ψ j).dA B a b * (Ψ j).dA B c d) := by
        funext a b c d; ring
      rw [hrew, rotTensor4_outer_sq]
    -- Collapse 4-fold & 2-fold sums cleanly via `sum4_finset_sum`, `sum2_finset_sum`, `sum4_outer_sq`!
    have hLHS1 :
        ∑ i, ∑ r, ∑ u, ∑ v,
          rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).d2A B a b c d +
              ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val B ^ (j.val - 1) *
                (Ψ j).dA B a b * (Ψ j).dA B c d)) i r u v * η i r * η u v =
        ∑ j : Fin ℓ,
          ((ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) *
            (∑ i, ∑ r, ∑ u, ∑ v, rotTensor4 Q ((Ψ j).d2A B) i r u v * η i r * η u v) +
          (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val B ^ (j.val - 1)) *
            (∑ i, ∑ r, rotMat Q ((Ψ j).dA B) i r * η i r) ^ 2) := by
      simp_rw [hterm_d2A, Finset.sum_mul]
      rw [sum4_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      · exact sum4_outer_sq (rotMat Q ((Ψ j).dA B)) η _
    have hLHS2 :
        2 * ∑ i, ∑ r,
          rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B a b)) i i * (η i r) ^ 2 / μ r =
        ∑ j : Fin ℓ, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val) *
          (2 * ∑ i, ∑ r, rotMat Q ((Ψ j).dA B) i i * (η i r) ^ 2 / μ r) := by
      simp_rw [hterm_dA, Finset.sum_mul, Finset.sum_div]
      rw [sum2_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    have hRHS :
        ∑ i, ∑ r, ∑ u, ∑ v,
          rotTensor4 Q (fun a b c d =>
            ∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
              ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B a b) *
                (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val * (Ψ j).dA B c d) /
                ((Ψ j).val B ^ (j.val + 1)))) i r u v * η i r * η u v =
        ∑ j : Fin ℓ, ψ j x * ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ) *
          ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val B ^ j.val *
            (∑ i, ∑ r, rotMat Q ((Ψ j).dA B) i r * η i r)) ^ 2 / ((Ψ j).val B ^ (j.val + 1)))) := by
      simp_rw [hterm_Phi, Finset.sum_mul]
      rw [sum4_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum4_outer_sq (rotMat Q ((Ψ j).dA B)) η _]
      ring
    rw [hLHS1, hLHS2, hRHS, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := power_inverse_concavity (n := n) (k := j.val + 1) (Nat.succ_pos _)
      ((Ψ j).pos B hB hB_adm) (andrews_inverse_concavity (Ψ j) B Q hB μ hQ hQ' hdiag hμ η hη)
    dsimp only at hj
    have hcast : (((j.val + 1 : ℕ) : ℝ) - 1) = (j.val : ℝ) := by push_cast; ring
    have hsub1 : (j.val + 1) - 1 = j.val := Nat.add_sub_cancel j.val 1
    have hsub2 : (j.val + 1) - 2 = j.val - 1 := by omega
    rw [hcast, hsub1, hsub2] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt (hψ_pos j x))
    linarith

/-- Construct the full `PointwiseCurvatureFn` from `mkNonHomogSumFCore`. -/
noncomputable def mkNonHomogSumF {M : Type*} [TopologicalSpace M] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (RM : RiemannianManifold M n) (Γ : CurvatureCone n)
    (Ψ : Fin ℓ → HomogeneousCurvatureFn n Γ)
    (ψ : Fin ℓ → M → ℝ) (hψ_pos : ∀ j x, 0 < ψ j x)
    (dψ : Fin ℓ → M → Fin n → ℝ) (d2ψ : Fin ℓ → M → Fin n → Fin n → ℝ)
    (φ : M → ℝ) (dφ : M → Fin n → ℝ) (d2φ : M → Fin n → Fin n → ℝ)
    (hlocal_bnds : ∀ (α : SmoothSymTensor RM),
      (∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
            let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
            let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
              ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
                (Ψ j).dA A a b * (Ψ j).dA A c d
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
              ∑ i, ∑ r, (∑ j : Fin ℓ, ψ j x * σ1 j (α.val x) i r) * v i * v r) ∧
            (∀ i r, |∑ j : Fin ℓ, ψ j x * σ1 j (α.val x) i r| ≤ LamF) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ψ j x * σ2 j (α.val x) i r u v| ≤ Mbound) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
              ψ j x * (σ1 j (α.val x) i r * σ1 j (α.val x) u v / σ j (α.val x))| ≤ Mbound) ∧
            (∀ m i r, |∑ j : Fin ℓ, dψ j x m * σ1 j (α.val x) i r| ≤ Mbound) ∧
            (∀ i r u v, |RM.Rm x i r u v| ≤ Mbound) ∧
            (∀ a b c, |α.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (α : SmoothSymTensor RM),
      (∀ x, (∑ j : Fin ℓ, ψ j x * (Ψ j).val (α.val x) ^ (j.val + 1)) - φ x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
        let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
        let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
            (Ψ j).dA A a b * (Ψ j).dA A c d
        (∑ i, ∑ r, ∑ u, ∑ v,
            rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (α.val x) a b c d) i r u v *
              rotTensor3 Q (α.deriv1 x) i r m * rotTensor3 Q (α.deriv1 x) u v m) +
        2 * (∑ i, ∑ r,
            rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, dψ j x k * σ1 j (α.val x) a b) m i r *
              rotTensor3 Q (α.deriv1 x) i r m) +
        (∑ i, ∑ r,
            rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (α.val x) a b) i r *
              rotTensor4 Q (α.deriv2 x) i r m m) +
        rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, d2ψ j x a b * σ j (α.val x)) - d2φ x a b) m m = 0) :
    PointwiseCurvatureFn RM Γ where
  toPointwiseCurvatureCore := mkNonHomogSumFCore hℓ RM Γ Ψ ψ hψ_pos dψ d2ψ φ dφ d2φ
  local_bounds α hadm x₀ := hlocal_bnds α hadm x₀
  pde_deriv2 α hpde x Q hQ hQ' m := hpde_d2 α hpde x Q hQ hQ' m

/-- Core version of **Bryan–Ivaki–Scheuer Theorem 2.4** requiring `hlocal_bnds` and `hpde_d2`
only for the specific solution tensor `α`. -/
theorem theorem_2_4_nonhomogeneous_curvature_core {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : Fin ℓ → HomogeneousCurvatureFn n Γ)
    (hsec : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (ψ : Fin ℓ → M → ℝ) (hψ_pos : ∀ j x, 0 < ψ j x)
    (dψ : Fin ℓ → M → Fin n → ℝ) (d2ψ : Fin ℓ → M → Fin n → Fin n → ℝ)
    (hψ_last : ∀ x, ψ ⟨ℓ - 1, by omega⟩ x = 1)
    (hdψ_last : ∀ x m, dψ ⟨ℓ - 1, by omega⟩ x m = 0)
    (hd2ψ_last : ∀ x a b, d2ψ ⟨ℓ - 1, by omega⟩ x a b = 0)
    (hψ_cond : ∀ (j : Fin ℓ), j.val < ℓ - 1 →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        0 ≤ rotMat Q (Matrix.of (d2ψ j x)) m m -
            (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
              ((rotVec Q (dψ j x) m) ^ 2 / ψ j x) +
            (j.val : ℝ) * ψ j x)
    (φ : M → ℝ) (dφ : M → Fin n → ℝ) (d2φ : M → Fin n → Fin n → ℝ)
    (hφ_cond : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ φ x - rotMat Q (Matrix.of (d2φ x)) m m)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, ∑ j : Fin ℓ, ψ j x * (Ψ j).val (α.val x) ^ (j.val + 1) = φ x)
    (hlocal_bnds :
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
            let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
            let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
              ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
                (Ψ j).dA A a b * (Ψ j).dA A c d
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
              ∑ i, ∑ r, (∑ j : Fin ℓ, ψ j x * σ1 j (α.val x) i r) * v i * v r) ∧
            (∀ i r, |∑ j : Fin ℓ, ψ j x * σ1 j (α.val x) i r| ≤ LamF) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ψ j x * σ2 j (α.val x) i r u v| ≤ Mbound) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
              ψ j x * (σ1 j (α.val x) i r * σ1 j (α.val x) u v / σ j (α.val x))| ≤ Mbound) ∧
            (∀ m i r, |∑ j : Fin ℓ, dψ j x m * σ1 j (α.val x) i r| ≤ Mbound) ∧
            (∀ i r u v, |RM.Rm x i r u v| ≤ Mbound) ∧
            (∀ a b c, |α.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 :
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
        let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
        let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
            (Ψ j).dA A a b * (Ψ j).dA A c d
        (∑ i, ∑ r, ∑ u, ∑ v,
            rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (α.val x) a b c d) i r u v *
              rotTensor3 Q (α.deriv1 x) i r m * rotTensor3 Q (α.deriv1 x) u v m) +
        2 * (∑ i, ∑ r,
            rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, dψ j x k * σ1 j (α.val x) a b) m i r *
              rotTensor3 Q (α.deriv1 x) i r m) +
        (∑ i, ∑ r,
            rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (α.val x) a b) i r *
              rotTensor4 Q (α.deriv2 x) i r m m) +
        rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, d2ψ j x a b * σ j (α.val x)) - d2φ x a b) m m = 0) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) := by
  let F := mkNonHomogSumFCore hℓ RM Γ Ψ ψ hψ_pos dψ d2ψ φ dφ d2φ
  refine theorem_1_5_nonhomogeneous_crt_core F α hcod hpsd hadm hlocal_bnds hpde_d2 ?_
  intro x₀
  obtain ⟨U, hUo, hx₀, lamF, LamF, Mb, hlamF, hLamF, hMb, hU⟩ := hlocal_bnds x₀
  refine ⟨U, hUo, hx₀, (n : ℝ) ^ 2 * LamF, by positivity, ?_⟩
  intro x hx Q lam hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _, _⟩ := hU x hx
  have hF1_diag : ∀ i r : Fin n, i ≠ r → rotMat Q (F.dA (α.val x) x) i r = 0 :=
    F.dA_diag_in_eigenframe (α.val x) Q x lam hQ hQ' hdiag
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (F.dA (α.val x) x) i i ∧
      rotMat Q (F.dA (α.val x) x) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := posSemidef_diag_nonneg (hpsd x) hdiag
  let σ : Fin ℓ → ℝ := fun j => (Ψ j).val (α.val x) ^ (j.val + 1)
  let dσ : Fin ℓ → ℝ := fun j =>
    ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val *
      ∑ i, ∑ r, rotMat Q ((Ψ j).dA (α.val x)) i r * rotTensor3 Q (α.deriv1 x) i r m
  have hσ_pos : ∀ j : Fin ℓ, 0 < σ j := fun j =>
    pow_pos ((Ψ j).pos (α.val x) (α.val_symm x) (hadm x)) (j.val + 1)
  -- Evaluate the 4 pieces of `omegaF` cleanly via our linearity lemmas!
  have hPhi_val :
      ∑ i, ∑ r, ∑ u, ∑ v, rotTensor4 Q (F.Phi (α.val x) x) i r u v *
        rotTensor3 Q (α.deriv1 x) i r m * rotTensor3 Q (α.deriv1 x) u v m =
      ∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
        (ψ j x / σ j) * (dσ j) ^ 2 := by
    have hfac : ∀ i r u v : Fin n,
        rotTensor4 Q (F.Phi (α.val x) x) i r u v =
        ∑ j : Fin ℓ,
          (((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) ^ 2 / σ j) *
          rotMat Q ((Ψ j).dA (α.val x)) i r * rotMat Q ((Ψ j).dA (α.val x)) u v := fun i r u v => by
      change rotTensor4 Q (fun a b c d =>
        ∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
          ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val * (Ψ j).dA (α.val x) a b) *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val * (Ψ j).dA (α.val x) c d) /
            σ j)) i r u v = _
      rw [rotTensor4_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun a b c d => ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
          ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val * (Ψ j).dA (α.val x) a b) *
            (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val * (Ψ j).dA (α.val x) c d) /
            σ j)) =
          (fun a b c d =>
            (((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * ψ j x *
              (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) ^ 2 / σ j) *
            (Ψ j).dA (α.val x) a b * (Ψ j).dA (α.val x) c d) := by
        funext a b c d; ring
      rw [hrew, rotTensor4_outer_sq]
    simp_rw [hfac, Finset.sum_mul]
    rw [sum4_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum4_outer_sq (rotMat Q ((Ψ j).dA (α.val x))) (fun i r => rotTensor3 Q (α.deriv1 x) i r m) _]
    simp only [dσ]; ring
  have hd2x_val :
      rotMat Q (Matrix.of (F.d2x (α.val x) x)) m m =
      (∑ j : Fin ℓ, rotMat Q (Matrix.of (d2ψ j x)) m m * σ j) -
        rotMat Q (Matrix.of (d2φ x)) m m := by
    have hsplit : rotMat Q (Matrix.of (F.d2x (α.val x) x)) m m =
        rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, (Matrix.of fun u v => σ j * d2ψ j x u v) a b) m m -
        rotMat Q (Matrix.of (d2φ x)) m m := by
      simp only [F, mkNonHomogSumFCore, σ, rotMat_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
      refine congrArg (· - _) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, rotMat_finset_sum]
    refine congrArg (· - _) (Finset.sum_congr rfl fun j _ => ?_)
    have heq : rotMat Q (Matrix.of fun u v => σ j * d2ψ j x u v) m m =
        σ j * rotMat Q (Matrix.of (d2ψ j x)) m m :=
      rotMat_const_mul Q (Matrix.of (d2ψ j x)) (σ j) m m
    rw [heq]; ring
  have hdxdA_val :
      ∑ i, ∑ r, rotTensor3 Q (F.dxdA (α.val x) x) m i r * rotTensor3 Q (α.deriv1 x) i r m =
      ∑ j : Fin ℓ, rotVec Q (dψ j x) m * dσ j := by
    have hfac : ∀ i r : Fin n,
        rotTensor3 Q (F.dxdA (α.val x) x) m i r =
        ∑ j : Fin ℓ, rotVec Q (dψ j x) m *
          ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) *
            rotMat Q ((Ψ j).dA (α.val x)) i r) := fun i r => by
      change rotTensor3 Q (fun k a b =>
        ∑ j : Fin ℓ, dψ j x k * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val * (Ψ j).dA (α.val x) a b)) m i r = _
      rw [rotTensor3_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun k a b => dψ j x k * (((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val * (Ψ j).dA (α.val x) a b)) =
          (fun k a b => dψ j x k * ((((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) * (Ψ j).dA (α.val x) a b)) := by
        funext k a b; ring
      rw [hrew, rotTensor3_outer]
    simp_rw [hfac, Finset.sum_mul]
    rw [sum2_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dσ]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  have hcurv_eq :
      ∑ i, ∑ r, ∑ p, rotMat Q (F.dA (α.val x) x) i r * rotMat Q (α.val x) p i *
        rotTensor4 Q (RM.Rm x) p m r m =
      ∑ i : Fin n, rotMat Q (F.dA (α.val x) x) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag, Finset.sum_eq_single i]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro r _ hr
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hF1_diag i r hr.symm]; simp
    · intro h; exact (h (Finset.mem_univ i)).elim
  have heuler_F : ∑ i : Fin n, rotMat Q (F.dA (α.val x) x) i i * lam i =
      ∑ j : Fin ℓ, ((j.val + 1 : ℕ) : ℝ) * ψ j x * σ j := by
    have hdiag_F : ∀ i : Fin n, rotMat Q (F.dA (α.val x) x) i i =
        ∑ j : Fin ℓ, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) *
          rotMat Q ((Ψ j).dA (α.val x)) i i := fun i => by
      have hrew : F.dA (α.val x) x = Matrix.of fun a b =>
          ∑ j : Fin ℓ, (Matrix.of fun u v =>
            (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) * (Ψ j).dA (α.val x) u v) a b := by
        ext a b; simp only [F, mkNonHomogSumFCore, Matrix.of_apply]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, rotMat_finset_sum]
      refine Finset.sum_congr rfl fun j _ => rotMat_const_mul Q ((Ψ j).dA (α.val x)) _ i i
    simp_rw [hdiag_F, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heul := (Ψ j).euler_one_homog (α.val x) Q lam hQ hQ' hdiag (α.val_symm x) (hadm x)
    have hrew : ∑ i : Fin n, (ψ j x * ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val (α.val x) ^ j.val) *
        rotMat Q ((Ψ j).dA (α.val x)) i i * lam i =
        ((j.val + 1 : ℕ) : ℝ) * ψ j x * (Ψ j).val (α.val x) ^ j.val *
          ∑ i : Fin n, rotMat Q ((Ψ j).dA (α.val x)) i i * lam i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, heul]
    simp only [σ, pow_succ]
    ring
  have hRm_mm : rotTensor4 Q (RM.Rm x) m m m m = 0 :=
    rotTensor4_diag_zero Q (RM.Rm x) (RM.Rm_antisymm12 x) m
  have hcurv_lb :
      ∑ i : Fin n, rotMat Q (F.dA (α.val x) x) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m ≥
      (∑ j : Fin ℓ, ((j.val + 1 : ℕ) : ℝ) * ψ j x * σ j) -
        rotMat Q (F.dA (α.val x) x) m m * lam m := by
    have hsplit : (∑ j : Fin ℓ, ((j.val + 1 : ℕ) : ℝ) * ψ j x * σ j) -
        rotMat Q (F.dA (α.val x) x) m m * lam m =
        ∑ i : Fin n, if i = m then 0 else rotMat Q (F.dA (α.val x) x) i i * lam i := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
        ext i; simp [Finset.mem_erase]
      rw [hcompl, Finset.sum_erase_eq_sub (Finset.mem_univ m), heuler_F]
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases him : i = m
    · subst him; simp [hRm_mm]
    · simp only [him, ↓reduceIte]
      have hsec' := hsec x Q hQ hQ' i m him
      have hnn : 0 ≤ rotMat Q (F.dA (α.val x) x) i i * lam i :=
        mul_nonneg (le_trans (le_of_lt hlamF) (hF1_bnds i).1) (hlam_nn i)
      have hmul := mul_le_mul_of_nonneg_left hsec' hnn
      linarith
  have hsum_nonneg :
      0 ≤ (∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * (ψ j x / σ j) * (dσ j) ^ 2) +
          (∑ j : Fin ℓ, rotMat Q (Matrix.of (d2ψ j x)) m m * σ j) -
          rotMat Q (Matrix.of (d2φ x)) m m +
          2 * (∑ j : Fin ℓ, rotVec Q (dψ j x) m * dσ j) +
          ∑ j : Fin ℓ, ((j.val + 1 : ℕ) : ℝ) * ψ j x * σ j := by
    have hcomb :
        (∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) * (ψ j x / σ j) * (dσ j) ^ 2) +
        (∑ j : Fin ℓ, rotMat Q (Matrix.of (d2ψ j x)) m m * σ j) +
        2 * (∑ j : Fin ℓ, rotVec Q (dψ j x) m * dσ j) +
        (∑ j : Fin ℓ, ((j.val + 1 : ℕ) : ℝ) * ψ j x * σ j) ≥
        (∑ j : Fin ℓ, (rotMat Q (Matrix.of (d2ψ j x)) m m -
            (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
              ((rotVec Q (dψ j x) m) ^ 2 / ψ j x) +
            (j.val : ℝ) * ψ j x) * σ j) +
        ∑ j : Fin ℓ, ψ j x * σ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hcs := nonhomog_complete_square (k := j.val + 1) (Nat.succ_pos _)
        (ψ := ψ j x) (σ := σ j) (dψ := rotVec Q (dψ j x) m) (dσ := dσ j)
        (hψ_pos j x) (hσ_pos j)
      have hcast : (((j.val + 1 : ℕ) : ℝ)) = (j.val : ℝ) + 1 := by push_cast; ring
      have hmul_cast : (((j.val + 1 : ℕ) : ℝ) * ψ j x * σ j) =
          (j.val : ℝ) * ψ j x * σ j + ψ j x * σ j := by rw [hcast]; ring
      linarith [hcs, hmul_cast]
    have hbracket_nn :
        0 ≤ ∑ j : Fin ℓ, (rotMat Q (Matrix.of (d2ψ j x)) m m -
            (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
              ((rotVec Q (dψ j x) m) ^ 2 / ψ j x) +
            (j.val : ℝ) * ψ j x) * σ j := by
      refine Finset.sum_nonneg fun j _ => ?_
      refine mul_nonneg ?_ (le_of_lt (hσ_pos j))
      by_cases hj : j.val < ℓ - 1
      · exact hψ_cond j hj x Q hQ hQ' m
      · have hj_val : j.val = ℓ - 1 := by have := j.isLt; omega
        have hj_last : j = ⟨ℓ - 1, by omega⟩ := Fin.ext hj_val
        rw [hj_last]
        have hd1_0 : rotVec Q (dψ ⟨ℓ - 1, by omega⟩ x) m = 0 := by
          simp [rotVec, hdψ_last]
        have hd2_0 : rotMat Q (Matrix.of (d2ψ ⟨ℓ - 1, by omega⟩ x)) m m = 0 := by
          simp [rotMat_apply, hd2ψ_last]
        rw [hd1_0, hd2_0, hψ_last x]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
          sub_zero, zero_add, mul_one]
        exact Nat.cast_nonneg _
    have hpde_x : ∑ j : Fin ℓ, ψ j x * σ j = φ x := hpde x
    have hφ_nn := hφ_cond x Q hQ hQ' m
    linarith
  have hFmm_bnd : -((n : ℝ) ^ 2 * LamF) * lam m ≤ -(rotMat Q (F.dA (α.val x) x) m m * lam m) := by
    have := mul_le_mul_of_nonneg_right (hF1_bnds m).2 (hlam_nn m)
    linarith
  have hdrop_sqrt : -((n : ℝ) ^ 2 * LamF) *
      (lam m + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) m m a) ^ 2)) ≤
      -((n : ℝ) ^ 2 * LamF) * lam m := by
    have : 0 ≤ ((n : ℝ) ^ 2 * LamF) *
        Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) m m a) ^ 2) := by positivity
    linarith
  unfold omegaFCore
  rw [hPhi_val, hd2x_val, hdxdA_val, hcurv_eq]
  linarith

/-- **Bryan–Ivaki–Scheuer Theorem 2.4 (`non-homogeneous-appl`)**:
On the connected unit sphere `(𝕊^n, g, ∇)` (`R_{imim} = 1 - δ_{im}`), let `φ > 0` satisfy
`φ g - ∇^2 φ ≥ 0`, `ψ_ℓ ≡ 1`, and `0 < ψ_k` for `1 ≤ k ≤ ℓ - 1` satisfy
`∇^2 ψ_k - (k / (k + 1)) (∇ψ_k ⊗ ∇ψ_k) / ψ_k + (k - 1) ψ_k g ≥ 0`.
If `α` is a `Γ_ℓ`-admissible, Codazzi, non-negative symmetric `2`-tensor satisfying
`∑_{k=1}^ℓ ψ_k(x) σ_k(α) = φ(x)` (where `σ_k = Ψ_k^k` with each `Ψ_k` satisfying Assumption 2.1),
then `α` has **constant rank** on `𝕊^n`. -/
theorem theorem_2_4_nonhomogeneous_curvature {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : Fin ℓ → HomogeneousCurvatureFn n Γ)
    (hsec : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (ψ : Fin ℓ → M → ℝ) (hψ_pos : ∀ j x, 0 < ψ j x)
    (dψ : Fin ℓ → M → Fin n → ℝ) (d2ψ : Fin ℓ → M → Fin n → Fin n → ℝ)
    (hψ_last : ∀ x, ψ ⟨ℓ - 1, by omega⟩ x = 1)
    (hdψ_last : ∀ x m, dψ ⟨ℓ - 1, by omega⟩ x m = 0)
    (hd2ψ_last : ∀ x a b, d2ψ ⟨ℓ - 1, by omega⟩ x a b = 0)
    (hψ_cond : ∀ (j : Fin ℓ), j.val < ℓ - 1 →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        0 ≤ rotMat Q (Matrix.of (d2ψ j x)) m m -
            (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
              ((rotVec Q (dψ j x) m) ^ 2 / ψ j x) +
            (j.val : ℝ) * ψ j x)
    (φ : M → ℝ) (dφ : M → Fin n → ℝ) (d2φ : M → Fin n → Fin n → ℝ)
    (hφ_cond : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ φ x - rotMat Q (Matrix.of (d2φ x)) m m)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, ∑ j : Fin ℓ, ψ j x * (Ψ j).val (α.val x) ^ (j.val + 1) = φ x)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
            let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
            let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
              ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
                (Ψ j).dA A a b * (Ψ j).dA A c d
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
              ∑ i, ∑ r, (∑ j : Fin ℓ, ψ j x * σ1 j (α'.val x) i r) * v i * v r) ∧
            (∀ i r, |∑ j : Fin ℓ, ψ j x * σ1 j (α'.val x) i r| ≤ LamF) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ψ j x * σ2 j (α'.val x) i r u v| ≤ Mbound) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
              ψ j x * (σ1 j (α'.val x) i r * σ1 j (α'.val x) u v / σ j (α'.val x))| ≤ Mbound) ∧
            (∀ m i r, |∑ j : Fin ℓ, dψ j x m * σ1 j (α'.val x) i r| ≤ Mbound) ∧
            (∀ i r u v, |RM.Rm x i r u v| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM),
      (∀ x, (∑ j : Fin ℓ, ψ j x * (Ψ j).val (α'.val x) ^ (j.val + 1)) - φ x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
        let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
        let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
            (Ψ j).dA A a b * (Ψ j).dA A c d
        (∑ i, ∑ r, ∑ u, ∑ v,
            rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (α'.val x) a b c d) i r u v *
              rotTensor3 Q (α'.deriv1 x) i r m * rotTensor3 Q (α'.deriv1 x) u v m) +
        2 * (∑ i, ∑ r,
            rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, dψ j x k * σ1 j (α'.val x) a b) m i r *
              rotTensor3 Q (α'.deriv1 x) i r m) +
        (∑ i, ∑ r,
            rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (α'.val x) a b) i r *
              rotTensor4 Q (α'.deriv2 x) i r m m) +
        rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, d2ψ j x a b * σ j (α'.val x)) - d2φ x a b) m m = 0) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) :=
  theorem_2_4_nonhomogeneous_curvature_core hℓ Ψ hsec ψ hψ_pos dψ d2ψ hψ_last hdψ_last hd2ψ_last
    hψ_cond φ dφ d2φ hφ_cond α hcod hpsd hadm hpde (hlocal_bnds α hadm)
    (hpde_d2 α (fun x => sub_eq_zero.mpr (hpde x)))

/-- Second half of **Bryan–Ivaki–Scheuer Theorem 2.4**: when `α = r_{𝕊^n}[s] ≥ 0` on compact `𝕊^n`
for some positive smooth `s`, `α` is strictly positive definite everywhere! -/
theorem theorem_2_4_sphere_full_rank {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [CompactSpace M] [Nonempty M]
    {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : Fin ℓ → HomogeneousCurvatureFn n Γ)
    (hsec : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (ψ : Fin ℓ → M → ℝ) (hψ_pos : ∀ j x, 0 < ψ j x)
    (dψ : Fin ℓ → M → Fin n → ℝ) (d2ψ : Fin ℓ → M → Fin n → Fin n → ℝ)
    (hψ_last : ∀ x, ψ ⟨ℓ - 1, by omega⟩ x = 1)
    (hdψ_last : ∀ x m, dψ ⟨ℓ - 1, by omega⟩ x m = 0)
    (hd2ψ_last : ∀ x a b, d2ψ ⟨ℓ - 1, by omega⟩ x a b = 0)
    (hψ_cond : ∀ (j : Fin ℓ), j.val < ℓ - 1 →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        0 ≤ rotMat Q (Matrix.of (d2ψ j x)) m m -
            (((j.val + 1 : ℕ) : ℝ) / (((j.val + 1 : ℕ) : ℝ) + 1)) *
              ((rotVec Q (dψ j x) m) ^ 2 / ψ j x) +
            (j.val : ℝ) * ψ j x)
    (φ : M → ℝ) (dφ : M → Fin n → ℝ) (d2φ : M → Fin n → Fin n → ℝ)
    (hφ_cond : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ φ x - rotMat Q (Matrix.of (d2φ x)) m m)
    (s : M → ℝ) (hs_cont : Continuous s) (hs_pos : ∀ x, 0 < s x)
    (d2s : M → Matrix (Fin n) (Fin n) ℝ)
    (hmin_hess : ∀ y₀ : M, IsMinOn s Set.univ y₀ → (d2s y₀).PosSemidef)
    (α : SmoothSymTensor RM)
    (hα_eq : ∀ x, α.val x = d2s x + s x • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, ∑ j : Fin ℓ, ψ j x * (Ψ j).val (α.val x) ^ (j.val + 1) = φ x)
    (hlocal_bnds : ∀ (α' : SmoothSymTensor RM),
      (∀ x, sortedEig (α'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
            let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
            let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
              ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
              ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
                (Ψ j).dA A a b * (Ψ j).dA A c d
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
              ∑ i, ∑ r, (∑ j : Fin ℓ, ψ j x * σ1 j (α'.val x) i r) * v i * v r) ∧
            (∀ i r, |∑ j : Fin ℓ, ψ j x * σ1 j (α'.val x) i r| ≤ LamF) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ψ j x * σ2 j (α'.val x) i r u v| ≤ Mbound) ∧
            (∀ i r u v, |∑ j : Fin ℓ, ((((j.val + 1 : ℕ) : ℝ) + 1) / ((j.val + 1 : ℕ) : ℝ)) *
              ψ j x * (σ1 j (α'.val x) i r * σ1 j (α'.val x) u v / σ j (α'.val x))| ≤ Mbound) ∧
            (∀ m i r, |∑ j : Fin ℓ, dψ j x m * σ1 j (α'.val x) i r| ≤ Mbound) ∧
            (∀ i r u v, |RM.Rm x i r u v| ≤ Mbound) ∧
            (∀ a b c, |α'.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (α' : SmoothSymTensor RM),
      (∀ x, (∑ j : Fin ℓ, ψ j x * (Ψ j).val (α'.val x) ^ (j.val + 1)) - φ x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        let σ (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) := (Ψ j).val A ^ (j.val + 1)
        let σ1 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).dA A a b
        let σ2 (j : Fin ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :=
          ((j.val + 1 : ℕ) : ℝ) * (Ψ j).val A ^ j.val * (Ψ j).d2A A a b c d +
          ((j.val + 1 : ℕ) : ℝ) * (j.val : ℝ) * (Ψ j).val A ^ (j.val - 1) *
            (Ψ j).dA A a b * (Ψ j).dA A c d
        (∑ i, ∑ r, ∑ u, ∑ v,
            rotTensor4 Q (fun a b c d => ∑ j : Fin ℓ, ψ j x * σ2 j (α'.val x) a b c d) i r u v *
              rotTensor3 Q (α'.deriv1 x) i r m * rotTensor3 Q (α'.deriv1 x) u v m) +
        2 * (∑ i, ∑ r,
            rotTensor3 Q (fun k a b => ∑ j : Fin ℓ, dψ j x k * σ1 j (α'.val x) a b) m i r *
              rotTensor3 Q (α'.deriv1 x) i r m) +
        (∑ i, ∑ r,
            rotMat Q (Matrix.of fun a b => ∑ j : Fin ℓ, ψ j x * σ1 j (α'.val x) a b) i r *
              rotTensor4 Q (α'.deriv2 x) i r m m) +
        rotMat Q (Matrix.of fun a b => (∑ j : Fin ℓ, d2ψ j x a b * σ j (α'.val x)) - d2φ x a b) m m = 0) :
    ∀ x : M, (α.val x).PosDef := by
  have hconst := theorem_2_4_nonhomogeneous_curvature hℓ Ψ hsec ψ hψ_pos dψ d2ψ
    hψ_last hdψ_last hd2ψ_last hψ_cond φ dφ d2φ hφ_cond α hcod hpsd hadm hpde hlocal_bnds hpde_d2
  obtain ⟨y₀, hy₀⟩ := exists_posDef_of_compact_sphere_hess α s hs_cont hs_pos d2s hα_eq hmin_hess
  exact posDef_everywhere_of_const_ker hpsd hconst hy₀

/-! ## Theorem 2.5: Hypersurfaces in Spaceforms & Corollary 2.6: Curvature Measures -/

/-- **Bryan–Ivaki–Scheuer Theorem 2.5 (`thm:hypersurface`)**:
Let `M` be a connected, spacelike, locally convex (`h ≥ 0`, Codazzi, `Γ`-admissible) hypersurface
in a simply connected Riemannian or Lorentzian spaceform `(N, ḡ, D̄)` of constant sectional
curvature `τ_N` and normal signature `σ = ḡ(ν, ν) ∈ {-1, 1}`, satisfying the Gauss equation
Eq. (2.16) `R_{ijkl} = σ (h_{ik} h_{jl} - h_{il} h_{jk}) + τ_N (δ_{ik} δ_{jl} - δ_{il} δ_{jk})`
and the prescribed curvature PDE `Ψ(κ) = f(x, s(x), ν(x)) > 0` where `Ψ` satisfies Assumption 2.1
and `D̄^2_{xx}(f⁻¹) + τ_N f⁻¹ ḡ ≥ 0`.
Then the second fundamental form `h` of `M` has **constant rank** on `M`. -/
theorem theorem_2_5_spaceform_hypersurface {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {n : ℕ} {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    (τN σ : ℝ)
    (h : SmoothSymTensor RM)
    (hcod : IsCodazzi h)
    (hpsd : ∀ x, (h.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (h.val_symm x) ∈ Γ.carrier)
    (hgauss : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (κ : Fin n → ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (h.val x) = Matrix.diagonal κ →
      ∀ i m : Fin n, i ≠ m →
        rotTensor4 Q (RM.Rm x) i m i m = σ * (κ i * κ m) + τN)
    (f : M → ℝ) (hf_pos : ∀ x, 0 < f x)
    (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (Dx_f : M → Fin n → ℝ) (D2xx_f : M → Fin n → Fin n → ℝ)
    (hpde : ∀ x, Ψ.val (h.val x) = f x)
    (hpde_d1 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      ∑ i, ∑ j, rotMat Q (Ψ.dA (h.val x)) i j * rotTensor3 Q (h.deriv1 x) i j m = rotVec Q (df x) m)
    (hpde_d2 : ∀ (h' : SmoothSymTensor RM), (∀ x, Ψ.val (h'.val x) - f x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s',
            rotTensor4 Q (Ψ.d2A (h'.val x)) i j r s' *
              rotTensor3 Q (h'.deriv1 x) i j m * rotTensor3 Q (h'.deriv1 x) r s' m) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (h'.val x)) i j * rotTensor4 Q (h'.deriv2 x) i j m m) -
        rotMat Q (Matrix.of (d2f x)) m m = 0)
    (hlocal_bnds : ∀ (h' : SmoothSymTensor RM),
      (∀ x, sortedEig (h'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (h'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (h'.val x) i j| ≤ LamF) ∧
            (∀ i j r s', |Ψ.d2A (h'.val x) i j r s'| ≤ Mbound) ∧
            (∀ i j r s', |(2 / Ψ.val (h'.val x)) * Ψ.dA (h'.val x) i j * Ψ.dA (h'.val x) r s'| ≤ Mbound) ∧
            (∀ i j r l, |RM.Rm x i j r l| ≤ Mbound) ∧
            (∀ a b c, |h'.deriv1 x a b c| ≤ Mbound))
    (hbis6 : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c_bis : ℝ, 0 ≤ c_bis ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (κ : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (h.val x) = Matrix.diagonal κ → ∀ m : Fin n,
          2 * (f x)⁻¹ * (rotVec Q (df x) m) ^ 2 - rotMat Q (Matrix.of (d2f x)) m m ≥
          2 * (f x)⁻¹ * (rotVec Q (Dx_f x) m) ^ 2 - rotMat Q (Matrix.of (D2xx_f x)) m m -
            c_bis * (κ m + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (h.deriv1 x) m m a) ^ 2)))
    (hinv_conv : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ -(f x)⁻¹ ^ 2 * rotMat Q (Matrix.of (D2xx_f x)) m m +
          2 * (f x)⁻¹ ^ 3 * (rotVec Q (Dx_f x) m) ^ 2 + τN * (f x)⁻¹) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (h.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (h.val y))) := by
  let F := mkHomogeneousF RM Γ Ψ f df d2f hlocal_bnds hpde_d2
  refine theorem_1_5_nonhomogeneous_crt F h hcod hpsd hadm
    (fun x => by simp [F, mkHomogeneousF, hpde x]) ?_
  intro x₀
  obtain ⟨U₁, hU₁o, hx₀₁, lamF, LamF, Mb, hlamF, hLamF, hMb, hU₁⟩ := hlocal_bnds h hadm x₀
  obtain ⟨U₂, hU₂o, hx₀₂, c_bis, hc_bis, hU₂⟩ := hbis6 x₀
  have hnorm_cont : Continuous (fun x => ∑ a : Fin n, ∑ b : Fin n, (h.val x a b) ^ 2) :=
    h.continuous_frob_norm_sq
  let MhSq : ℝ := (∑ a : Fin n, ∑ b : Fin n, (h.val x₀ a b) ^ 2) + 1
  have hMhSq_pos : 0 < MhSq := by
    have : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (h.val x₀ a b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let Mh : ℝ := Real.sqrt MhSq
  have hMh_nn : 0 ≤ Mh := Real.sqrt_nonneg _
  let U₃ : Set M := {x : M | (∑ a : Fin n, ∑ b : Fin n, (h.val x a b) ^ 2) < MhSq}
  have hU₃o : IsOpen U₃ := isOpen_Iio.preimage hnorm_cont
  have hx₀₃ : x₀ ∈ U₃ := by simp [U₃, MhSq]
  let c_ext : ℝ := |σ| * ((n : ℝ) * ((n : ℝ) ^ 2 * LamF) * Mh ^ 2) + |τN| * ((n : ℝ) ^ 2 * LamF)
  let cω : ℝ := c_bis + c_ext
  refine ⟨(U₁ ∩ U₂) ∩ U₃, (hU₁o.inter hU₂o).inter hU₃o, ⟨⟨hx₀₁, hx₀₂⟩, hx₀₃⟩, cω, by positivity, ?_⟩
  intro x ⟨⟨hx₁, hx₂⟩, hx₃⟩ Q κ hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _⟩ := hU₁ x hx₁
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (Ψ.dA (h.val x)) i i ∧
      rotMat Q (Ψ.dA (h.val x)) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hκ_nn : ∀ i : Fin n, 0 ≤ κ i := posSemidef_diag_nonneg (hpsd x) hdiag
  have hκ_le : ∀ i : Fin n, κ i ≤ Mh := fun i => by
    have hsq_le : (κ i) ^ 2 ≤ MhSq := by
      have hfrob := frob_sq_rotMat hQ hQ' (h.val_symm x)
      rw [hdiag] at hfrob
      have hdiag_frob : ∑ a : Fin n, ∑ b : Fin n, (Matrix.diagonal κ a b) ^ 2 = ∑ a : Fin n, (κ a) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Matrix.diagonal_apply, hb.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      have hsingle : (κ i) ^ 2 ≤ ∑ a : Fin n, (κ a) ^ 2 :=
        Finset.single_le_sum (fun a _ => sq_nonneg (κ a)) (Finset.mem_univ i)
      have hx₃' : (∑ a : Fin n, ∑ b : Fin n, (h.val x a b) ^ 2) < MhSq := hx₃
      linarith
    have hsq_Mh : (κ i) ^ 2 ≤ Mh ^ 2 := by rwa [Real.sq_sqrt (le_of_lt hMhSq_pos)]
    nlinarith [hκ_nn i, hMh_nn]
  have homega_eq := omegaF_mkHomogeneousF_eval Ψ h f df d2f hlocal_bnds hpde_d2
    x (hpde x) Q κ hQ hQ' hdiag m (hpde_d1 x Q hQ hQ' m)
  have hRm_mm : rotTensor4 Q (RM.Rm x) m m m m = 0 :=
    rotTensor4_diag_zero Q (RM.Rm x) (RM.Rm_antisymm12 x) m
  have hcurv_gauss :
      ∑ i : Fin n, rotMat Q (Ψ.dA (h.val x)) i i * κ i * rotTensor4 Q (RM.Rm x) i m i m =
      (∑ i : Fin n, if i = m then 0 else σ * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2) * κ m) +
      (τN * f x - τN * rotMat Q (Ψ.dA (h.val x)) m m * κ m) := by
    have heuler : ∑ i : Fin n, rotMat Q (Ψ.dA (h.val x)) i i * κ i = f x := by
      rw [← hpde x]
      exact Ψ.euler_one_homog (h.val x) Q κ hQ hQ' hdiag (h.val_symm x) (hadm x)
    have hambient : τN * f x - τN * rotMat Q (Ψ.dA (h.val x)) m m * κ m =
        ∑ i : Fin n, if i = m then 0 else τN * (rotMat Q (Ψ.dA (h.val x)) i i * κ i) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
        ext i; simp [Finset.mem_erase]
      rw [hcompl, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ m), heuler]
      ring
    rw [hambient, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases him : i = m
    · subst him; simp [hRm_mm]
    · simp only [him, ↓reduceIte]
      rw [hgauss x Q κ hQ hQ' hdiag i m him]
      ring
  have hext_lb :
      -(|σ| * ((n : ℝ) * ((n : ℝ) ^ 2 * LamF) * Mh ^ 2)) * κ m ≤
      ∑ i : Fin n, if i = m then 0 else σ * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2) * κ m := by
    have hsum_ub :
        -(∑ i : Fin n, if i = m then 0 else σ * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2) * κ m) ≤
        (|σ| * ((n : ℝ) * ((n : ℝ) ^ 2 * LamF) * Mh ^ 2)) * κ m := by
      rw [← Finset.sum_neg_distrib]
      calc
        ∑ i : Fin n, -(if i = m then 0 else σ * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2) * κ m)
            ≤ ∑ _i : Fin n, |σ| * (((n : ℝ) ^ 2 * LamF) * Mh ^ 2) * κ m := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases him : i = m
              · simp only [him, ↓reduceIte, neg_zero]
                have := hκ_nn m
                positivity
              · simp only [him, ↓reduceIte]
                have h1 : -σ ≤ |σ| := neg_le_abs σ
                have hFnn : 0 ≤ rotMat Q (Ψ.dA (h.val x)) i i := le_trans (le_of_lt hlamF) (hF1_bnds i).1
                have hκ2 : (κ i) ^ 2 ≤ Mh ^ 2 := by
                  have hle := hκ_le i
                  have hnn := hκ_nn i
                  nlinarith
                have hprod : rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2 ≤ ((n : ℝ) ^ 2 * LamF) * Mh ^ 2 :=
                  mul_le_mul (hF1_bnds i).2 hκ2 (sq_nonneg _) (by positivity)
                have h2 : (-σ) * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2) ≤
                    |σ| * (((n : ℝ) ^ 2 * LamF) * Mh ^ 2) :=
                  calc
                    (-σ) * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2)
                        ≤ |σ| * (rotMat Q (Ψ.dA (h.val x)) i i * (κ i) ^ 2) :=
                          mul_le_mul_of_nonneg_right h1 (mul_nonneg hFnn (sq_nonneg _))
                    _ ≤ |σ| * (((n : ℝ) ^ 2 * LamF) * Mh ^ 2) :=
                          mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
                have h3 := mul_le_mul_of_nonneg_right h2 (hκ_nn m)
                linarith
        _ = (|σ| * ((n : ℝ) * ((n : ℝ) ^ 2 * LamF) * Mh ^ 2)) * κ m := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  have htau_lb :
      -(|τN| * ((n : ℝ) ^ 2 * LamF)) * κ m ≤ -(τN * rotMat Q (Ψ.dA (h.val x)) m m * κ m) := by
    have h1 : τN ≤ |τN| := le_abs_self _
    have h2 : 0 ≤ rotMat Q (Ψ.dA (h.val x)) m m := le_trans (le_of_lt hlamF) (hF1_bnds m).1
    have h3 : rotMat Q (Ψ.dA (h.val x)) m m ≤ (n : ℝ) ^ 2 * LamF := (hF1_bnds m).2
    have h4 : τN * rotMat Q (Ψ.dA (h.val x)) m m ≤ |τN| * ((n : ℝ) ^ 2 * LamF) := by
      calc
        τN * rotMat Q (Ψ.dA (h.val x)) m m ≤ |τN| * rotMat Q (Ψ.dA (h.val x)) m m :=
          mul_le_mul_of_nonneg_right h1 h2
        _ ≤ |τN| * ((n : ℝ) ^ 2 * LamF) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right h4 (hκ_nn m)
    linarith
  have hinv_ge0 : 0 ≤ 2 * (f x)⁻¹ * (rotVec Q (Dx_f x) m) ^ 2 -
      rotMat Q (Matrix.of (D2xx_f x)) m m + τN * f x := by
    have h1 := hinv_conv x Q hQ hQ' m
    have h2 := inv_hess_identity (f := f x) (f1 := rotVec Q (Dx_f x) m)
      (f2 := rotMat Q (Matrix.of (D2xx_f x)) m m) (τ := τN) (ne_of_gt (hf_pos x))
    have h3 : 0 ≤ (f x) ^ 2 * (-(f x)⁻¹ ^ 2 * rotMat Q (Matrix.of (D2xx_f x)) m m +
        2 * (f x)⁻¹ ^ 3 * (rotVec Q (Dx_f x) m) ^ 2 + τN * (f x)⁻¹) :=
      mul_nonneg (sq_nonneg _) h1
    linarith
  have hbis_x := hU₂ x hx₂ Q κ hQ hQ' hdiag m
  have hdrop_sqrt : -c_ext * Real.sqrt (∑ a : Fin n, (rotTensor3 Q (h.deriv1 x) m m a) ^ 2) ≤ 0 := by
    have : 0 ≤ c_ext * Real.sqrt (∑ a : Fin n, (rotTensor3 Q (h.deriv1 x) m m a) ^ 2) := by positivity
    linarith
  change omegaF (mkHomogeneousF RM Γ Ψ f df d2f hlocal_bnds hpde_d2) (h.val x) Q x _ m ≥ _
  rw [homega_eq, hcurv_gauss]
  simp only [cω, c_ext] at hdrop_sqrt ⊢
  linarith

/-- RHS shorthand `f(x) = s(x)^p * g(x)⁻¹` for Corollary 2.6. -/
noncomputable def curvMeasRHS {M : Type*} (p : ℝ) (s g : M → ℝ) (x : M) : ℝ :=
  (s x) ^ p * (g x)⁻¹

/-- **Bryan–Ivaki–Scheuer Corollary 2.6 (Curvature Measures Type Equations, `[GuanLinMa:/2006, Guan2009c]`)**:
Suppose `Ψ` satisfies Assumption 2.1, `1 ≤ k ≤ n - 1`, `p ∈ ℝ`, and `0 < φ ∈ C^∞(𝕊^n)`.
Let `M` be a connected, `Γ`-admissible convex hypersurface of `ℝ^{n+1}` (`τ_N = 0, σ = 1`)
enclosing the origin (so `s(x) = ⟨x, ν⟩ > 0`, `|x| > 0`), with at least one elliptic point
`y₀ ∈ M` where `h(y₀) > 0` (guaranteed for any compact hypersurface at a maximum of `|x|^2`),
satisfying `Ψ(κ) = s^p * |x|^(-(n+1)/k) * φ(x/|x|)^(1/k) = s^p * g(x)⁻¹`, where
`g(x) = |x|^((n+1)/k) * φ(x/|x|)^(-1/k)` is convex on `ℝ^{n+1} \ {0}` (`D̄^2_{xx} g ≥ 0`).
Then `M` is **strictly convex** (`h > 0` everywhere on `M`). -/
theorem corollary_2_6_curvature_measures {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {n : ℕ} {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    (p : ℝ)
    (h : SmoothSymTensor RM)
    (hcod : IsCodazzi h)
    (hpsd : ∀ x, (h.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (h.val_symm x) ∈ Γ.carrier)
    (hgauss : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (κ : Fin n → ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (h.val x) = Matrix.diagonal κ →
      ∀ i m : Fin n, i ≠ m →
        rotTensor4 Q (RM.Rm x) i m i m = (1 : ℝ) * (κ i * κ m) + 0)
    (s g : M → ℝ) (hs_pos : ∀ x, 0 < s x) (hg_pos : ∀ x, 0 < g x)
    (Dg : M → Fin n → ℝ) (D2g : M → Fin n → Fin n → ℝ)
    (hg_convex : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ rotMat Q (Matrix.of (D2g x)) m m)
    (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    (Dx_f : M → Fin n → ℝ) (D2xx_f : M → Fin n → Fin n → ℝ)
    (hDx_f : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      rotVec Q (Dx_f x) m = -(s x) ^ p * (g x)⁻¹ ^ 2 * rotVec Q (Dg x) m)
    (hD2xx_f : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      rotMat Q (Matrix.of (D2xx_f x)) m m =
        -(s x) ^ p * (g x)⁻¹ ^ 2 * rotMat Q (Matrix.of (D2g x)) m m +
        2 * (s x) ^ p * (g x)⁻¹ ^ 3 * (rotVec Q (Dg x) m) ^ 2)
    (hpde : ∀ x, Ψ.val (h.val x) = curvMeasRHS p s g x)
    (hpde_d1 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      ∑ i, ∑ j, rotMat Q (Ψ.dA (h.val x)) i j * rotTensor3 Q (h.deriv1 x) i j m = rotVec Q (df x) m)
    (hpde_d2 : ∀ (h' : SmoothSymTensor RM), (∀ x, Ψ.val (h'.val x) - curvMeasRHS p s g x = 0) →
      ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s',
            rotTensor4 Q (Ψ.d2A (h'.val x)) i j r s' *
              rotTensor3 Q (h'.deriv1 x) i j m * rotTensor3 Q (h'.deriv1 x) r s' m) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (h'.val x)) i j * rotTensor4 Q (h'.deriv2 x) i j m m) -
        rotMat Q (Matrix.of (d2f x)) m m = 0)
    (hlocal_bnds : ∀ (h' : SmoothSymTensor RM),
      (∀ x, sortedEig (h'.val_symm x) ∈ Γ.carrier) →
      ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (h'.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (h'.val x) i j| ≤ LamF) ∧
            (∀ i j r s', |Ψ.d2A (h'.val x) i j r s'| ≤ Mbound) ∧
            (∀ i j r s', |(2 / Ψ.val (h'.val x)) * Ψ.dA (h'.val x) i j * Ψ.dA (h'.val x) r s'| ≤ Mbound) ∧
            (∀ i j r l, |RM.Rm x i j r l| ≤ Mbound) ∧
            (∀ a b c, |h'.deriv1 x a b c| ≤ Mbound))
    (hbis6 : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c_bis : ℝ, 0 ≤ c_bis ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (κ : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (h.val x) = Matrix.diagonal κ → ∀ m : Fin n,
          2 * (curvMeasRHS p s g x)⁻¹ * (rotVec Q (df x) m) ^ 2 - rotMat Q (Matrix.of (d2f x)) m m ≥
          2 * (curvMeasRHS p s g x)⁻¹ * (rotVec Q (Dx_f x) m) ^ 2 - rotMat Q (Matrix.of (D2xx_f x)) m m -
            c_bis * (κ m + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (h.deriv1 x) m m a) ^ 2)))
    (helliptic : ∃ y₀ : M, (h.val y₀).PosDef) :
    ∀ x : M, (h.val x).PosDef := by
  have hf_pos : ∀ x, 0 < curvMeasRHS p s g x := fun x =>
    mul_pos (Real.rpow_pos_of_pos (hs_pos x) p) (inv_pos.mpr (hg_pos x))
  have hinv_conv : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ -(curvMeasRHS p s g x)⁻¹ ^ 2 * rotMat Q (Matrix.of (D2xx_f x)) m m +
          2 * (curvMeasRHS p s g x)⁻¹ ^ 3 * (rotVec Q (Dx_f x) m) ^ 2 + 0 * (curvMeasRHS p s g x)⁻¹ := by
    intro x Q hQ hQ' m
    have hsp_pos : 0 < (s x) ^ p := Real.rpow_pos_of_pos (hs_pos x) p
    have hsp_ne : (s x) ^ p ≠ 0 := ne_of_gt hsp_pos
    have hg_ne : g x ≠ 0 := ne_of_gt (hg_pos x)
    rw [hDx_f x Q hQ hQ' m, hD2xx_f x Q hQ hQ' m]
    have halg : -(curvMeasRHS p s g x)⁻¹ ^ 2 *
          (-(s x) ^ p * (g x)⁻¹ ^ 2 * rotMat Q (Matrix.of (D2g x)) m m +
            2 * (s x) ^ p * (g x)⁻¹ ^ 3 * (rotVec Q (Dg x) m) ^ 2) +
          2 * (curvMeasRHS p s g x)⁻¹ ^ 3 * (-(s x) ^ p * (g x)⁻¹ ^ 2 * rotVec Q (Dg x) m) ^ 2 +
          0 * (curvMeasRHS p s g x)⁻¹ =
        ((s x) ^ p)⁻¹ * rotMat Q (Matrix.of (D2g x)) m m := by
      simp only [curvMeasRHS]
      field_simp [hsp_ne, hg_ne]
      ring
    rw [halg]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hsp_pos)) (hg_convex x Q hQ hQ' m)
  have hconst := theorem_2_5_spaceform_hypersurface Ψ 0 1 h hcod hpsd hadm hgauss
    (curvMeasRHS p s g) hf_pos df d2f Dx_f D2xx_f hpde hpde_d1 hpde_d2 hlocal_bnds hbis6 hinv_conv
  obtain ⟨y₀, hy₀⟩ := helliptic
  exact posDef_everywhere_of_const_ker hpsd hconst hy₀

end CrtViscosity
