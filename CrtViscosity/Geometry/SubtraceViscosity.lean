import CrtViscosity.Geometry.RiemannianFramework

open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace CrtViscosity

/-- A smooth symmetric `(0,2)`-tensor `α` on a Riemannian manifold `(M, g, ∇)` with
covariant derivatives `∇α`, `∇²α`, Ricci commutation identity, and parallel-frame
geodesic calculus. -/
structure SmoothSymTensor {M : Type*} [TopologicalSpace M] {n : ℕ}
    (RM : RiemannianManifold M n) where
  val : M → Matrix (Fin n) (Fin n) ℝ
  val_symm : ∀ x, (val x).IsHermitian
  /-- Continuity of `α` in some local orthonormal gauge around every point `x₀`
  (holds on every smooth Riemannian manifold, including non-parallelizable manifolds such as `𝕊²`). -/
  local_frame_cont : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
    ∃ Q : M → Matrix (Fin n) (Fin n) ℝ,
      (∀ x ∈ U, (Q x)ᵀ * Q x = 1 ∧ Q x * (Q x)ᵀ = 1) ∧
      ContinuousOn (fun x => rotMat (Q x) (val x)) U
  deriv1 : M → Fin n → Fin n → Fin n → ℝ
  deriv1_symm12 : ∀ x a b c, deriv1 x a b c = deriv1 x b a c
  deriv2 : M → Fin n → Fin n → Fin n → Fin n → ℝ
  deriv2_symm12 : ∀ x a b c d, deriv2 x a b c d = deriv2 x b a c d
  /-- Ricci commutation identity (Bryan–Ivaki–Scheuer Eq. 3.9 base):
  `α_{ab;cd} - α_{ab;dc} = ∑ p, R_{pacd} α_{pb} + ∑ p, R_{pbcd} α_{pa}`. -/
  ricci_comm : ∀ x a b c d,
    deriv2 x a b c d - deriv2 x a b d c =
      (∑ p : Fin n, RM.Rm x p a c d * val x p b) +
      (∑ p : Fin n, RM.Rm x p b c d * val x p a)
  /-- Geodesic parallel-frame Peano-2 calculus along direction `i` of an orthonormal frame `Q` at `x₀`. -/
  geodesic_peano2 : ∀ (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ (i : Fin n),
    ∃ (γ : ℝ → M) (A : ℝ → Matrix (Fin n) (Fin n) ℝ),
      ContinuousAt γ 0 ∧ γ 0 = x₀ ∧
      (∀ s, ∃ R : Matrix (Fin n) (Fin n) ℝ,
        Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧ A s = rotMat R (val (γ s))) ∧
      A 0 = rotMat Q (val x₀) ∧
      (∀ a b, ContinuousAt (fun s => A s a b) 0) ∧
      (∀ a b, HasPeano2At (fun s => A s a b) (A 0 a b)
        (rotTensor3 Q (deriv1 x₀) a b i)
        (rotTensor4 Q (deriv2 x₀) a b i i)) ∧
      (∀ ξ : M → ℝ, RM.IsSmoothFun ξ x₀ →
        HasPeano2At (fun s => ξ (γ s)) (ξ x₀)
          (rotVec Q (RM.grad ξ x₀) i)
          (rotMat Q (RM.hess ξ x₀) i i))

set_option linter.unusedVariables.analyzeTactics true in
/-- Frobenius norm squared `∑ a b, (A a b)^2` is invariant under orthogonal conjugation `rotMat Q`. -/
theorem frob_sq_rotMat {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (hA : A.IsHermitian) :
    ∑ a : Fin n, ∑ b : Fin n, (rotMat Q A a b) ^ 2 = ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 := by
  clear hQ
  have htr : ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsHermitian →
      ∑ a : Fin n, ∑ b : Fin n, (B a b) ^ 2 = (B * B).trace := fun B hB => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsym : B b a = B a b := congrFun (congrFun hB a) b
    rw [hsym, sq]
  rw [htr (rotMat Q A) (rotMat_isHermitian Q hA), htr A hA]
  calc
    (rotMat Q A * rotMat Q A).trace
        = (Qᵀ * A * (Q * Qᵀ) * A * Q).trace := by
          simp only [rotMat, Matrix.mul_assoc]
    _ = (Qᵀ * (A * A) * Q).trace := by
          rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Q * Qᵀ * (A * A)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (A * A).trace := by rw [hQ', Matrix.one_mul]

/-- Continuity of `x ↦ subtrace m (α.val x)` on any smooth Riemannian manifold (without requiring
a global continuous frame). -/
theorem SmoothSymTensor.continuous_subtrace {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM) {m : ℕ} (hm : m ≤ n) :
    Continuous (fun x => subtrace m (α.val x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨U, hU_open, hx₀U, Q, hQ_orth, hQ_cont⟩ := α.local_frame_cont x₀
  have hcontAt : ContinuousAt (fun x => rotMat (Q x) (α.val x)) x₀ :=
    hQ_cont.continuousAt (hU_open.mem_nhds hx₀U)
  have hsub_contAt : ContinuousAt (fun x => subtrace m (rotMat (Q x) (α.val x))) x₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hentry : ∀ i j : Fin n, ContinuousAt (fun x => rotMat (Q x) (α.val x) i j) x₀ :=
      fun i j => ((continuous_apply j).comp (continuous_apply i : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i))).continuousAt.comp hcontAt
    have hsum_cont : ContinuousAt
        (fun x => (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          |rotMat (Q x) (α.val x) i j - rotMat (Q x₀) (α.val x₀) i j|) x₀ := by
      fun_prop
    have hnhds := Metric.tendsto_nhds.mp hsum_cont.tendsto ε hε
    filter_upwards [hnhds] with x hx
    rw [Real.dist_eq] at hx ⊢
    have h0 : (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        |rotMat (Q x₀) (α.val x₀) i j - rotMat (Q x₀) (α.val x₀) i j| = 0 := by simp
    rw [h0, sub_zero, abs_of_nonneg (by positivity)] at hx
    exact lt_of_le_of_lt
      (abs_subtrace_sub_le (rotMat_isHermitian (Q x) (α.val_symm x))
        (rotMat_isHermitian (Q x₀) (α.val_symm x₀)) hm) hx
  refine hsub_contAt.congr ?_
  filter_upwards [hU_open.mem_nhds hx₀U] with x hx
  exact subtrace_conj_orthogonal (α.val_symm x) (hQ_orth x hx).1 (hQ_orth x hx).2 hm

/-- Continuity of the Frobenius norm squared `x ↦ ∑ a b, (α.val x a b)^2`. -/
theorem SmoothSymTensor.continuous_frob_norm_sq {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM) :
    Continuous (fun x => ∑ a : Fin n, ∑ b : Fin n, (α.val x a b) ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨U, hU_open, hx₀U, Q, hQ_orth, hQ_cont⟩ := α.local_frame_cont x₀
  have hcontAt : ContinuousAt (fun x => rotMat (Q x) (α.val x)) x₀ :=
    hQ_cont.continuousAt (hU_open.mem_nhds hx₀U)
  have hfrob_contAt : ContinuousAt
      (fun x => ∑ a : Fin n, ∑ b : Fin n, (rotMat (Q x) (α.val x) a b) ^ 2) x₀ := by
    have hentry : ∀ a b : Fin n, ContinuousAt (fun x => rotMat (Q x) (α.val x) a b) x₀ :=
      fun a b => ((continuous_apply b).comp (continuous_apply a : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A a))).continuousAt.comp hcontAt
    fun_prop
  refine hfrob_contAt.congr ?_
  filter_upwards [hU_open.mem_nhds hx₀U] with x hx
  exact frob_sq_rotMat (hQ_orth x hx).1 (hQ_orth x hx).2 (α.val_symm x)

/-- A symmetric 2-tensor `α` is **Codazzi** if `∇α` is totally symmetric (and hence `∇²α`
is symmetric in its first three indices). -/
structure IsCodazzi {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM) : Prop where
  deriv1_symm23 : ∀ x a b c, α.deriv1 x a b c = α.deriv1 x a c b
  deriv2_symm13 : ∀ x a b c d, α.deriv2 x a b c d = α.deriv2 x c b a d

/-- Codazzi commutation formula (Bryan–Ivaki–Scheuer Eq. (3.9)):
`α_{ij;kl} = α_{kl;ij} + ∑ p, R_{pkjl} α_{pi} + ∑ p, R_{pijl} α_{pk}`. -/
theorem codazzi_commute {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {α : SmoothSymTensor RM} (hcod : IsCodazzi α)
    (x : M) (i j k l : Fin n) :
    α.deriv2 x i j k l =
      α.deriv2 x k l i j +
      (∑ p : Fin n, RM.Rm x p k j l * α.val x p i) +
      (∑ p : Fin n, RM.Rm x p i j l * α.val x p k) := by
  -- Step 1: `α_{ij;kl} = α_{ki;jl}` (first three indices permuted).
  have h1 : α.deriv2 x i j k l = α.deriv2 x k i j l := by
    calc
      α.deriv2 x i j k l = α.deriv2 x k j i l := hcod.deriv2_symm13 x i j k l
      _ = α.deriv2 x j k i l := α.deriv2_symm12 x k j i l
      _ = α.deriv2 x i k j l := hcod.deriv2_symm13 x j k i l
      _ = α.deriv2 x k i j l := α.deriv2_symm12 x i k j l
  -- Step 2: `α_{ki;jl} - α_{ki;lj} = ∑ p, R_{pkjl} α_{pi} + ∑ p, R_{pijl} α_{pk}`.
  have h2 := α.ricci_comm x k i j l
  -- Step 3: `α_{ki;lj} = α_{kl;ij}`.
  have h3 : α.deriv2 x k i l j = α.deriv2 x k l i j := by
    calc
      α.deriv2 x k i l j = α.deriv2 x i k l j := α.deriv2_symm12 x k i l j
      _ = α.deriv2 x l k i j := hcod.deriv2_symm13 x i k l j
      _ = α.deriv2 x k l i j := α.deriv2_symm12 x l k i j
  linarith

/-- Rotated version of the Codazzi commutation formula in any orthogonal frame `Q`. -/
theorem codazzi_commute_rot {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {α : SmoothSymTensor RM} (hcod : IsCodazzi α)
    (x : M) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1) (i j k l : Fin n) :
    rotTensor4 Q (α.deriv2 x) i j k l =
      rotTensor4 Q (α.deriv2 x) k l i j +
      (∑ p : Fin n, rotTensor4 Q (RM.Rm x) p k j l * rotMat Q (α.val x) p i) +
      (∑ p : Fin n, rotTensor4 Q (RM.Rm x) p i j l * rotMat Q (α.val x) p k) := by
  rw [sum_rotTensor4_rotMat hQ', sum_rotTensor4_rotMat hQ']
  unfold rotTensor4
  have hsym_kl :
      ∑ p, ∑ q, ∑ r, ∑ s, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s =
      ∑ p, ∑ q, ∑ r, ∑ s, Q p i * Q q j * Q r k * Q s l * α.deriv2 x r s p q := by
    -- Relabel `(p, q, r, s) ↦ (r, s, p, q)`.
    calc
      ∑ p, ∑ q, ∑ r, ∑ s, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s
          = ∑ p, ∑ r, ∑ q, ∑ s, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ p, ∑ q, ∑ s, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s :=
            Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ p, ∑ q, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have h1 : ∀ p, ∑ q, ∑ s, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s =
                ∑ s, ∑ q, Q p k * Q q l * Q r i * Q s j * α.deriv2 x p q r s :=
              fun _ => Finset.sum_comm
            simp_rw [h1]
            exact Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ p, ∑ q, Q r i * Q s j * Q p k * Q q l * α.deriv2 x p q r s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hsym_kl]
  have hterm1 :
      ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
          Q r₁ k * Q r₂ i * Q r₃ j * Q r₄ l * (∑ u, RM.Rm x u r₁ r₃ r₄ * α.val x u r₂) =
      ∑ p, ∑ q, ∑ r, ∑ s,
          Q p i * Q q j * Q r k * Q s l * (∑ u, RM.Rm x u r q s * α.val x u p) := by
    calc
      ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
          Q r₁ k * Q r₂ i * Q r₃ j * Q r₄ l * (∑ u, RM.Rm x u r₁ r₃ r₄ * α.val x u r₂)
          = ∑ r₂, ∑ r₁, ∑ r₃, ∑ r₄,
              Q r₁ k * Q r₂ i * Q r₃ j * Q r₄ l * (∑ u, RM.Rm x u r₁ r₃ r₄ * α.val x u r₂) :=
            Finset.sum_comm
      _ = ∑ r₂, ∑ r₃, ∑ r₁, ∑ r₄,
            Q r₂ i * Q r₃ j * Q r₁ k * Q r₄ l * (∑ u, RM.Rm x u r₁ r₃ r₄ * α.val x u r₂) := by
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₁ _ =>
              Finset.sum_congr rfl fun r₄ _ => by ring
  have hterm2 :
      ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
          Q r₁ i * Q r₂ k * Q r₃ j * Q r₄ l * (∑ u, RM.Rm x u r₁ r₃ r₄ * α.val x u r₂) =
      ∑ p, ∑ q, ∑ r, ∑ s,
          Q p i * Q q j * Q r k * Q s l * (∑ u, RM.Rm x u p q s * α.val x u r) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => by ring
  rw [hterm1, hterm2]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [codazzi_commute hcod x p q r s]
  ring

/-- Canonical sorted orthogonal eigenbasis matrix `Q` of a real symmetric matrix `A`:
columns are `sortedBasis hA`, so `Qᵀ * Q = 1`, `Q * Qᵀ = 1`, and `rotMat Q A = diagonal (sortedEig hA)`. -/
noncomputable def sortedEigenMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j => sortedBasis hA j r

theorem sortedEigenMat_transpose_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (sortedEigenMat hA)ᵀ * sortedEigenMat hA = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sortedEigenMat, Matrix.of_apply,
    Matrix.one_apply]
  have h := (orthonormal_iff_ite.mp (sortedBasis hA).orthonormal) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct, mul_comm] using h

theorem sortedEigenMat_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    sortedEigenMat hA * (sortedEigenMat hA)ᵀ = 1 :=
  mul_eq_one_comm.mp (sortedEigenMat_transpose_mul hA)

theorem rotMat_sortedEigenMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    rotMat (sortedEigenMat hA) A = Matrix.diagonal (sortedEig hA) := by
  ext i j
  have hcol : A *ᵥ (fun r => sortedBasis hA j r) = sortedEig hA j • (fun r => sortedBasis hA j r) := by
    have h := toEuclideanLin_sortedBasis hA j
    ext r
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v r) h
    simpa [Matrix.toLpLin_apply] using hr
  simp only [rotMat, Matrix.mul_apply, Matrix.transpose_apply, sortedEigenMat, Matrix.of_apply,
    Matrix.diagonal_apply]
  calc
    ∑ x : Fin n, (∑ y : Fin n, sortedBasis hA i y * A y x) * sortedBasis hA j x
        = ∑ y : Fin n, sortedBasis hA i y * (A *ᵥ (fun r => sortedBasis hA j r)) y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = sortedEig hA j * ∑ y : Fin n, sortedBasis hA i y * sortedBasis hA j y := by
          rw [hcol, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by simp; ring
    _ = if i = j then sortedEig hA i else 0 := by
          have horth : ∑ y : Fin n, sortedBasis hA i y * sortedBasis hA j y =
              if i = j then 1 else 0 := by
            have h := (orthonormal_iff_ite.mp (sortedBasis hA).orthonormal) i j
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h
            simpa [dotProduct, mul_comm] using h
          rw [horth]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]

/-- **Bryan–Ivaki–Scheuer Lemma 3.2** (generalization of Brendle–Choi–Daskalopoulos Lemma 5
to the `m`-th subtrace `G_m`):
If `ξ` is a smooth lower support for `G_m(α)` at `x₀` and `Q` is any orthonormal eigenbasis of
`α(x₀)` ordered with ascending eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}`, then for every `i : Fin n`:
1. `ξ_{;i} = ∑_{k < m} α_{kk;i}`,
2. `ξ_{;ii} ≤ ∑_{k < m} α_{kk;ii} - 2 ∑_{k < m} ∑_{r ≥ D_m} (α_{kr;i})^2 / (λ_r - λ_k)`. -/
theorem lemma_3_2_subtrace_viscosity {M : Type*} [TopologicalSpace M] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM)
    (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hdiag : rotMat Q (α.val x₀) = Matrix.diagonal lam)
    {ξ : M → ℝ} (hξ : IsManifoldLowerSupportAt RM (fun x => subtrace m (α.val x)) ξ x₀)
    (i : Fin n) :
    let hA0 : (rotMat Q (α.val x₀)).IsHermitian := rotMat_isHermitian Q (α.val_symm x₀)
    let Dm := multCutoff hA0 m hm1 hmn
    rotVec Q (RM.grad ξ x₀) i =
      ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), rotTensor3 Q (α.deriv1 x₀) k k i ∧
    rotMat Q (RM.hess ξ x₀) i i ≤
      (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), rotTensor4 Q (α.deriv2 x₀) k k i i) -
      2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        ∑ r ∈ Finset.univ.filter (fun j : Fin n => Dm ≤ j.val),
          (rotTensor3 Q (α.deriv1 x₀) k r i) ^ 2 / (lam r - lam k) := by
  intro hA0 Dm
  obtain ⟨γ, A, hγ_cont, hγ0, hA_orth, hA0_eq, hA_cont, hA_peano, hξ_peano⟩ :=
    α.geodesic_peano2 x₀ Q hQ hQ' i
  have hAsym : ∀ s, (A s).IsHermitian := fun s => by
    obtain ⟨R, _, _, hAR⟩ := hA_orth s
    rw [hAR]
    exact rotMat_isHermitian R (α.val_symm (γ s))
  have hsub_eq : ∀ s, subtrace m (A s) = subtrace m (α.val (γ s)) := fun s => by
    obtain ⟨R, hR, hR', hAR⟩ := hA_orth s
    rw [hAR]
    exact subtrace_conj_orthogonal (α.val_symm (γ s)) hR hR' hmn
  have hξ_le_1d : ∀ᶠ s in 𝓝 (0 : ℝ), ξ (γ s) ≤ subtrace m (A s) := by
    have hpull := hγ_cont.tendsto.eventually
      (show ∀ᶠ x in 𝓝 (γ 0), ξ x ≤ subtrace m (α.val x) by rw [hγ0]; exact hξ.2.1)
    filter_upwards [hpull] with s hs
    rwa [hsub_eq s]
  have hξ0_1d : ξ (γ 0) = subtrace m (A 0) := by
    rw [hsub_eq 0, hγ0]
    exact hξ.2.2
  have h1d := subtrace_viscosity_1d hm1 hmn A hAsym lam hlam_mono (hA0_eq.trans hdiag)
    (fun a b => rotTensor3 Q (α.deriv1 x₀) a b i)
    (fun a b => rotTensor4 Q (α.deriv2 x₀) a b i i)
    (fun a b => rotTensor3_symm12 Q (α.deriv1 x₀) (α.deriv1_symm12 x₀) a b i)
    hA_peano hA_cont (fun s => ξ (γ s))
    (rotVec Q (RM.grad ξ x₀) i) (rotMat Q (RM.hess ξ x₀) i i)
    (by simpa [hγ0] using hξ_peano ξ hξ.1) hξ_le_1d hξ0_1d
  -- Match `multCutoff (hAsym 0) m` with `multCutoff hA0 m` (same matrix `A 0 = rotMat Q (α.val x₀)`!).
  have hDm_eq : multCutoff (hAsym 0) m hm1 hmn = Dm := by
    simp only [Dm]
    congr 1
  simpa only [hDm_eq] using h1d

/-- Swap permutation matrix `swapMat a b` exchanging indices `a` and `b`. -/
def swapMat {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = Equiv.swap a b c then 1 else 0

theorem swapMat_symm {n : ℕ} (a b : Fin n) : (swapMat a b)ᵀ = swapMat a b := by
  ext r c
  simp only [Matrix.transpose_apply, swapMat, Matrix.of_apply]
  have : (c = Equiv.swap a b r) ↔ (r = Equiv.swap a b c) := by
    constructor <;> intro h <;> rw [h, Equiv.swap_apply_self]
  simp [this]

theorem swapMat_mul_self {n : ℕ} (a b : Fin n) : swapMat a b * swapMat a b = 1 := by
  ext r c
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b r)]
  · simp [Equiv.swap_apply_self]
  · intro x _ hx
    have : r ≠ Equiv.swap a b x := by
      intro h; apply hx; rw [h, Equiv.swap_apply_self]
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem swapMat_transpose_mul {n : ℕ} (a b : Fin n) : (swapMat a b)ᵀ * swapMat a b = 1 := by
  rw [swapMat_symm, swapMat_mul_self]

theorem swapMat_mul_transpose {n : ℕ} (a b : Fin n) : swapMat a b * (swapMat a b)ᵀ = 1 := by
  rw [swapMat_symm, swapMat_mul_self]

/-- 2×2 45-degree Givens rotation matrix in the `(a, b)` plane (`a ≠ b`). -/
noncomputable def givens45Mat {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let s := 1 / Real.sqrt 2
  Matrix.of fun r c =>
    if r = a ∧ c = a then s
    else if r = b ∧ c = a then s
    else if r = a ∧ c = b then -s
    else if r = b ∧ c = b then s
    else if r = c then 1 else 0

theorem givens45Mat_transpose_mul {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (givens45Mat a b)ᵀ * givens45Mat a b = 1 := by
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, givens45Mat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi_a : i = a
  · subst i
    by_cases hj_a : j = a
    · subst j
      rw [Finset.sum_eq_add a b hab]
      · simp [hab.symm, hs2]; norm_num
      · intro r _ ⟨hra, hrb⟩; simp [hra, hrb]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hj_b : j = b
      · subst j
        rw [Finset.sum_eq_add a b hab]
        · simp [hab, hab.symm]
        · intro r _ ⟨hra, hrb⟩; simp [hra, hrb]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [Ne.symm hj_a, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hra : r = a
        · subst r; simp [hab, hj_a, hj_b, Ne.symm hj_a]
        · by_cases hrb : r = b
          · subst r; simp [hab.symm, hj_a, hj_b, Ne.symm hj_b]
          · simp [hra, hrb]
  · by_cases hi_b : i = b
    · subst i
      by_cases hj_a : j = a
      · subst j
        rw [Finset.sum_eq_add a b hab]
        · simp [hab, hab.symm]
        · intro r _ ⟨hra, hrb⟩; simp [hra, hrb]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hj_b : j = b
        · subst j
          rw [Finset.sum_eq_add a b hab]
          · simp [hab, hab.symm, hs2]; norm_num
          · intro r _ ⟨hra, hrb⟩; simp [hra, hrb]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [Ne.symm hj_b, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hra : r = a
          · subst r; simp [hab, hj_a, hj_b, Ne.symm hj_a]
          · by_cases hrb : r = b
            · subst r; simp [hab.symm, hj_a, hj_b, Ne.symm hj_b]
            · simp [hra, hrb]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j; simp [hi_a, hi_b]
        · simp [hi_a, hi_b, hij]
      · intro r _ hri
        by_cases hra : r = a
        · subst r; simp [hi_a, hi_b, hri]
        · by_cases hrb : r = b
          · subst r; simp [hi_a, hi_b, hri]
          · simp [hra, hrb, hri]
      · intro h; exact (h (Finset.mem_univ _)).elim

theorem givens45Mat_mul_transpose {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    givens45Mat a b * (givens45Mat a b)ᵀ = 1 :=
  mul_eq_one_comm.mp (givens45Mat_transpose_mul hab)

/-- Orthogonal swap preserves a diagonal matrix whenever `lam a = lam b`. -/
theorem rotMat_swapMat_diagonal {n : ℕ} (lam : Fin n → ℝ) {a b : Fin n} (hlam : lam a = lam b) :
    rotMat (swapMat a b) (Matrix.diagonal lam) = Matrix.diagonal lam := by
  ext i j
  rw [rotMat_apply]
  simp only [swapMat, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b i)]
  · rw [Finset.sum_eq_single (Equiv.swap a b j)]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, one_mul]
        by_cases hia : i = a
        · subst hia; simp [hlam]
        · by_cases hib : i = b
          · subst hib; simp [hlam]
          · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
      · have hne : Equiv.swap a b i ≠ Equiv.swap a b j := (Equiv.swap a b).injective.ne hij
        simp [hij, hne]
    · intro q _ hq; simp [hq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Orthogonal Givens 45° rotation preserves a diagonal matrix whenever `lam a = lam b`. -/
theorem rotMat_givens45Mat_diagonal {n : ℕ} (lam : Fin n → ℝ) {a b : Fin n}
    (hab : a ≠ b) (hlam : lam a = lam b) :
    rotMat (givens45Mat a b) (Matrix.diagonal lam) = Matrix.diagonal lam := by
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  ext i j
  rw [rotMat_apply]
  simp only [Matrix.diagonal_apply]
  have hdiag_sum :
      ∑ p : Fin n, ∑ q : Fin n, givens45Mat a b p i * givens45Mat a b q j *
        (if p = q then lam p else 0) =
      ∑ p : Fin n, givens45Mat a b p i * givens45Mat a b p j * lam p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdiag_sum]
  simp only [givens45Mat, Matrix.of_apply]
  by_cases hi_a : i = a
  · subst i
    by_cases hj_a : j = a
    · subst j
      rw [Finset.sum_eq_add a b hab]
      · simp [hab.symm, hlam, hs2]; ring
      · intro p _ ⟨hpa, hpb⟩; simp [hpa, hpb]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hj_b : j = b
      · subst j
        rw [Finset.sum_eq_add a b hab]
        · simp [hab, hab.symm, hlam]
        · intro p _ ⟨hpa, hpb⟩; simp [hpa, hpb]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [Ne.symm hj_a, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hpa : p = a
        · subst p; simp [hab, hj_a, hj_b, Ne.symm hj_a]
        · by_cases hpb : p = b
          · subst p; simp [hab.symm, hj_a, hj_b, Ne.symm hj_b]
          · simp [hpa, hpb]
  · by_cases hi_b : i = b
    · subst i
      by_cases hj_a : j = a
      · subst j
        rw [Finset.sum_eq_add a b hab]
        · simp [hab, hab.symm, hlam]
        · intro p _ ⟨hpa, hpb⟩; simp [hpa, hpb]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hj_b : j = b
        · subst j
          rw [Finset.sum_eq_add a b hab]
          · simp [hab, hab.symm, hlam, hs2]; ring
          · intro p _ ⟨hpa, hpb⟩; simp [hpa, hpb]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [Ne.symm hj_b, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hpa : p = a
          · subst p; simp [hab, hj_a, hj_b, Ne.symm hj_a]
          · by_cases hpb : p = b
            · subst p; simp [hab.symm, hj_a, hj_b, Ne.symm hj_b]
            · simp [hpa, hpb]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j; simp [hi_a, hi_b]
        · simp [hi_a, hi_b, hij]
      · intro p _ hpi
        by_cases hpa : p = a
        · subst p; simp [hi_a, hi_b, hpi]
        · by_cases hpb : p = b
          · subst p; simp [hi_a, hi_b, hpi]
          · simp [hpa, hpb, hpi]
      · intro h; exact (h (Finset.mem_univ _)).elim

set_option linter.unusedVariables.analyzeTactics true in
/-- Polarization of a symmetric bilinear form using `swapMat` and `givens45Mat`:
if `B` is symmetric (`B k l = B l k`) and for every orthogonal matrix `U` preserving
the `(m-1)`-eigenspace block `[lo, hi)` (where `lo ≤ m-1 < hi`), the diagonal trace
`∑ k < m, (Uᵀ B U)_{kk} = c` when `B_{kk} = 0` for `k < lo`,
then `B k l = if k = l then c else 0` for all `lo ≤ k, l < hi`. -/
theorem block_scalar_of_swap_and_givens {n : ℕ}
    (B : Fin n → Fin n → ℝ) (hBsym : ∀ k l, B k l = B l k)
    (lo hi : ℕ) (hlo_le : lo ≤ hi) (hhi_n : hi ≤ n) (c : ℝ)
    (hdiag : ∀ k : Fin n, lo ≤ k.val → k.val < hi → B k k = c)
    (hpair : ∀ k l : Fin n, lo ≤ k.val → k.val < hi → lo ≤ l.val → l.val < hi → k ≠ l →
      (1 / 2 : ℝ) * (B k k + 2 * B k l + B l l) = c) :
    ∀ k l : Fin n, lo ≤ k.val → k.val < hi → lo ≤ l.val → l.val < hi →
      B k l = if k = l then c else 0 := by
  clear hBsym hlo_le hhi_n
  intro k l hk1 hk2 hl1 hl2
  by_cases hkl : k = l
  · subst hkl; simp [hdiag k hk1 hk2]
  · simp only [hkl, ↓reduceIte]
    have h1 := hdiag k hk1 hk2
    have h2 := hdiag l hl1 hl2
    have h3 := hpair k l hk1 hk2 hl1 hl2 hkl
    linarith

/-- Helper: composition of orthogonal rotations `rotMat (Q * U) A = rotMat U (rotMat Q A)`. -/
theorem rotMat_mul {n : ℕ} (Q U A : Matrix (Fin n) (Fin n) ℝ) :
    rotMat (Q * U) A = rotMat U (rotMat Q A) := by
  simp only [rotMat, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Helper: `rotVec (Q * U) g i = rotVec U (rotVec Q g) i`. -/
theorem rotVec_mul {n : ℕ} (Q U : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (i : Fin n) :
    rotVec (Q * U) g i = rotVec U (rotVec Q g) i := by
  simp only [rotVec, Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- Helper: `rotTensor3 (Q * U) T a b c = rotTensor3 U (rotTensor3 Q T) a b c`. -/
theorem rotTensor3_mul {n : ℕ} (Q U : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    rotTensor3 (Q * U) T a b c = rotTensor3 U (rotTensor3 Q T) a b c := by
  simp only [rotTensor3, Matrix.mul_apply]
  -- Expand each `(Q * U)` entry and reorder sums.
  calc
    ∑ p, ∑ q, ∑ r,
        (∑ i, Q p i * U i a) * (∑ j, Q q j * U j b) * (∑ k, Q r k * U k c) * T p q r
        = ∑ p, ∑ q, ∑ r, ∑ i, ∑ j, ∑ k,
            U i a * U j b * U k c * (Q p i * Q q j * Q r k * T p q r) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => ?_
          calc
            (∑ i, Q p i * U i a) * (∑ j, Q q j * U j b) * (∑ k, Q r k * U k c) * T p q r
                = ∑ i, Q p i * U i a * ((∑ j, Q q j * U j b) * (∑ k, Q r k * U k c) * T p q r) := by
                  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i, ∑ j, Q p i * U i a * (Q q j * U j b) * ((∑ k, Q r k * U k c) * T p q r) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i, ∑ j, ∑ k, U i a * U j b * U k c * (Q p i * Q q j * Q r k * T p q r) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ j, ∑ k, U i a * U j b * U k c *
          (∑ p, ∑ q, ∑ r, Q p i * Q q j * Q r k * T p q r) := by
          -- Pull `i, j, k` out of `p, q, r`!
          have pull3 : ∀ (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
              (∑ p, ∑ q, ∑ r, ∑ i, ∑ j, ∑ k, f p q r i j k) =
              ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r, f p q r i j k := by
            intro f
            have s1 : ∀ p q, (∑ r, ∑ i, ∑ j, ∑ k, f p q r i j k) =
                ∑ i, ∑ j, ∑ k, ∑ r, f p q r i j k := fun p q => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            simp_rw [s1]
            have s2 : ∀ p, (∑ q, ∑ i, ∑ j, ∑ k, ∑ r, f p q r i j k) =
                ∑ i, ∑ j, ∑ k, ∑ q, ∑ r, f p q r i j k := fun p => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            simp_rw [s2]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          rw [pull3]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by
              simp_rw [Finset.mul_sum]

/-- Rotation-invariant first-derivative identity from Lemma 3.2(1):
for any orthogonal `U` commuting with `Matrix.diagonal lam`,
`∑_{k < m} ∑_{a, b} U a k * U b k * α_{ab;i} = ξ_{;i}`. -/
theorem subtrace_deriv1_rot_eq {M : Type*} [TopologicalSpace M] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM)
    (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hdiag : rotMat Q (α.val x₀) = Matrix.diagonal lam)
    {ξ : M → ℝ} (hξ : IsManifoldLowerSupportAt RM (fun x => subtrace m (α.val x)) ξ x₀)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hUdiag : rotMat U (Matrix.diagonal lam) = Matrix.diagonal lam)
    (i : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m),
      ∑ a : Fin n, ∑ b : Fin n, U a k * U b k * rotTensor3 Q (α.deriv1 x₀) a b i =
      rotVec Q (RM.grad ξ x₀) i := by
  have hQU : (Q * U)ᵀ * (Q * U) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q U, hQ, Matrix.one_mul, hU]
  have hQU' : (Q * U) * (Q * U)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ Qᵀ, hU', Matrix.one_mul, hQ']
  have hQUdiag : rotMat (Q * U) (α.val x₀) = Matrix.diagonal lam := by
    rw [rotMat_mul, hdiag, hUdiag]
  have hall : ∀ j : Fin n,
      rotVec (Q * U) (RM.grad ξ x₀) j =
      ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m),
        rotTensor3 (Q * U) (α.deriv1 x₀) k k j := fun j =>
    (lemma_3_2_subtrace_viscosity hm1 hmn α x₀ (Q * U) hQU hQU' lam hlam_mono hQUdiag hξ j).1
  have hsum : ∑ j : Fin n, U i j * rotVec (Q * U) (RM.grad ξ x₀) j =
      ∑ j : Fin n, U i j *
        ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m),
          rotTensor3 (Q * U) (α.deriv1 x₀) k k j :=
    Finset.sum_congr rfl fun j _ => by rw [hall j]
  have hUdot : ∀ p : Fin n, ∑ j : Fin n, U i j * U p j = if i = p then 1 else 0 := fun p => by
    have h1 : ∑ j : Fin n, U i j * U p j = (U * Uᵀ) i p := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hU', Matrix.one_apply]
  have hLHS : ∑ j : Fin n, U i j * rotVec (Q * U) (RM.grad ξ x₀) j =
      rotVec Q (RM.grad ξ x₀) i := by
    calc
      ∑ j : Fin n, U i j * rotVec (Q * U) (RM.grad ξ x₀) j
          = ∑ j : Fin n, ∑ p : Fin n, U i j * (U p j * rotVec Q (RM.grad ξ x₀) p) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [rotVec_mul, rotVec, Finset.mul_sum]
      _ = ∑ p : Fin n, ∑ j : Fin n, U i j * (U p j * rotVec Q (RM.grad ξ x₀) p) := Finset.sum_comm
      _ = ∑ p : Fin n, (if i = p then 1 else 0) * rotVec Q (RM.grad ξ x₀) p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← hUdot p, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = rotVec Q (RM.grad ξ x₀) i := by simp
  have hRHS :
      ∑ j : Fin n, U i j *
        ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m),
          rotTensor3 (Q * U) (α.deriv1 x₀) k k j =
      ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m),
        ∑ a : Fin n, ∑ b : Fin n, U a k * U b k * rotTensor3 Q (α.deriv1 x₀) a b i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      ∑ j : Fin n, U i j * rotTensor3 (Q * U) (α.deriv1 x₀) k k j
          = ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              U i j * (U a k * U b k * U c j * rotTensor3 Q (α.deriv1 x₀) a b c) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [rotTensor3_mul, rotTensor3]
            simp_rw [Finset.mul_sum]
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ j : Fin n,
              U i j * (U a k * U b k * U c j * rotTensor3 Q (α.deriv1 x₀) a b c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              (if i = c then 1 else 0) * (U a k * U b k * rotTensor3 Q (α.deriv1 x₀) a b c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [← hUdot c, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin n, ∑ b : Fin n, U a k * U b k * rotTensor3 Q (α.deriv1 x₀) a b i := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
  rw [← hRHS, ← hsum, hLHS]

/-- Column evaluation helper for `swapMat p k` (`r ↦ (swapMat p k) r s`). -/
theorem swapMat_apply_col {n : ℕ} (p k s : Fin n) (r : Fin n) :
    swapMat p k r s = if r = Equiv.swap p k s then 1 else 0 := rfl

set_option linter.unusedVariables.analyzeTactics true in
/-- Column evaluation helper for `givens45Mat k l * swapMat p k`. -/
theorem givens45_mul_swap_apply {n : ℕ} {k l p : Fin n} (hkl : k ≠ l) (r s : Fin n) :
    (givens45Mat k l * swapMat p k) r s = givens45Mat k l r (Equiv.swap p k s) := by
  clear hkl
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap p k s)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of the bilinear form `∑ a b, U a s * U b s * B a b` when `U = swapMat p k`. -/
theorem quad_swapMat {n : ℕ} (B : Fin n → Fin n → ℝ) (p k s : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, swapMat p k a s * swapMat p k b s * B a b =
      B (Equiv.swap p k s) (Equiv.swap p k s) := by
  simp only [swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap p k s)]
  · rw [Finset.sum_eq_single (Equiv.swap p k s)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `∑ a b, U a p * U b p * B a b` when `U = givens45Mat k l * swapMat p k` (`k ≠ l`). -/
theorem quad_givens45_mul_swap_self {n : ℕ} (B : Fin n → Fin n → ℝ)
    (hBsym : ∀ a b, B a b = B b a) {k l p : Fin n} (hkl : k ≠ l) :
    ∑ a : Fin n, ∑ b : Fin n,
        (givens45Mat k l * swapMat p k) a p * (givens45Mat k l * swapMat p k) b p * B a b =
      (1 / 2 : ℝ) * (B k k + 2 * B k l + B l l) := by
  have hs2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcol : ∀ r : Fin n, (givens45Mat k l * swapMat p k) r p =
      if r = k ∨ r = l then 1 / Real.sqrt 2 else 0 := by
    intro r
    rw [givens45_mul_swap_apply hkl, Equiv.swap_apply_left]
    simp only [givens45Mat, Matrix.of_apply]
    by_cases hrk : r = k
    · subst hrk; simp
    · by_cases hrl : r = l
      · subst hrl; simp [hrk]
      · simp [hrk, hrl, hkl]
  simp_rw [hcol]
  rw [Finset.sum_eq_add k l hkl]
  · rw [Finset.sum_eq_add k l hkl, Finset.sum_eq_add k l hkl]
    · simp only [true_or, or_true, ↓reduceIte]
      have hsym : B l k = B k l := hBsym l k
      rw [hsym]
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        simpa [sq] using hs2
      linear_combination (B k k + 2 * B k l + B l l) * hsq
    · intro b _ ⟨hbk, hbl⟩; simp [hbk, hbl]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ ⟨hbk, hbl⟩; simp [hbk, hbl]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ⟨hak, hal⟩; simp [hak, hal]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `∑ a b, U a s * U b s * B a b` when `U = givens45Mat k l * swapMat p k`
and `s ∉ {p, k, l}`: column `s` is just `e_s`! -/
theorem quad_givens45_mul_swap_other {n : ℕ} (B : Fin n → Fin n → ℝ)
    {k l p s : Fin n} (hkl : k ≠ l) (hsp : s ≠ p) (hsk : s ≠ k) (hsl : s ≠ l) :
    ∑ a : Fin n, ∑ b : Fin n,
        (givens45Mat k l * swapMat p k) a s * (givens45Mat k l * swapMat p k) b s * B a b =
      B s s := by
  have hcol : ∀ r : Fin n, (givens45Mat k l * swapMat p k) r s = if r = s then 1 else 0 := by
    intro r
    rw [givens45_mul_swap_apply hkl, Equiv.swap_apply_of_ne_of_ne hsp hsk]
    simp only [givens45Mat, Matrix.of_apply, hsk, hsl, and_false, ↓reduceIte]
  simp_rw [hcol]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Bryan–Ivaki–Scheuer Lemma 3.1 (Brendle–Choi–Daskalopoulos Lemma 5)**:
For any smooth lower support `ξ` of `λ_1 = G_1(α)` at `x₀`, in any sorted orthonormal eigenbasis `Q`
with multiplicity `D_1 = multCutoff hA0 1`:
1. `α_{kl;i} = δ_{kl} ξ_{;i}` for all `k, l < D_1` and all `i`,
2. `ξ_{;ii} ≤ α_{00;ii} - 2 ∑_{r ≥ D_1} (α_{0r;i})^2 / (λ_r - λ_0)`. -/
theorem lemma_3_1_bcd {M : Type*} [TopologicalSpace M] {n : ℕ} (hn : 1 ≤ n)
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM)
    (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hdiag : rotMat Q (α.val x₀) = Matrix.diagonal lam)
    {ξ : M → ℝ} (hξ : IsManifoldLowerSupportAt RM (fun x => subtrace 1 (α.val x)) ξ x₀)
    (i : Fin n) :
    let hA0 : (rotMat Q (α.val x₀)).IsHermitian := rotMat_isHermitian Q (α.val_symm x₀)
    let D1 := multCutoff hA0 1 (le_refl 1) hn
    (∀ k l : Fin n, k.val < D1 → l.val < D1 →
      rotTensor3 Q (α.deriv1 x₀) k l i = if k = l then rotVec Q (RM.grad ξ x₀) i else 0) ∧
    rotMat Q (RM.hess ξ x₀) i i ≤
      rotTensor4 Q (α.deriv2 x₀) ⟨0, by omega⟩ ⟨0, by omega⟩ i i -
      2 * ∑ r ∈ Finset.univ.filter (fun j : Fin n => D1 ≤ j.val),
        (rotTensor3 Q (α.deriv1 x₀) ⟨0, by omega⟩ r i) ^ 2 /
          (lam r - lam ⟨0, by omega⟩) := by
  intro hA0 D1
  have hsort_eq : sortedEig hA0 = lam := by
    have hD : (Matrix.diagonal lam).IsHermitian := by rwa [← hdiag]
    have h1 := sortedEig_diagonal hlam_mono hD
    exact (sortedEig_congr hA0 hD hdiag).trans h1
  have hlam_eq : ∀ k : Fin n, k.val < D1 → lam k = lam ⟨0, by omega⟩ := by
    intro k hk
    have h := sortedEig_eq_of_mem_block hA0 (le_refl 1) hn (Nat.zero_le _) hk
    simpa [hsort_eq] using h
  have hbase := lemma_3_2_subtrace_viscosity (le_refl 1) hn α x₀ Q hQ hQ' lam hlam_mono hdiag hξ i
  have hfilt1 : Finset.univ.filter (fun j : Fin n => j.val < 1) = {⟨0, by omega⟩} := by
    ext j; simp [Fin.ext_iff]
  refine ⟨?_, ?_⟩
  swap
  · have h2 := hbase.2
    rw [hfilt1, Finset.sum_singleton, Finset.sum_singleton] at h2
    exact h2
  let B : Fin n → Fin n → ℝ := fun a b => rotTensor3 Q (α.deriv1 x₀) a b i
  have hBsym : ∀ a b, B a b = B b a := fun a b =>
    rotTensor3_symm12 Q (α.deriv1 x₀) (α.deriv1_symm12 x₀) a b i
  have hblock := block_scalar_of_swap_and_givens B hBsym 0 D1 (Nat.zero_le _)
    (multCutoff_le_n hA0 (le_refl 1) hn) (rotVec Q (RM.grad ξ x₀) i)
    (fun k _ hk => by
      have hU := subtrace_deriv1_rot_eq (le_refl 1) hn α x₀ Q hQ hQ' lam hlam_mono hdiag hξ
        (swapMat ⟨0, by omega⟩ k) (swapMat_transpose_mul _ _) (swapMat_mul_transpose _ _)
        (rotMat_swapMat_diagonal lam (hlam_eq k hk).symm) i
      rw [hfilt1, Finset.sum_singleton] at hU
      simpa [B, quad_swapMat, Equiv.swap_apply_left] using hU)
    (fun k l _ hk _ hl hkl => by
      let U := givens45Mat k l * swapMat ⟨0, by omega⟩ k
      have hU1 : Uᵀ * U = 1 := by
        simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (givens45Mat k l)ᵀ (givens45Mat k l),
          givens45Mat_transpose_mul hkl, Matrix.one_mul, swapMat_transpose_mul]
      have hU2 : U * Uᵀ = 1 := by
        simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (swapMat ⟨0, by omega⟩ k) (swapMat ⟨0, by omega⟩ k)ᵀ,
          swapMat_mul_transpose, Matrix.one_mul, givens45Mat_mul_transpose hkl]
      have hUdiag : rotMat U (Matrix.diagonal lam) = Matrix.diagonal lam := by
        simp only [U]
        rw [rotMat_mul, rotMat_givens45Mat_diagonal lam hkl (by rw [hlam_eq k hk, hlam_eq l hl]),
          rotMat_swapMat_diagonal lam (hlam_eq k hk).symm]
      have hU := subtrace_deriv1_rot_eq (le_refl 1) hn α x₀ Q hQ hQ' lam hlam_mono hdiag hξ
        U hU1 hU2 hUdiag i
      rw [hfilt1, Finset.sum_singleton] at hU
      simpa [B, U, quad_givens45_mul_swap_self B hBsym hkl] using hU)
  intro k l hk hl
  exact hblock k l (Nat.zero_le _) hk (Nat.zero_le _) hl

/-- **Bryan–Ivaki–Scheuer Corollary 3.3 (`nabla-alpha`)**:
Suppose `α` is non-negative (`PosSemidef`) on `M` and `dim ker α ≥ m - 1` everywhere
(equivalently `λ_0 ≡ ... ≡ λ_{m-2} ≡ 0`). Then at every `x₀ ∈ M`, in any sorted orthonormal
eigenbasis `Q` of `α(x₀)` and for any smooth lower support `ξ` of `G_m(α)` at `x₀` and any `i : Fin n`:
1. `α_{kl;i} = 0` for all `k, l < D_1` whenever `λ_0(x₀) = 0` (i.e. `(∇_i α)|_{ker α × ker α} = 0`),
2. If `0 < λ_{m-1}(x₀)` (so `D_1 = m - 1`), then `α_{kl;i} = δ_{kl} ξ_{;i}` for all `m - 1 ≤ k, l < D_m`. -/
theorem corollary_3_3_nabla_alpha {M : Type*} [TopologicalSpace M] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hker : ∀ x, m - 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))))
    (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hdiag : rotMat Q (α.val x₀) = Matrix.diagonal lam)
    {ξ : M → ℝ} (hξ : IsManifoldLowerSupportAt RM (fun x => subtrace m (α.val x)) ξ x₀)
    (i : Fin n) :
    let hA0 : (rotMat Q (α.val x₀)).IsHermitian := rotMat_isHermitian Q (α.val_symm x₀)
    let D1 := multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn)
    let Dm := multCutoff hA0 m hm1 hmn
    (lam ⟨0, by omega⟩ = 0 →
      ∀ k l : Fin n, k.val < D1 → l.val < D1 → rotTensor3 Q (α.deriv1 x₀) k l i = 0) ∧
    (0 < lam ⟨m - 1, by omega⟩ →
      ∀ k l : Fin n, m - 1 ≤ k.val → k.val < Dm → m - 1 ≤ l.val → l.val < Dm →
        rotTensor3 Q (α.deriv1 x₀) k l i = if k = l then rotVec Q (RM.grad ξ x₀) i else 0) := by
  intro hA0 D1 Dm
  have hn : 1 ≤ n := le_trans hm1 hmn
  have hsort_eq : sortedEig hA0 = lam := by
    have hD : (Matrix.diagonal lam).IsHermitian := by rwa [← hdiag]
    have h1 := sortedEig_diagonal hlam_mono hD
    exact (sortedEig_congr hA0 hD hdiag).trans h1
  -- Part 1: when `lam 0 = 0`, the constant `0` function is a lower support for `G_1 = λ_1`!
  have hpart1 : lam ⟨0, by omega⟩ = 0 →
      ∀ k l : Fin n, k.val < D1 → l.val < D1 → rotTensor3 Q (α.deriv1 x₀) k l i = 0 := by
    intro hlam0
    have hzero_supp : IsManifoldLowerSupportAt RM (fun x => subtrace 1 (α.val x)) (fun _ => 0) x₀ := by
      refine ⟨RM.isSmoothFun_zero x₀, Filter.Eventually.of_forall fun x => posSemidef_subtrace_nonneg (hpsd x) 1, ?_⟩
      dsimp only
      have hsub : subtrace 1 (α.val x₀) = subtrace 1 (rotMat Q (α.val x₀)) :=
        (subtrace_conj_orthogonal (α.val_symm x₀) hQ hQ' hn).symm
      rw [hsub, subtrace_eq_sum hA0, hsort_eq]
      have hfilt1 : Finset.univ.filter (fun j : Fin n => j.val < 1) = {⟨0, by omega⟩} := by
        ext j; simp [Fin.ext_iff]
      rw [hfilt1, Finset.sum_singleton, hlam0]
    have hbcd := (lemma_3_1_bcd hn α x₀ Q hQ hQ' lam hlam_mono hdiag hzero_supp i).1
    intro k l hk hl
    have h := hbcd k l hk hl
    have hgrad0 : rotVec Q (RM.grad (fun _ => 0) x₀) i = 0 := by
      simp [rotVec, RM.grad_zero]
    rw [hgrad0] at h
    simpa using h
  refine ⟨hpart1, ?_⟩
  -- Part 2: when `0 < lam (m - 1)`.
  intro hlam_pos
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hbcd := (lemma_3_1_bcd hn α x₀ Q hQ hQ' lam hlam_mono hdiag hξ i).1
    intro k l _ hk _ hl
    exact hbcd k l hk hl
  have hm_gt1 : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hm_eq1)
  -- Since `dim ker α(x₀) ≥ m - 1`, we have `subtrace (m - 1) (α.val x₀) = 0`, so `lam r = 0` for `r < m - 1`!
  have hsub_m1 : subtrace (m - 1) (α.val x₀) = 0 :=
    (posSemidef_subtrace_eq_zero_iff_le_finrank_ker (hpsd x₀) (by omega)).mpr (hker x₀)
  have hlam_lt_zero : ∀ r : Fin n, r.val < m - 1 → lam r = 0 := by
    intro r hr
    have hrot_psd : (rotMat Q (α.val x₀)).PosSemidef := by
      have h := (hpsd x₀).conjTranspose_mul_mul_same Q
      simpa [rotMat, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
    have hsub_rot : subtrace (m - 1) (rotMat Q (α.val x₀)) = 0 := by
      unfold rotMat
      rw [subtrace_conj_orthogonal (α.val_symm x₀) hQ hQ' (by omega)]
      exact hsub_m1
    have h0 := (posSemidef_subtrace_eq_zero_iff hrot_psd (m - 1)).mp hsub_rot r hr
    simpa [hsort_eq] using h0
  have hlam0 : lam ⟨0, by omega⟩ = 0 := hlam_lt_zero ⟨0, by omega⟩ (show (0 : ℕ) < m - 1 by omega)
  have hD1_ge : m - 1 ≤ D1 := by
    have hsub : Finset.univ.filter (fun j : Fin n => j.val < m - 1) ⊆
        Finset.univ.filter (fun j : Fin n => sortedEig hA0 j ≤ sortedEig hA0 ⟨0, by omega⟩) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hsort_eq, hlam_lt_zero j hj, hlam0]
    calc
      m - 1 = (Finset.univ.filter (fun j : Fin n => j.val < m - 1)).card :=
        (card_filter_lt_fin (m - 1) (by omega)).symm
      _ ≤ D1 := Finset.card_le_card hsub
  have hB0 : ∀ r : Fin n, r.val < m - 1 → rotTensor3 Q (α.deriv1 x₀) r r i = 0 := fun r hr =>
    hpart1 hlam0 r r (lt_of_lt_of_le hr hD1_ge) (lt_of_lt_of_le hr hD1_ge)
  -- Split `Finset.univ.filter (·.val < m)` into `{r | r < m - 1}` and `{⟨m-1, _⟩}`!
  let p : Fin n := ⟨m - 1, by omega⟩
  have hfilt_split :
      Finset.univ.filter (fun r : Fin n => r.val < m) =
      insert p (Finset.univ.filter (fun r : Fin n => r.val < m - 1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, p, Fin.ext_iff]
    omega
  have hp_not_mem : p ∉ Finset.univ.filter (fun r : Fin n => r.val < m - 1) := by
    simp [p]
  have hlam_block : ∀ k : Fin n, m - 1 ≤ k.val → k.val < Dm → lam k = lam p := by
    intro k hk1 hk2
    have h := sortedEig_eq_of_mem_block hA0 hm1 hmn hk1 hk2
    simpa [hsort_eq, p] using h
  let B : Fin n → Fin n → ℝ := fun a b => rotTensor3 Q (α.deriv1 x₀) a b i
  have hBsym : ∀ a b, B a b = B b a := fun a b =>
    rotTensor3_symm12 Q (α.deriv1 x₀) (α.deriv1_symm12 x₀) a b i
  -- Apply `block_scalar_of_swap_and_givens` on `[m - 1, Dm)`!
  refine block_scalar_of_swap_and_givens B hBsym (m - 1) Dm (by have := le_multCutoff hA0 hm1 hmn; omega)
    (multCutoff_le_n hA0 hm1 hmn) (rotVec Q (RM.grad ξ x₀) i) ?_ ?_
  · intro k hk1 hk2
    have hU := subtrace_deriv1_rot_eq hm1 hmn α x₀ Q hQ hQ' lam hlam_mono hdiag hξ
      (swapMat p k) (swapMat_transpose_mul _ _) (swapMat_mul_transpose _ _)
      (rotMat_swapMat_diagonal lam (hlam_block k hk1 hk2).symm) i
    rw [hfilt_split, Finset.sum_insert hp_not_mem] at hU
    have hrest : ∑ r ∈ Finset.univ.filter (fun j : Fin n => j.val < m - 1),
        ∑ a : Fin n, ∑ b : Fin n, swapMat p k a r * swapMat p k b r * B a b = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [quad_swapMat]
      have hrp : r ≠ p := by intro h; rw [h] at hr; simp [p] at hr
      have hrk : r ≠ k := by intro h; rw [h] at hr; omega
      rw [Equiv.swap_apply_of_ne_of_ne hrp hrk]
      exact hB0 r hr
    have hp_term : ∑ a : Fin n, ∑ b : Fin n, swapMat p k a p * swapMat p k b p * B a b = B k k := by
      rw [quad_swapMat, Equiv.swap_apply_left]
    change (∑ a : Fin n, ∑ b : Fin n, swapMat p k a p * swapMat p k b p * B a b) +
      (∑ r ∈ Finset.univ.filter (fun j : Fin n => j.val < m - 1),
        ∑ a : Fin n, ∑ b : Fin n, swapMat p k a r * swapMat p k b r * B a b) =
      rotVec Q (RM.grad ξ x₀) i at hU
    rw [hp_term, hrest, add_zero] at hU
    exact hU
  · intro k l hk1 hk2 hl1 hl2 hkl
    let U := givens45Mat k l * swapMat p k
    have hU1 : Uᵀ * U = 1 := by
      simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (givens45Mat k l)ᵀ (givens45Mat k l),
        givens45Mat_transpose_mul hkl, Matrix.one_mul, swapMat_transpose_mul]
    have hU2 : U * Uᵀ = 1 := by
      simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (swapMat p k) (swapMat p k)ᵀ,
        swapMat_mul_transpose, Matrix.one_mul, givens45Mat_mul_transpose hkl]
    have hUdiag : rotMat U (Matrix.diagonal lam) = Matrix.diagonal lam := by
      simp only [U]
      rw [rotMat_mul, rotMat_givens45Mat_diagonal lam hkl (by rw [hlam_block k hk1 hk2, hlam_block l hl1 hl2]),
        rotMat_swapMat_diagonal lam (hlam_block k hk1 hk2).symm]
    have hU := subtrace_deriv1_rot_eq hm1 hmn α x₀ Q hQ hQ' lam hlam_mono hdiag hξ
      U hU1 hU2 hUdiag i
    rw [hfilt_split, Finset.sum_insert hp_not_mem] at hU
    have hrest : ∑ r ∈ Finset.univ.filter (fun j : Fin n => j.val < m - 1),
        ∑ a : Fin n, ∑ b : Fin n, U a r * U b r * B a b = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hrp : r ≠ p := by intro h; rw [h] at hr; simp [p] at hr
      have hrk : r ≠ k := by intro h; rw [h] at hr; omega
      have hrl : r ≠ l := by intro h; rw [h] at hr; omega
      rw [quad_givens45_mul_swap_other B hkl hrp hrk hrl]
      exact hB0 r hr
    have hp_term : ∑ a : Fin n, ∑ b : Fin n, U a p * U b p * B a b =
        (1 / 2 : ℝ) * (B k k + 2 * B k l + B l l) :=
      quad_givens45_mul_swap_self B hBsym hkl
    change (∑ a : Fin n, ∑ b : Fin n, U a p * U b p * B a b) +
      (∑ r ∈ Finset.univ.filter (fun j : Fin n => j.val < m - 1),
        ∑ a : Fin n, ∑ b : Fin n, U a r * U b r * B a b) =
      rotVec Q (RM.grad ξ x₀) i at hU
    rw [hp_term, hrest, add_zero] at hU
    exact hU

end CrtViscosity
