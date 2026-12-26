import CrtViscosity.Curvature.InverseConcave
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Matrix.Normed

/-!
# Genuine Smooth Curvature Functions & Proof of Andrews' Inverse Concavity (Assumption 2.1)

This module formalizes **Definition 1.3** and **Assumption 2.1** of Bryan–Ivaki–Scheuer (2023)
using genuine Fréchet derivatives (`fderiv ℝ`) on `Matrix (Fin n) (Fin n) ℝ` and genuine
concavity (`ConcaveOn ℝ {B | B.PosDef} (fun B => -Ψ B⁻¹)`):

- `symUnit i j`: the symmetric basis matrix `(E_{ij} + E_{ji}) / 2`,
- `SmoothHomogeneousCurvatureFn n Γ`: a genuine `C^2`, `O(n)`-invariant, positive, 1-homogeneous,
  strictly elliptic, inverse-concave curvature function `Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ`,
- **Proved** (not postulated!) from `SmoothHomogeneousCurvatureFn`:
  - `dA_symm` (symmetry of `Ψ^{ij}`),
  - `dA_diag_in_eigenframe` (via diagonal sign-flip conjugation),
  - `euler_one_homog` (via differentiating `t ↦ Ψ(t • A)` at `t = 1`),
  - `d2A_apply_self_eq_zero` (Euler's second identity `D²Ψ(B)(B, H) = 0`),
  - `inv_convex_ray` and Andrews' Eq. (2.1) directly from `ConcaveOn ℝ {B | B.PosDef} (fun B => -Ψ B⁻¹)`
    via the resolvent derivative `d/dt (B⁻¹ + t W)⁻¹ = -A(t) W A(t)` and midpoint convexity,
  - `toHomogeneousCurvatureFn : HomogeneousCurvatureFn n Γ`.
-/

open Filter Metric Set Topology
open scoped BigOperators Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

private lemma sc_clm_add_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (f g : V →L[ℝ] W) (x : V) :
    (f + g) x = f x + g x := rfl

private lemma sc_clm_smul_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousConstSMul ℝ W]
    (c : ℝ) (f : V →L[ℝ] W) (x : V) :
    (c • f) x = c • f x := rfl

private lemma sc_clm_sum_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W] {ι : Type*}
    (s : Finset ι) (f : ι → V →L[ℝ] W) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sc_clm_add_apply, ih]

private lemma hermitian_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  rw [Matrix.transpose_smul, hA]

private lemma hasDerivAt_matMul {n : ℕ} {f g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' g' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t :=
  hf.mul hg

private lemma hasDerivAt_matMul_const {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} (C : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => f s * C) (f' * C) t := by
  have h := hasDerivAt_matMul hf (hasDerivAt_const t C)
  simpa using h

/-! ## 1. Symmetric Basis Matrices & Fréchet Derivative Representation -/

/-- Symmetric matrix basis element `(E_{ij} + E_{ji}) / 2`. -/
def symUnit {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    ((if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then 1 else 0)) / 2

lemma symUnit_symm {n : ℕ} (i j : Fin n) : symUnit i j = symUnit j i := by
  ext a b; simp only [symUnit, Matrix.of_apply]; ring

lemma symUnit_isHermitian {n : ℕ} (i j : Fin n) : (symUnit i j).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext a b
  simp only [Matrix.transpose_apply, symUnit, Matrix.of_apply, and_comm]
  ring

/-- Any symmetric matrix `H` expands in the symmetric basis `symUnit i j` as
`H = ∑ i, ∑ j, H i j • symUnit i j`. -/
lemma hermitian_eq_sum_symUnit {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    H = ∑ i : Fin n, ∑ j : Fin n, H i j • symUnit i j := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symUnit, Matrix.of_apply]
  have h1 : ∀ i j : Fin n,
      H i j * (((if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then 1 else 0)) / 2) =
      (if i = a ∧ j = b then H a b / 2 else 0) + (if i = b ∧ j = a then H b a / 2 else 0) := by
    intro i j
    by_cases h1 : a = i ∧ b = j <;> by_cases h2 : a = j ∧ b = i
    · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; simp
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (a = b ∧ b = a) := fun ⟨hab, _⟩ => h2 ⟨hab, hab.symm⟩
      simp [hne]; ring
    · rcases h2 with ⟨rfl, rfl⟩
      have hne : ¬ (b = a ∧ a = b) := fun ⟨hba, _⟩ => h1 ⟨hba.symm, hba⟩
      simp [hne, h1]; ring
    · have hne1 : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ => h1 ⟨hi.symm, hj.symm⟩
      have hne2 : ¬ (i = b ∧ j = a) := fun ⟨hi, hj⟩ => h2 ⟨hj.symm, hi.symm⟩
      simp [h1, h2, hne1, hne2]
  simp_rw [h1, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin n, ∑ j : Fin n, (if i = a ∧ j = b then H a b / 2 else 0) = H a b / 2 := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [hia]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hs2 : ∑ i : Fin n, ∑ j : Fin n, (if i = b ∧ j = a then H b a / 2 else 0) = H b a / 2 := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · intro i _ hib; refine Finset.sum_eq_zero fun j _ => ?_; simp [hib]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hsym : H b a = H a b := congrFun (congrFun hH a) b
  rw [hs1, hs2, hsym]
  ring

/-- Orthogonal conjugation of `symUnit i j`:
`(Q * symUnit i j * Qᵀ) p q = (Q p i * Q q j + Q p j * Q q i) / 2`. -/
lemma mul_symUnit_mul_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j p q : Fin n) :
    (Q * symUnit i j * Qᵀ) p q = (Q p i * Q q j + Q p j * Q q i) / 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, symUnit, Matrix.of_apply]
  have hinner : ∀ x : Fin n,
      (∑ y : Fin n, Q p y * (((if y = i ∧ x = j then (1 : ℝ) else 0) +
          (if y = j ∧ x = i then 1 else 0)) / 2)) =
      (if x = j then Q p i / 2 else 0) + (if x = i then Q p j / 2 else 0) := by
    intro x
    have hsplit : ∀ y : Fin n,
        Q p y * (((if y = i ∧ x = j then (1 : ℝ) else 0) + (if y = j ∧ x = i then 1 else 0)) / 2) =
        (if y = i ∧ x = j then Q p i / 2 else 0) + (if y = j ∧ x = i then Q p j / 2 else 0) := by
      intro y
      by_cases h1 : y = i ∧ x = j <;> by_cases h2 : y = j ∧ x = i
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; simp
      · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
      · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
      · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · by_cases hxj : x = j <;> simp [hxj]
      · intro y _ hyi; simp [hyi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_single j]
      · by_cases hxi : x = i <;> simp [hxi]
      · intro y _ hyj; simp [hyj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp_rw [hinner, add_mul, Finset.sum_add_distrib]
  have s1 : ∑ x : Fin n, (if x = j then Q p i / 2 else 0) * Q q x = Q p i * Q q j / 2 := by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro x _ hxj; simp [hxj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have s2 : ∑ x : Fin n, (if x = i then Q p j / 2 else 0) * Q q x = Q p j * Q q i / 2 := by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro x _ hxi; simp [hxi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [s1, s2]; ring

/-- Continuous linear map `X ↦ rotMat Q X = Qᵀ * X * Q`. -/
def rotMatCLM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => rotMat Q X
      map_add' := fun X Y => by simp [rotMat, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp [rotMat] }

@[simp] lemma rotMatCLM_apply {n : ℕ} (Q X : Matrix (Fin n) (Fin n) ℝ) :
    rotMatCLM Q X = rotMat Q X := rfl

/-- Symmetric gradient matrix `matGrad Ψ A i j = fderiv ℝ Ψ A (symUnit i j)`. -/
def matGrad {n : ℕ} (Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ Ψ A (symUnit i j)

/-- Second-derivative 4-tensor `matHess Ψ A i j r s = fderiv ℝ (fderiv ℝ Ψ) A (symUnit i j) (symUnit r s)`. -/
def matHess {n : ℕ} (Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j r s : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ Ψ) A (symUnit i j) (symUnit r s)

lemma matGrad_isHermitian {n : ℕ} (Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : (matGrad Ψ A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, matGrad, Matrix.of_apply, symUnit_symm j i]

lemma fderiv_apply_hermitian {n : ℕ} (Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    fderiv ℝ Ψ A H = ∑ i : Fin n, ∑ j : Fin n, matGrad Ψ A i j * H i j := by
  conv_lhs => rw [hermitian_eq_sum_symUnit hH]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma fderiv2_apply_hermitian {n : ℕ} (Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    fderiv ℝ (fderiv ℝ Ψ) A H₁ H₂ =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        matHess Ψ A i j r s * H₁ i j * H₂ r s := by
  have h1 : fderiv ℝ (fderiv ℝ Ψ) A H₁ =
      ∑ i : Fin n, ∑ j : Fin n, H₁ i j • fderiv ℝ (fderiv ℝ Ψ) A (symUnit i j) := by
    conv_lhs => rw [hermitian_eq_sum_symUnit hH₁]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [h1, sc_clm_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sc_clm_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sc_clm_smul_apply, smul_eq_mul]
  conv_lhs => rw [hermitian_eq_sum_symUnit hH₂]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul]
  change H₁ i j * (H₂ r s * matHess Ψ A i j r s) = _
  ring

/-! ## 2. Orthogonal Equivariance & Sign-Flip Diagonalization -/

lemma fderiv_orth_equiv {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (horth : ∀ A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → Ψ (rotMat Q A) = Ψ A)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hdiff : DifferentiableAt ℝ Ψ (rotMat Q A)) (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ Ψ (rotMat Q A) (rotMat Q H) = fderiv ℝ Ψ A H := by
  have hcomp : Ψ ∘ rotMatCLM Q = Ψ := funext fun X => horth X Q hQ hQ'
  have hd : HasFDerivAt (Ψ ∘ rotMatCLM Q) ((fderiv ℝ Ψ (rotMat Q A)).comp (rotMatCLM Q)) A :=
    hdiff.hasFDerivAt.comp A (rotMatCLM Q).hasFDerivAt
  rw [hcomp] at hd
  exact (DFunLike.congr_fun hd.fderiv H).symm

lemma matGrad_rotMat {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (horth : ∀ A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → Ψ (rotMat Q A) = Ψ A)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hdiff : DifferentiableAt ℝ Ψ (rotMat Q A)) (i j : Fin n) :
    matGrad Ψ (rotMat Q A) i j = rotMat Q (matGrad Ψ A) i j := by
  let H := Q * symUnit i j * Qᵀ
  have hH_sym : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hsu := symUnit_isHermitian i j
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsu
    simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, hsu, Matrix.mul_assoc]
  have hrotH : rotMat Q H = symUnit i j := by
    simp only [rotMat, H, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, Matrix.mul_one]
  have h1 : matGrad Ψ (rotMat Q A) i j = fderiv ℝ Ψ (rotMat Q A) (rotMat Q H) := by
    simp [matGrad, hrotH]
  rw [h1, fderiv_orth_equiv horth hQ hQ' hdiff H, fderiv_apply_hermitian Ψ A hH_sym, rotMat_apply]
  have hmat : ∀ p q : Fin n, matGrad Ψ A p q * H p q =
      (Q p i * Q q j * matGrad Ψ A p q + Q p j * Q q i * matGrad Ψ A p q) / 2 := fun p q => by
    rw [show H p q = (Q p i * Q q j + Q p j * Q q i) / 2 from mul_symUnit_mul_transpose Q i j p q]
    ring
  simp_rw [hmat, ← Finset.sum_div, Finset.sum_add_distrib]
  have hswap : ∑ p : Fin n, ∑ q : Fin n, Q p j * Q q i * matGrad Ψ A p q =
      ∑ p : Fin n, ∑ q : Fin n, Q p i * Q q j * matGrad Ψ A p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hsym := congrFun (congrFun (matGrad_isHermitian Ψ A) p) q
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hsym
    rw [hsym]; ring
  rw [hswap]; ring

/-- Diagonal sign-flip matrix with `-1` at index `i` and `+1` elsewhere. -/
def signFlipMat {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k => if k = i then (-1 : ℝ) else 1

lemma signFlipMat_transpose {n : ℕ} (i : Fin n) : (signFlipMat i)ᵀ = signFlipMat i := by
  simp [signFlipMat]

lemma signFlipMat_mul_self {n : ℕ} (i : Fin n) : signFlipMat i * signFlipMat i = 1 := by
  ext a b
  simp only [signFlipMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; split_ifs <;> norm_num
  · simp [hab]

lemma rotMat_signFlipMat_diagonal {n : ℕ} (i : Fin n) (lam : Fin n → ℝ) :
    rotMat (signFlipMat i) (Matrix.diagonal lam) = Matrix.diagonal lam := by
  ext a b
  rw [rotMat, signFlipMat_transpose]
  simp only [signFlipMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; split_ifs <;> ring
  · simp [hab]

lemma rotMat_signFlipMat_symUnit_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rotMat (signFlipMat i) (symUnit i j) = -symUnit i j := by
  ext a b
  rw [rotMat_apply]
  simp only [signFlipMat, Matrix.diagonal_apply, Matrix.neg_apply, symUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases h1 : a = i ∧ b = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij.symm]
      · by_cases h2 : a = j ∧ b = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij.symm]
        · simp [h1, h2]
    · intro q _ hqb; simp [hqb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro p _ hpa; refine Finset.sum_eq_zero fun q _ => ?_; simp [hpa]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- **Diagonalization of `Ψ^{ij}` in any eigenframe (PROVED via diagonal sign-flip!)**:
If `Ψ` is `O(n)`-invariant and differentiable at `A` (with `rotMat Q A = diag(lam)`), then
`rotMat Q (matGrad Ψ A)` is diagonal (`i ≠ j → rotMat Q (matGrad Ψ A) i j = 0`). -/
theorem matGrad_diag_in_eigenframe {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (horth : ∀ A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → Ψ (rotMat Q A) = Ψ A)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (hdiag : rotMat Q A = Matrix.diagonal lam)
    (hdiff : DifferentiableAt ℝ Ψ (rotMat Q A))
    {i j : Fin n} (hij : i ≠ j) :
    rotMat Q (matGrad Ψ A) i j = 0 := by
  rw [← matGrad_rotMat horth hQ hQ' hdiff i j, hdiag]
  have hS1 : (signFlipMat i)ᵀ * signFlipMat i = 1 := by
    rw [signFlipMat_transpose, signFlipMat_mul_self]
  have hS2 : signFlipMat i * (signFlipMat i)ᵀ = 1 := by
    rw [signFlipMat_transpose, signFlipMat_mul_self]
  have hD_diff : DifferentiableAt ℝ Ψ (rotMat (signFlipMat i) (Matrix.diagonal lam)) := by
    rw [rotMat_signFlipMat_diagonal, ← hdiag]; exact hdiff
  have heq := fderiv_orth_equiv horth hS1 hS2 hD_diff (symUnit i j)
  rw [rotMat_signFlipMat_diagonal, rotMat_signFlipMat_symUnit_of_ne hij, map_neg] at heq
  simp only [matGrad, Matrix.of_apply]
  linarith

/-! ## 3. Euler's First & Second Identities for 1-Homogeneous Functions -/

/-- **Euler's first identity (PROVED!)**: if `Ψ(t • A) = t * Ψ(A)` for `t > 0` and `Ψ` is
differentiable at `A`, then `fderiv ℝ Ψ A A = Ψ A`. -/
theorem fderiv_self_of_one_homog {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hhom : ∀ t : ℝ, 0 < t → Ψ (t • A) = t * Ψ A)
    (hdiff : DifferentiableAt ℝ Ψ A) :
    fderiv ℝ Ψ A A = Ψ A := by
  have hd1 : HasDerivAt (fun t : ℝ => Ψ (t • A)) (fderiv ℝ Ψ A A) 1 := by
    have hsm : HasDerivAt (fun t : ℝ => t • A) A 1 :=
      ((hasDerivAt_id (1 : ℝ)).smul_const A).congr_deriv (one_smul ℝ A)
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ A) ((1 : ℝ) • A) := by simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 1 hsm
  have hd2 : HasDerivAt (fun t : ℝ => t * Ψ A) (Ψ A) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Ψ A)
  have hev : (fun t : ℝ => Ψ (t • A)) =ᶠ[𝓝 (1 : ℝ)] fun t => t * Ψ A := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hhom t ht
  exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2

/-- **Euler's second identity (PROVED!)**: if `Ψ` is `C^2` near `A` and 1-homogeneous on positive
scalings near `A`, then `fderiv ℝ (fderiv ℝ Ψ) A A H = 0` for every `H`. -/
theorem fderiv2_self_of_one_homog {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hC2 : ContDiffAt ℝ 2 Ψ A)
    (hhom : ∀ᶠ X in 𝓝 A, ∀ t : ℝ, 0 < t → Ψ (t • X) = t * Ψ X)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ Ψ) A A H = 0 := by
  -- For `t` near `1`, `fderiv ℝ Ψ (t • A) = fderiv ℝ Ψ A`!
  have hev_fderiv : (fun t : ℝ => fderiv ℝ Ψ (t • A) H) =ᶠ[𝓝 (1 : ℝ)] fun _ => fderiv ℝ Ψ A H := by
    have hdiff_ev : ∀ᶠ X in 𝓝 A, DifferentiableAt ℝ Ψ X :=
      (hC2.eventually (by norm_num)).mono fun X hX => hX.differentiableAt (by norm_num)
    have ht_sm : Filter.Tendsto (fun t : ℝ => t • A) (𝓝 (1 : ℝ)) (𝓝 A) := by
      have hc : Continuous (fun t : ℝ => t • A) := continuous_id.smul continuous_const
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1),
      ht_sm.eventually hdiff_ev] with t ht hdiff_tA
    have hcomp : (fun X => t * Ψ X) =ᶠ[𝓝 A] fun X => Ψ (t • X) :=
      hhom.mono fun X hX => (hX t ht).symm
    have hL : HasFDerivAt (fun X => Ψ (t • X)) ((fderiv ℝ Ψ (t • A)).comp (t • ContinuousLinearMap.id ℝ _)) A :=
      hdiff_tA.hasFDerivAt.comp A ((ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul t)
    have hR : HasFDerivAt (fun X => t * Ψ X) (t • fderiv ℝ Ψ A) A :=
      (hC2.differentiableAt (by norm_num)).hasFDerivAt.const_mul t
    have heq := (hL.congr_of_eventuallyEq hcomp).unique hR
    have hH := DFunLike.congr_fun heq H
    simp only [ContinuousLinearMap.comp_apply, sc_clm_smul_apply,
      ContinuousLinearMap.id_apply] at hH
    rw [map_smul, smul_eq_mul, smul_eq_mul] at hH
    exact mul_left_cancel₀ (ne_of_gt ht) hH
  have hd_fderiv : HasDerivAt (fun t : ℝ => fderiv ℝ Ψ (t • A) H)
      (fderiv ℝ (fderiv ℝ Ψ) A A H) 1 := by
    have hD : DifferentiableAt ℝ (fderiv ℝ Ψ) A :=
      (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsm : HasDerivAt (fun t : ℝ => t • A) A 1 :=
      ((hasDerivAt_id (1 : ℝ)).smul_const A).congr_deriv (one_smul ℝ A)
    have hfd : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) A) ((1 : ℝ) • A) := by
      simpa using hD.hasFDerivAt
    have h1 := hfd.comp_hasDerivAt 1 hsm
    exact ((ContinuousLinearMap.apply ℝ ℝ H).hasFDerivAt.comp_hasDerivAt 1 h1)
  have hd_const : HasDerivAt (fun _ : ℝ => fderiv ℝ Ψ A H) 0 1 := hasDerivAt_const 1 _
  exact (hd_fderiv.congr_of_eventuallyEq hev_fderiv.symm).unique hd_const

/-! ## 4. Matrix Inversion Calculus & Proof of `inv_convex_ray` from `ConcaveOn` -/

/-- Continuity of matrix inversion at any nonsingular matrix (via Cramer's rule `det⁻¹ • adjugate`). -/
lemma continuousAt_matrix_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => X⁻¹) M := by
  have hdet_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X.det) := continuous_id.matrix_det
  have hdet_ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp hM
  have hadj_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X.adjugate) := by
    change Continuous (fun (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) => X.adjugate i j)
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    simp only [Matrix.adjugate_apply]
    have hupd : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X.updateRow j (Pi.single i (1 : ℝ))) := by
      change Continuous (fun (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) =>
        X.updateRow j (Pi.single i (1 : ℝ)) a b)
      rw [continuous_pi_iff]; intro a; rw [continuous_pi_iff]; intro b
      by_cases haj : a = j
      · subst haj; simp [Matrix.updateRow_self]; exact continuous_const
      · simp [Matrix.updateRow_ne haj]
        exact (continuous_apply b).comp (continuous_apply a)
    exact continuous_id.matrix_det.comp hupd
  have hformula : (fun X : Matrix (Fin n) (Fin n) ℝ => X⁻¹) =ᶠ[𝓝 M]
      fun X => X.det⁻¹ • X.adjugate := by
    have hopen : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | X.det ≠ 0} :=
      isOpen_ne.preimage hdet_cont
    filter_upwards [hopen.mem_nhds hdet_ne] with X hX
    rw [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hX)]
    simp [Units.val_inv_eq_inv_val]
  exact ((hdet_cont.continuousAt.inv₀ hdet_ne).smul hadj_cont.continuousAt).congr hformula.symm

/-- First derivative of `t ↦ (B⁻¹ + t • W)⁻¹` near `0` via the resolvent identity
`X⁻¹ - Y⁻¹ = -X⁻¹ (X - Y) Y⁻¹`. -/
lemma hasDerivAt_inv_add_smul {n : ℕ} {B W : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => (B⁻¹ + s • W)⁻¹)
        (-(B⁻¹ + t • W)⁻¹ * W * (B⁻¹ + t • W)⁻¹) t := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => B⁻¹ + s • W
  have hM_cont : Continuous M := continuous_const.add (continuous_id.smul continuous_const)
  have hM0_unit : IsUnit (M 0).det := by
    have hinv_det : (B⁻¹).det = B.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_of_isUnit hB, Units.val_inv_eq_inv_val]
      rfl
    simp only [M, zero_smul, add_zero, hinv_det]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (isUnit_iff_ne_zero.mp hB))
  have hopen : IsOpen {s : ℝ | IsUnit (M s).det} := by
    have heq : {s : ℝ | IsUnit (M s).det} = {s : ℝ | (M s).det ≠ 0} := by
      ext s; exact isUnit_iff_ne_zero
    rw [heq]
    exact isOpen_ne.preimage (continuous_id.matrix_det.comp hM_cont)
  filter_upwards [hopen.mem_nhds hM0_unit] with t ht
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hA_cont : ContinuousAt (fun s => (M s)⁻¹) t :=
    (continuousAt_matrix_inv ht).comp hM_cont.continuousAt
  have htend : Tendsto (fun h : ℝ => -((M (t + h))⁻¹ * W * (M t)⁻¹)) (𝓝[≠] (0 : ℝ))
      (𝓝 (-(M t)⁻¹ * W * (M t)⁻¹)) := by
    have hc : ContinuousAt (fun h : ℝ => -((M (t + h))⁻¹ * W * (M t)⁻¹)) 0 := by
      have h1 : ContinuousAt (fun h : ℝ => (M (t + h))⁻¹) 0 := by
        have hadd : ContinuousAt (fun h : ℝ => t + h) 0 := continuousAt_const.add continuousAt_id
        have hA_t0 : ContinuousAt (fun s => (M s)⁻¹) (t + 0) := by simpa using hA_cont
        exact hA_t0.comp hadd
      exact ((h1.mul continuousAt_const).mul continuousAt_const).neg
    have hneg_eq : -((M (t + 0))⁻¹ * W * (M t)⁻¹) = -(M t)⁻¹ * W * (M t)⁻¹ := by
      simp
    rw [← hneg_eq]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hadd_t : Tendsto (fun h : ℝ => t + h) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
    have hadd0 : ContinuousAt (fun h : ℝ => t + h) 0 := continuousAt_const.add continuousAt_id
    simpa using hadd0.tendsto.mono_left nhdsWithin_le_nhds
  have hnhds : ∀ᶠ h in 𝓝[≠] (0 : ℝ), IsUnit (M (t + h)).det ∧ h ≠ 0 :=
    (hadd_t.eventually (hopen.mem_nhds ht)).and self_mem_nhdsWithin
  filter_upwards [hnhds] with h ⟨hunit_th, hh0⟩
  -- Resolvent identity: `(M (t + h))⁻¹ - (M t)⁻¹ = -(h • ((M (t + h))⁻¹ * W * (M t)⁻¹))`.
  have hdiff : M (t + h) - M t = h • W := by
    simp only [M, add_smul]; abel
  have hres : (M (t + h))⁻¹ - (M t)⁻¹ = -((M (t + h))⁻¹ * (h • W) * (M t)⁻¹) := by
    have hL : (M (t + h))⁻¹ * M (t + h) = 1 := Matrix.nonsing_inv_mul _ hunit_th
    have hR : M t * (M t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ht
    calc
      (M (t + h))⁻¹ - (M t)⁻¹
          = (M (t + h))⁻¹ * (M t * (M t)⁻¹) - ((M (t + h))⁻¹ * M (t + h)) * (M t)⁻¹ := by
            rw [hL, hR, Matrix.mul_one, Matrix.one_mul]
      _ = -((M (t + h))⁻¹ * (M (t + h) - M t) * (M t)⁻¹) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = -((M (t + h))⁻¹ * (h • W) * (M t)⁻¹) := by rw [hdiff]
  change -((M (t + h))⁻¹ * W * (M t)⁻¹) = h⁻¹ • ((M (t + h))⁻¹ - (M t)⁻¹)
  rw [hres]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul, inv_mul_cancel₀ hh0,
    one_smul]

/-- For a convex 1D function on an open neighborhood of `0` with Peano-2 expansion `f0 + f1 s + (f2/2) s²`,
we must have `0 ≤ f2`. -/
lemma nonneg_peano2_of_convex {f : ℝ → ℝ} {f0 f1 f2 : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ)) (hconv : ConvexOn ℝ U f) (hp : HasPeano2At f f0 f1 f2) :
    0 ≤ f2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hU
  -- For `0 < s < δ`, midpoint convexity gives `2 * f 0 ≤ f s + f (-s)`.
  have hmid : ∀ s : ℝ, 0 < s → s < δ → 0 ≤ (f s - (f0 + f1 * s + (f2 / 2) * s ^ 2)) +
      (f (-s) - (f0 + f1 * (-s) + (f2 / 2) * (-s) ^ 2)) + f2 * s ^ 2 := by
    intro s hspos hsδ
    have hsU : s ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hspos]; exact hsδ)
    have hnsU : -s ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hspos]; exact hsδ)
    have h0eq : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (-s) = 0 := by simp [smul_eq_mul]
    have hc := hconv.2 hsU hnsU (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [h0eq] at hc
    have hf0 : f 0 = f0 := by
      rw [HasPeano2At, Asymptotics.isLittleO_iff] at hp
      have h1 := (hp zero_lt_one).self_of_nhds
      simp only [mul_zero, add_zero, zero_pow two_ne_zero, norm_zero, Real.norm_eq_abs] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    simp only [smul_eq_mul] at hc
    linarith
  -- Choose `c = (-f2) / 4 > 0` in `isLittleO_iff`.
  rw [HasPeano2At, Asymptotics.isLittleO_iff] at hp
  have hc_pos : 0 < (-f2) / 4 := by linarith
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp (hp hc_pos)
  let s : ℝ := min (δ / 2) (r / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδpos) (half_pos hrpos)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hs_lt_r : s < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrpos)
  have hb1 := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt_r)
  have hb2 := hr (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]; exact hs_lt_r)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] at hb1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, neg_sq, abs_of_nonneg (sq_nonneg s)] at hb2
  have hm := hmid s hs_pos hs_lt_δ
  have h1 := (abs_le.mp hb1).2
  have h2 := (abs_le.mp hb2).2
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  nlinarith

/-! ## 5. Genuine `SmoothHomogeneousCurvatureFn` Structure & Automatic Bridge -/

/-- **Genuine Assumption 2.1 (Bryan–Ivaki–Scheuer 2023)**:
A real-valued function `Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ` on symmetric matrices with eigenvalues in
an open convex symmetric cone `Γ ⊇ Γ_+` which is:
1. `C^2` at every `Γ`-admissible symmetric matrix,
2. `O(n)`-invariant (`Ψ(Qᵀ A Q) = Ψ(A)`),
3. positive, one-homogeneous near every `Γ`-admissible symmetric matrix (`Ψ(t X) = t Ψ(X)` for `t > 0`),
   and normalized (`Ψ(I) = n`),
4. strictly elliptic (`matGrad Ψ A` positive definite at every `Γ`-admissible symmetric `A`),
5. **inverse concave** (`ConcaveOn ℝ {B | B.PosDef} (fun B => -Ψ B⁻¹)`).

Every derivative field, diagonalization, Euler identity, continuity, and Andrews' inequality Eq. (2.1)
is **proved** directly from these genuine properties (zero postulated derivative formulas!). -/
structure SmoothHomogeneousCurvatureFn (n : ℕ) (Γ : CurvatureCone n) where
  val : Matrix (Fin n) (Fin n) ℝ → ℝ
  smooth : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ContDiffAt ℝ 2 val A
  orth_inv : ∀ A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → val (rotMat Q A) = val A
  pos : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → 0 < val A
  one_homog_nhds : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier →
    ∀ᶠ X in 𝓝 A, ∀ t : ℝ, 0 < t → val (t • X) = t * val X
  normalized : val 1 = (n : ℝ)
  strictly_elliptic : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → (matGrad val A).PosDef
  inverse_concave : ConcaveOn ℝ {B : Matrix (Fin n) (Fin n) ℝ | B.PosDef} (fun B => -val B⁻¹)

/-- Helper: if `rotMat Q B = Matrix.diagonal μ` with `μ j > 0` for all `j`, then `B.PosDef`. -/
lemma posDef_of_rotMat_diagonal_pos {n : ℕ} {B Q : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hQ' : Q * Qᵀ = 1) (hdiag : rotMat Q B = Matrix.diagonal μ) (hμ : ∀ j, 0 < μ j) :
    B.PosDef := by
  have hB_eq : B = Q * Matrix.diagonal μ * Qᵀ := by
    calc
      B = 1 * B * 1 := by simp
      _ = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQ']
      _ = Q * (Qᵀ * B * Q) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal μ * Qᵀ := by rw [← rotMat, hdiag]
  have hB_sym : B.IsHermitian := by
    rw [hB_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hB_sym, fun v hv => ?_⟩
  let w : Fin n → ℝ := Qᵀ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv
    have : Q *ᵥ w = 0 := by simp [hw0]
    simpa [w, Matrix.mulVec_mulVec, hQ'] using this
  have hquad : star v ⬝ᵥ (B *ᵥ v) = ∑ j : Fin n, μ j * (w j) ^ 2 := by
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

/-- Helper: if `B.PosDef`, then `IsUnit B.det`, `B⁻¹.PosDef`, and `sortedEig B ∈ Γ.carrier`. -/
lemma posDef_inv_and_admissible {n : ℕ} (Γ : CurvatureCone n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) :
    IsUnit B.det ∧ B⁻¹.PosDef ∧ sortedEig hB.isHermitian ∈ Γ.carrier := by
  have hdet_pos : 0 < B.det := hB.det_pos
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos)
  have hinv_sym : B⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    have hsym := hB.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
    rw [hsym]
  have hinv_pos : B⁻¹.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hinv_sym, fun v hv => ?_⟩
    let u : Fin n → ℝ := B⁻¹ *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hv
      have h1 : B *ᵥ u = 0 := by simp [hu0]
      rwa [show B *ᵥ u = v by simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit]] at h1
    have hv_eq : v = B *ᵥ u := by simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit]
    have hquad : star v ⬝ᵥ (B⁻¹ *ᵥ v) = star u ⬝ᵥ (B *ᵥ u) := by
      simp only [star_trivial]
      have hBu : B⁻¹ *ᵥ v = u := rfl
      rw [hBu]
      conv_lhs => rw [hv_eq]
      exact dotProduct_comm _ _
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hu_ne
  have hadm : sortedEig hB.isHermitian ∈ Γ.carrier :=
    Γ.contains_pos _ fun i => by simpa [sortedEig] using hB.eigenvalues_pos (sortedPerm hB.isHermitian i)
  exact ⟨hunit, hinv_pos, hadm⟩

/-- Helper: for positive definite `M₀` and symmetric `W`, `{t : ℝ | (M₀ + t • W).PosDef} ∈ 𝓝 0`. -/
lemma eventually_posDef_add_smul {n : ℕ} {M₀ W : Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : M₀.PosDef) (hW : W.IsHermitian) :
    {t : ℝ | (M₀ + t • W).PosDef} ∈ 𝓝 (0 : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    filter_upwards with t
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM₀.isHermitian.add (hermitian_smul_real hW t), fun v hv => (hv (funext fun i => i.elim0)).elim⟩
  · -- Lower bound `vᵀ M₀ v ≥ λ_min * ∑ v_i^2` with `λ_min > 0`!
    let lam0 : ℝ := sortedEig hM₀.isHermitian ⟨0, Nat.pos_of_ne_zero hn0⟩
    have hlam0_pos : 0 < lam0 := by
      simpa [lam0, sortedEig] using hM₀.eigenvalues_pos (sortedPerm hM₀.isHermitian ⟨0, Nat.pos_of_ne_zero hn0⟩)
    let MW : ℝ := ∑ i : Fin n, ∑ j : Fin n, |W i j|
    have hMW_nn : 0 ≤ MW := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    let ε : ℝ := lam0 / (MW + 1)
    have hε_pos : 0 < ε := div_pos hlam0_pos (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM₀.isHermitian.add (hermitian_smul_real hW t), fun v hv => ?_⟩
    -- Diagonalize `M₀` via `sortedEigenMat` to get `vᵀ M₀ v ≥ lam0 * ∑ v_i^2`.
    let Q := sortedEigenMat hM₀.isHermitian
    have hQ' := sortedEigenMat_mul_transpose hM₀.isHermitian
    have hdiag := rotMat_sortedEigenMat hM₀.isHermitian
    have hM0_lb : lam0 * (∑ i : Fin n, (v i) ^ 2) ≤ star v ⬝ᵥ (M₀ *ᵥ v) := by
      let u : Fin n → ℝ := Qᵀ *ᵥ v
      have hu_norm : ∑ j : Fin n, (u j) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
        have h1 : ∀ j, u j = rotVec Q v j := fun j => by
          simp [u, rotVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        simp_rw [h1]
        exact rotVec_norm_sq hQ' v
      have hquad : star v ⬝ᵥ (M₀ *ᵥ v) = ∑ j : Fin n, sortedEig hM₀.isHermitian j * (u j) ^ 2 := by
        have hM_eq : M₀ = Q * Matrix.diagonal (sortedEig hM₀.isHermitian) * Qᵀ := by
          calc
            M₀ = 1 * M₀ * 1 := by simp
            _ = (Q * Qᵀ) * M₀ * (Q * Qᵀ) := by rw [hQ']
            _ = Q * (Qᵀ * M₀ * Q) * Qᵀ := by simp [Matrix.mul_assoc]
            _ = Q * Matrix.diagonal (sortedEig hM₀.isHermitian) * Qᵀ := by rw [← rotMat, hdiag]
        have h1 : M₀ *ᵥ v = Q *ᵥ (Matrix.diagonal (sortedEig hM₀.isHermitian) *ᵥ u) := by
          conv_lhs => rw [hM_eq]
          simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change u ⬝ᵥ (Matrix.diagonal (sortedEig hM₀.isHermitian) *ᵥ u) = _
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hquad, ← hu_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : lam0 ≤ sortedEig hM₀.isHermitian j :=
        sortedEig_mono hM₀.isHermitian (show (⟨0, Nat.pos_of_ne_zero hn0⟩ : Fin n) ≤ j from Nat.zero_le j.val)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hW_ub : |star v ⬝ᵥ (W *ᵥ v)| ≤ MW * (∑ i : Fin n, (v i) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      calc
        |∑ i : Fin n, v i * ∑ j : Fin n, W i j * v j|
            = |∑ i : Fin n, ∑ j : Fin n, W i j * (v i * v j)| := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j * (v i * v j)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| * (∑ k : Fin n, (v k) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have hvi : (v i) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 :=
                Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
              have hvj : (v j) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 :=
                Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              have hab : |v i| * |v j| ≤ ∑ k : Fin n, (v k) ^ 2 := by
                have h2 : 2 * (|v i| * |v j|) ≤ |v i| ^ 2 + |v j| ^ 2 := by
                  nlinarith [sq_nonneg (|v i| - |v j|)]
                rw [sq_abs, sq_abs] at h2
                linarith
              exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
        _ = MW * (∑ k : Fin n, (v k) ^ 2) := by
              simp only [MW, Finset.sum_mul]
    have hv_pos : 0 < ∑ i : Fin n, (v i) ^ 2 := by
      have hex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hsplit : star v ⬝ᵥ ((M₀ + t • W) *ᵥ v) =
        star v ⬝ᵥ (M₀ *ᵥ v) + t * (star v ⬝ᵥ (W *ᵥ v)) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hsplit]
    have hpert : |t * (star v ⬝ᵥ (W *ᵥ v))| ≤ |t| * MW * (∑ i : Fin n, (v i) ^ 2) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hW_ub (abs_nonneg t)
    have hlt : |t| * MW < lam0 := by
      have h1 : |t| * (MW + 1) < lam0 := by rwa [lt_div_iff₀ (by linarith)] at ht
      nlinarith [abs_nonneg t]
    have h2 : |t| * MW * (∑ i : Fin n, (v i) ^ 2) < lam0 * (∑ i : Fin n, (v i) ^ 2) :=
      mul_lt_mul_of_pos_right hlt hv_pos
    linarith [(abs_le.mp hpert).1]

/-- **Main Bridge**: Every genuine `SmoothHomogeneousCurvatureFn n Γ` automatically satisfies
all axioms of `HomogeneousCurvatureFn n Γ` (including diagonalization in eigenframes, Euler's
identity, continuity along `A + ε I`, and **Andrews' inverse-concavity ray inequality Eq. (2.1)**
derived directly from `ConcaveOn ℝ {B | B.PosDef} (fun B => -Ψ B⁻¹)`!). -/
def SmoothHomogeneousCurvatureFn.toHomogeneousCurvatureFn {n : ℕ} {Γ : CurvatureCone n}
    (Ψ : SmoothHomogeneousCurvatureFn n Γ) :
    HomogeneousCurvatureFn n Γ where
  val := Ψ.val
  dA := matGrad Ψ.val
  d2A := matHess Ψ.val
  dA_symm := matGrad_isHermitian Ψ.val
  pos := Ψ.pos
  strictly_elliptic := Ψ.strictly_elliptic
  dA_diag_in_eigenframe A Q lam hQ hQ' hdiag i j hij := by
    -- Need differentiability at `rotMat Q A = diag(lam)`: wait — `dA_diag_in_eigenframe` in
    -- `HomogeneousCurvatureFn` doesn't pass `hadm`, so handle differentiable vs non-differentiable!
    by_cases hdiff : DifferentiableAt ℝ Ψ.val (rotMat Q A)
    · exact matGrad_diag_in_eigenframe Ψ.orth_inv hQ hQ' hdiag hdiff hij
    · -- If not differentiable at `rotMat Q A`, also not differentiable at `A`, so `fderiv = 0`!
      have hndiffA : ¬ DifferentiableAt ℝ Ψ.val A := fun hA => by
        apply hdiff
        have hcomp : Ψ.val ∘ rotMatCLM Qᵀ = Ψ.val := funext fun X => by
          have h1 := Ψ.orth_inv X Qᵀ (by simpa using hQ') (by simpa using hQ)
          exact h1
        have hrot : rotMatCLM Qᵀ (rotMat Q A) = A := by
          simp only [rotMatCLM_apply, rotMat, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, Matrix.mul_one]
        rw [← hcomp]
        exact (hrot.symm ▸ hA).comp (rotMat Q A) (rotMatCLM Qᵀ).differentiableAt
      simp [matGrad, rotMat_apply, fderiv_zero_of_not_differentiableAt hndiffA]
  euler_one_homog A Q lam hQ hQ' hdiag hA hadm := by
    have hdiff : DifferentiableAt ℝ Ψ.val A := (Ψ.smooth A hA hadm).differentiableAt (by norm_num)
    have hhom : ∀ t : ℝ, 0 < t → Ψ.val (t • A) = t * Ψ.val A :=
      (Ψ.one_homog_nhds A hA hadm).self_of_nhds
    have heuler := fderiv_self_of_one_homog hhom hdiff
    rw [fderiv_apply_hermitian Ψ.val A hA] at heuler
    have htr : ∑ i : Fin n, rotMat Q (matGrad Ψ.val A) i i * lam i =
        ∑ p : Fin n, ∑ q : Fin n, matGrad Ψ.val A p q * A p q := by
      rw [← sum_mul_rotMat hQ', hdiag]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [htr, heuler]
  normalized := Ψ.normalized
  dA_cont_eps A hA hadm i j := by
    have hsm := Ψ.smooth A hA hadm
    have hfd_cont : ContinuousAt (fderiv ℝ Ψ.val) A :=
      (hsm.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hline : ContinuousAt (fun ε : ℝ => A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hline0 : A + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = A := by simp
    have hcomp : ContinuousAt (fun ε : ℝ => fderiv ℝ Ψ.val (A + ε • 1)) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ => A + ε • (1 : Matrix (Fin n) (Fin n) ℝ))
        (g := fderiv ℝ Ψ.val) (by rwa [hline0]) hline
    exact (ContinuousLinearMap.apply ℝ ℝ (symUnit i j)).continuous.continuousAt.comp hcomp
  d2A_cont_eps A hA hadm i j r s := by
    have hsm := Ψ.smooth A hA hadm
    have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ Ψ.val)) A := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ Ψ.val) A := hsm.fderiv_right (m := 1) (by norm_num)
      exact (h1.fderiv_right (m := 0) le_rfl).continuousAt
    have hline : ContinuousAt (fun ε : ℝ => A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hline0 : A + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = A := by simp
    have hcomp : ContinuousAt (fun ε : ℝ => fderiv ℝ (fderiv ℝ Ψ.val) (A + ε • 1)) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ => A + ε • (1 : Matrix (Fin n) (Fin n) ℝ))
        (g := fderiv ℝ (fderiv ℝ Ψ.val)) (by rwa [hline0]) hline
    have h1 := (ContinuousLinearMap.apply ℝ (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) (symUnit i j)).continuous.continuousAt.comp hcomp
    exact (ContinuousLinearMap.apply ℝ ℝ (symUnit r s)).continuous.continuousAt.comp h1
  val_cont_eps A hA hadm := by
    have hsm := Ψ.smooth A hA hadm
    have hline : ContinuousAt (fun ε : ℝ => A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hline0 : A + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = A := by simp
    exact ContinuousAt.comp (f := fun ε : ℝ => A + ε • (1 : Matrix (Fin n) (Fin n) ℝ))
      (g := Ψ.val) (by rw [hline0]; exact hsm.continuousAt) hline
  inv_convex_ray B Q μ hQ hQ' hdiag hμ η hη r := by
    -- Genuine proof of Andrews' 2D ray inequality directly from `Ψ.inverse_concave`!
    have hB_pos : B.PosDef := posDef_of_rotMat_diagonal_pos hQ' hdiag hμ
    obtain ⟨hB_unit, hBinv_pos, hB_adm⟩ := posDef_inv_and_admissible Γ hB_pos
    -- Construct symmetric matrix `H = Q * Matrix.of η * Qᵀ` (so `rotMat Q H = Matrix.of η`).
    let H : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.of η * Qᵀ
    have hH_sym : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hη_mat : (Matrix.of η)ᵀ = Matrix.of η := by ext a b; exact hη b a
      simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, hη_mat, Matrix.mul_assoc]
    have hrotH : rotMat Q H = Matrix.of η := by
      simp only [rotMat, H, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, Matrix.mul_one]
    -- Perturbation `W = r • B⁻¹ - B⁻¹ * H * B⁻¹` (symmetric!).
    let W : Matrix (Fin n) (Fin n) ℝ := r • B⁻¹ - B⁻¹ * H * B⁻¹
    have hW_sym : W.IsHermitian := by
      have h1 : (r • B⁻¹).IsHermitian := hermitian_smul_real hBinv_pos.isHermitian r
      have h2 : (B⁻¹ * H * B⁻¹).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        have hBs := hBinv_pos.isHermitian
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hBs
        have hHs := hH_sym
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hHs
        simp only [Matrix.transpose_mul, hBs, hHs, Matrix.mul_assoc]
      exact h1.sub h2
    -- Ray `M t = B⁻¹ + t • W`, `A t = (M t)⁻¹`, and scalar function `g t = Ψ.val (A t)`.
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => B⁻¹ + t • W
    let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (M t)⁻¹
    let g : ℝ → ℝ := fun t => Ψ.val (A t)
    -- Step 1: `g` is convex on `U = {t | (M t).PosDef} ∈ 𝓝 0`!
    let U : Set ℝ := {t : ℝ | (M t).PosDef}
    have hU_nhds : U ∈ 𝓝 (0 : ℝ) := eventually_posDef_add_smul hBinv_pos hW_sym
    have hM_aff : ∀ (t₁ t₂ a b : ℝ), a + b = 1 → M (a • t₁ + b • t₂) = a • M t₁ + b • M t₂ := by
      intro t₁ t₂ a b hab
      ext i j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (B⁻¹ i j) * hab.symm
    have hg_conv : ConvexOn ℝ U g := by
      refine ⟨?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        change (M (a • t₁ + b • t₂)).PosDef
        rw [hM_aff t₁ t₂ a b hab]
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨(hermitian_smul_real ht₁.isHermitian a).add (hermitian_smul_real ht₂.isHermitian b), fun v hv => ?_⟩
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : 0 < star v ⬝ᵥ (M t₁ *ᵥ v) := (Matrix.posDef_iff_dotProduct_mulVec.mp ht₁).2 hv
        have h2 : 0 < star v ⬝ᵥ (M t₂ *ᵥ v) := (Matrix.posDef_iff_dotProduct_mulVec.mp ht₂).2 hv
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      · intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        have hconc := Ψ.inverse_concave.2 ht₁ ht₂ ha hb hab
        simp only [smul_eq_mul] at hconc ⊢
        change Ψ.val (M (a * t₁ + b * t₂))⁻¹ ≤ a * Ψ.val (M t₁)⁻¹ + b * Ψ.val (M t₂)⁻¹
        rw [show a * t₁ + b * t₂ = a • t₁ + b • t₂ from rfl, hM_aff t₁ t₂ a b hab]
        linarith
    -- Step 2: First and second derivatives of `A t` and `g t = Ψ.val (A t)` at `0`!
    have hA0 : A 0 = B := by
      simp only [A, M, zero_smul, add_zero]
      exact Matrix.nonsing_inv_nonsing_inv B hB_unit
    have hA_deriv_ev := hasDerivAt_inv_add_smul (W := W) hB_unit
    have hA'_0 : -A 0 * W * A 0 = -r • B + H := by
      rw [hA0]
      have hBBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
      have hBiB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
      simp only [W, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B B⁻¹, hBBi, Matrix.one_mul, hBiB, Matrix.mul_one,
        ← Matrix.mul_assoc B B⁻¹, hBBi, Matrix.one_mul, smul_neg, neg_smul]
      abel
    have hA''_0 : HasDerivAt (fun t : ℝ => -A t * W * A t)
        ((2 * r ^ 2) • B - (4 * r) • H + (2 : ℝ) • (H * B⁻¹ * H)) 0 := by
      have hAd0 : HasDerivAt A (-r • B + H) 0 := by
        have h0 := hA_deriv_ev.self_of_nhds
        exact h0.congr_deriv (by simpa only [A, M] using hA'_0)
      have h1 : HasDerivAt (fun t : ℝ => -A t * W) (-((-r • B + H) * W)) 0 := by
        have hneg := hasDerivAt_matMul_const W hAd0.neg
        exact hneg.congr_deriv (by rw [← Matrix.neg_mul])
      have hprod := hasDerivAt_matMul h1 hAd0
      have hcalc : -((-r • B + H) * W) * A 0 + (-A 0 * W) * (-r • B + H) =
          (2 * r ^ 2) • B - (4 * r) • H + (2 : ℝ) • (H * B⁻¹ * H) := by
        rw [hA0]
        have hWB : W * B = r • (1 : Matrix (Fin n) (Fin n) ℝ) - B⁻¹ * H := by
          simp only [W, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.nonsing_inv_mul B hB_unit, Matrix.mul_one]
        have hBW : B * W = r • (1 : Matrix (Fin n) (Fin n) ℝ) - H * B⁻¹ := by
          simp only [W, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B B⁻¹, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mul]
        calc
          -((-r • B + H) * W) * B + (-B * W) * (-r • B + H)
              = -((-r • B + H) * (W * B)) - (B * W) * (-r • B + H) := by
                simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
          _ = -((-r • B + H) * (r • 1 - B⁻¹ * H)) - (r • 1 - H * B⁻¹) * (-r • B + H) := by
                rw [hWB, hBW]
          _ = (2 * r ^ 2) • B - (4 * r) • H + (2 : ℝ) • (H * B⁻¹ * H) := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
                  Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
                have hBBi : B * (B⁻¹ * H) = H := by
                  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mul]
                have hHBiB : H * (B⁻¹ * B) = H := by
                  rw [Matrix.nonsing_inv_mul B hB_unit, Matrix.mul_one]
                rw [hBBi, hHBiB]
                ext a b
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
                  smul_eq_mul]
                ring
      exact hprod.congr_deriv hcalc
    -- First derivative of `g` near `0`.
    have hg_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt g (fderiv ℝ Ψ.val (A t) (-A t * W * A t)) t := by
      filter_upwards [hU_nhds, hA_deriv_ev] with t htU hAdt
      obtain ⟨_, hAt_pos, _⟩ := posDef_inv_and_admissible Γ htU
      obtain ⟨_, _, hAt_adm⟩ := posDef_inv_and_admissible Γ hAt_pos
      have hΨd : DifferentiableAt ℝ Ψ.val (A t) :=
        (Ψ.smooth (A t) hAt_pos.isHermitian hAt_adm).differentiableAt (by norm_num)
      exact hΨd.hasFDerivAt.comp_hasDerivAt t hAdt
    -- Second derivative of `g` at `0`.
    let g2 : ℝ := fderiv ℝ (fderiv ℝ Ψ.val) B (-r • B + H) (-r • B + H) +
      fderiv ℝ Ψ.val B ((2 * r ^ 2) • B - (4 * r) • H + (2 : ℝ) • (H * B⁻¹ * H))
    have hg'_deriv : HasDerivAt (fun t => fderiv ℝ Ψ.val (A t) (-A t * W * A t)) g2 0 := by
      have hΨ_c2 := Ψ.smooth B hB_pos.isHermitian hB_adm
      have hAd0 : HasDerivAt A (-r • B + H) 0 := by
        have h0 := hA_deriv_ev.self_of_nhds
        exact h0.congr_deriv (by simpa only [A, M] using hA'_0)
      have hFD_diff : DifferentiableAt ℝ (fderiv ℝ Ψ.val) (A 0) := by
        rw [hA0]
        exact (hΨ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hFD_comp : HasDerivAt (fun t => fderiv ℝ Ψ.val (A t))
          (fderiv ℝ (fderiv ℝ Ψ.val) B (-r • B + H)) 0 := by
        have h := hFD_diff.hasFDerivAt.comp_hasDerivAt 0 hAd0
        exact h.congr_deriv (by rw [hA0])
      have hclm := hFD_comp.clm_apply hA''_0
      exact hclm.congr_deriv (by rw [hA'_0, hA0])
    have hg_peano := HasPeano2At.of_hasDerivAt_eq hg_deriv_ev rfl hg'_deriv
    have hg2_nonneg : 0 ≤ g2 := nonneg_peano2_of_convex hU_nhds hg_conv hg_peano
    -- Step 3: Simplify `g2` into the exact `inv_convex_ray` expression!
    have hΨ_c2 := Ψ.smooth B hB_pos.isHermitian hB_adm
    have hD2_hom : ∀ X : Matrix (Fin n) (Fin n) ℝ,
        fderiv ℝ (fderiv ℝ Ψ.val) B B X = 0 :=
      fderiv2_self_of_one_homog hΨ_c2 (Ψ.one_homog_nhds B hB_pos.isHermitian hB_adm)
    have hD2_symm : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        fderiv ℝ (fderiv ℝ Ψ.val) B X Y = fderiv ℝ (fderiv ℝ Ψ.val) B Y X := fun X Y =>
      (hΨ_c2.isSymmSndFDerivAt (by norm_num)).eq X Y
    have hterm1 : fderiv ℝ (fderiv ℝ Ψ.val) B (-r • B + H) (-r • B + H) =
        ∑ i, ∑ j, ∑ p, ∑ q, rotTensor4 Q (matHess Ψ.val B) i j p q * η i j * η p q := by
      have hdrop : fderiv ℝ (fderiv ℝ Ψ.val) B (-r • B + H) (-r • B + H) =
          fderiv ℝ (fderiv ℝ Ψ.val) B H H := by
        simp only [map_add, map_smul, sc_clm_add_apply, sc_clm_smul_apply,
          smul_eq_mul, hD2_hom, hD2_symm H B, mul_zero, zero_add, add_zero]
      rw [hdrop, fderiv2_apply_hermitian Ψ.val B hH_sym hH_sym]
      -- Expand `H = Q * Matrix.of η * Qᵀ`!
      have hH_entry : ∀ a b : Fin n, H a b = ∑ i, ∑ j, Q a i * Q b j * η i j := fun a b => by
        simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [rotTensor4]
      calc
        ∑ a, ∑ b, ∑ c, ∑ d, matHess Ψ.val B a b c d * H a b * H c d
            = ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, ∑ p, ∑ q,
                Q a i * Q b j * Q c p * Q d q * matHess Ψ.val B a b c d * η i j * η p q := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
              rw [hH_entry a b, hH_entry c d]
              calc
                matHess Ψ.val B a b c d * (∑ i, ∑ j, Q a i * Q b j * η i j) *
                    (∑ p, ∑ q, Q c p * Q d q * η p q)
                    = (∑ i, ∑ j, matHess Ψ.val B a b c d * (Q a i * Q b j * η i j)) *
                        (∑ p, ∑ q, Q c p * Q d q * η p q) := by
                      congr 1; simp_rw [Finset.mul_sum]
                _ = ∑ i, ∑ j, ∑ p, ∑ q,
                      Q a i * Q b j * Q c p * Q d q * matHess Ψ.val B a b c d * η i j * η p q := by
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ i, ∑ j, ∑ p, ∑ q,
              (∑ a, ∑ b, ∑ c, ∑ d, Q a i * Q b j * Q c p * Q d q * matHess Ψ.val B a b c d) *
                η i j * η p q := by
              have swap4 : ∀ (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
                  (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, ∑ p, ∑ q, f a b c d i j p q) =
                  ∑ i, ∑ j, ∑ p, ∑ q, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d i j p q := by
                intro f
                have s1 : ∀ x y z, (∑ d, ∑ i, ∑ j, ∑ p, ∑ q, f x y z d i j p q) =
                    ∑ i, ∑ j, ∑ p, ∑ q, ∑ d, f x y z d i j p q := fun x y z => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                simp_rw [s1]
                have s2 : ∀ x y, (∑ z, ∑ i, ∑ j, ∑ p, ∑ q, ∑ d, f x y z d i j p q) =
                    ∑ i, ∑ j, ∑ p, ∑ q, ∑ z, ∑ d, f x y z d i j p q := fun x y => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                simp_rw [s2]
                have s3 : ∀ x, (∑ y, ∑ i, ∑ j, ∑ p, ∑ q, ∑ z, ∑ d, f x y z d i j p q) =
                    ∑ i, ∑ j, ∑ p, ∑ q, ∑ y, ∑ z, ∑ d, f x y z d i j p q := fun x => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                simp_rw [s3]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              rw [swap4]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
                  simp_rw [Finset.sum_mul]
    have hterm2_B : fderiv ℝ Ψ.val B B = Ψ.val B :=
      fderiv_self_of_one_homog (Ψ.one_homog_nhds B hB_pos.isHermitian hB_adm).self_of_nhds
        (hΨ_c2.differentiableAt (by norm_num))
    have hterm2_H : fderiv ℝ Ψ.val B H =
        ∑ i, ∑ j, rotMat Q (matGrad Ψ.val B) i j * η i j := by
      rw [fderiv_apply_hermitian Ψ.val B hH_sym, ← sum_mul_rotMat hQ', hrotH]
      simp [Matrix.of_apply]
    have hterm2_HBH : fderiv ℝ Ψ.val B (H * B⁻¹ * H) =
        ∑ i, ∑ j, rotMat Q (matGrad Ψ.val B) i i * (η i j) ^ 2 / μ j := by
      have hHBH_sym : (H * B⁻¹ * H).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        have hBs := hBinv_pos.isHermitian
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hBs
        have hHs := hH_sym
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hHs
        simp only [Matrix.transpose_mul, hBs, hHs, Matrix.mul_assoc]
      rw [fderiv_apply_hermitian Ψ.val B hHBH_sym, ← sum_mul_rotMat hQ']
      -- Compute `rotMat Q (H * B⁻¹ * H) = Matrix.of η * diagonal (μ⁻¹) * Matrix.of η`.
      have hrotBinv : rotMat Q B⁻¹ = Matrix.diagonal (fun j => (μ j)⁻¹) := by
        have hprod : rotMat Q B * rotMat Q B⁻¹ = 1 := by
          simp only [rotMat, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, ← Matrix.mul_assoc B B⁻¹,
            Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mul, hQ]
        rw [hdiag] at hprod
        ext i j
        have hij := congrFun (congrFun hprod i) j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply] at hij ⊢
        rw [Finset.sum_eq_single i] at hij
        · simp only [↓reduceIte] at hij
          by_cases h : i = j
          · subst h; simp only [↓reduceIte] at hij ⊢
            exact (eq_inv_of_mul_eq_one_right hij)
          · simp only [h, ↓reduceIte] at hij ⊢
            exact (mul_eq_zero.mp hij).resolve_left (ne_of_gt (hμ i))
        · intro k _ hki; simp [hki.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hrotHBH : rotMat Q (H * B⁻¹ * H) =
          Matrix.of η * Matrix.diagonal (fun j => (μ j)⁻¹) * Matrix.of η := by
        calc
          rotMat Q (H * B⁻¹ * H) = rotMat Q H * rotMat Q B⁻¹ * rotMat Q H := by
            simp only [rotMat, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, ← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul]
          _ = Matrix.of η * Matrix.diagonal (fun j => (μ j)⁻¹) * Matrix.of η := by
            rw [hrotH, hrotBinv]
      have hdiff_rot : DifferentiableAt ℝ Ψ.val (rotMat Q B) := by
        have hcomp : Ψ.val ∘ rotMatCLM Qᵀ = Ψ.val := funext fun X =>
          Ψ.orth_inv X Qᵀ (by simpa using hQ') (by simpa using hQ)
        have hrot : rotMatCLM Qᵀ (rotMat Q B) = B := by
          simp only [rotMatCLM_apply, rotMat, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, Matrix.mul_one]
        rw [← hcomp]
        have hΨd : DifferentiableAt ℝ Ψ.val (rotMatCLM Qᵀ (rotMat Q B)) := by
          rw [hrot]; exact hΨ_c2.differentiableAt (by norm_num)
        exact hΨd.comp (rotMat Q B) (rotMatCLM Qᵀ).differentiableAt
      have hdiag_dA : ∀ i j : Fin n, i ≠ j → rotMat Q (matGrad Ψ.val B) i j = 0 :=
        fun i j hij => matGrad_diag_in_eigenframe Ψ.orth_inv hQ hQ' hdiag hdiff_rot hij
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [hrotHBH]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, hη j i, sq, div_eq_mul_inv]; ring
        · intro k _ hkj; simp [hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro j _ hji; rw [hdiag_dA i j hji.symm, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hg2_eq : g2 =
        2 * r ^ 2 * Ψ.val B - 4 * r * (∑ i, ∑ j, rotMat Q (matGrad Ψ.val B) i j * η i j) +
        (∑ i, ∑ j, ∑ p, ∑ q, rotTensor4 Q (matHess Ψ.val B) i j p q * η i j * η p q) +
        2 * (∑ i, ∑ j, rotMat Q (matGrad Ψ.val B) i i * (η i j) ^ 2 / μ j) := by
      dsimp only [g2]
      rw [hterm1]
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hterm2_B, hterm2_H, hterm2_HBH]
      ring
    linarith

end CrtViscosity
