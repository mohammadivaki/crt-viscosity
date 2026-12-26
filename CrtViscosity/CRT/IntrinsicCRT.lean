import CrtViscosity.Applications.ConstantRankApps
import CrtViscosity.Curvature.SmoothCurvature
import CrtViscosity.Geometry.RiemannianBridge
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest

/-!
# Fully Intrinsic Riemannian Formulations of the Viscosity Constant Rank Theorems

This module upgrades the core viscosity and constant-rank theorems of Bryan–Ivaki–Scheuer
(`arXiv:2012.03867v2`, Calc. Var. PDE 62 (2023), Art. 98) to **100% intrinsic Mathlib / TauCeti
Riemannian manifold statements**, with **zero** postulated geometric or analytic interfaces:

- Genuine smooth finite-dimensional Riemannian manifolds `(M, g, ∇_LC)` (`IsManifold I ∞ M`,
  `RiemannianBundle`, `IsContMDiffRiemannianBundle`, `leviCivitaConnection I M`),
- Genuine smooth symmetric `(0,2)`-tensors `SmoothBilinSection I M` and Levi-Civita Codazzi
  tensors `IsLeviCivitaCodazzi I α`,
- Genuine smooth $O(n)$-invariant, strictly elliptic, inverse-concave curvature functions
  `SmoothHomogeneousCurvatureFn n Γ`,
- **Proved** (never postulated!) PDE first & second covariant derivatives (`hpde_d1`, `hpde_d2`),
  local uniform ellipticity & tensor bounds (`hlocal_bnds`) via smooth normal orthonormal frames
  and $O(n)$-invariance of Frobenius norms, and the Riemannian Hessian chain rule for `f⁻¹`.

## Main Intrinsic Theorems

- `lemma_3_2_subtrace_viscosity_riemannian`: **Lemma 3.2** (subtrace viscosity test-function
  identities with genuine `mgradient I` and `hessian I`),
- `corollary_3_3_nabla_alpha_riemannian`: **Corollary 3.3** (bounding `∇α` at local minima of
  `σ_m(α) - φ`),
- `theorem_3_4_viscosity_inequality_riemannian`: **Theorem 3.4** (viscosity differential
  inequality for `σ_m(α)`),
- `theorem_1_5_nonhomogeneous_crt_riemannian`: **Theorem 1.5** (Non-homogeneous Constant Rank
  Theorem on `(M, g, ∇_LC)`),
- `theorem_1_2_homogeneous_crt_riemannian`: **Theorem 1.2** (Homogeneous Constant Rank Theorem
  on `(M, g, ∇_LC)` with genuine `hessian I (fun y => (f y)⁻¹)` and `riemannCurvatureTensor`),
- `theorem_1_2_full_rank_riemannian`: full-rank corollary (`∀ x, ∀ v ≠ 0, 0 < α_x(v, v)`).
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

/-! ## 1. Orthogonal Equivariance of `matHess` & Frobenius-Norm Invariance -/

private lemma ic_continuousOn_sum {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {u : Set X}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ic_clm_add_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (f g : V →L[ℝ] W) (x : V) : (f + g) x = f x + g x := rfl

private lemma ic_clm_smul_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousConstSMul ℝ W]
    (c : ℝ) (f : V →L[ℝ] W) (x : V) : (c • f) x = c • f x := rfl

private lemma ic_clm_sum_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W] {ι : Type*}
    (s : Finset ι) (f : ι → V →L[ℝ] W) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ic_clm_add_apply, ih]

private lemma ic_bilin_sum_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (c : ι → ℝ) (d : κ → ℝ) (u : ι → V) (v : κ → V) :
    B (∑ i ∈ s, c i • u i) (∑ j ∈ t, d j • v j) =
      ∑ i ∈ s, ∑ j ∈ t, c i * d j * B (u i) (v j) := by
  have h1 : B (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • B (u i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul B (c i) (u i)
  rw [h1, ic_clm_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ic_clm_smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]; ring

/-- Orthogonal equivariance of the second Fréchet derivative of an `O(n)`-invariant `C²` function. -/
theorem fderiv2_orth_equiv {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (horth : ∀ A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → Ψ (rotMat Q A) = Ψ A)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hC2 : ContDiffAt ℝ 2 Ψ (rotMat Q A)) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ Ψ) (rotMat Q A) (rotMat Q H₁) (rotMat Q H₂) =
      fderiv ℝ (fderiv ℝ Ψ) A H₁ H₂ := by
  have hdiff_ev : ∀ᶠ X in 𝓝 (rotMat Q A), DifferentiableAt ℝ Ψ X :=
    (hC2.eventually (by norm_num)).mono fun X hX => hX.differentiableAt (by norm_num)
  have hcont : ContinuousAt (rotMatCLM Q) A := (rotMatCLM Q).continuous.continuousAt
  have hev : (fun X => fderiv ℝ Ψ (rotMat Q X) (rotMat Q H₂)) =ᶠ[𝓝 A]
      fun X => fderiv ℝ Ψ X H₂ := by
    filter_upwards [hcont.tendsto.eventually hdiff_ev] with X hX
    exact fderiv_orth_equiv horth hQ hQ' hX H₂
  have hD_rot : DifferentiableAt ℝ (fderiv ℝ Ψ) (rotMat Q A) :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL : HasFDerivAt (fun X => fderiv ℝ Ψ (rotMat Q X) (rotMat Q H₂))
      (((ContinuousLinearMap.apply ℝ ℝ (rotMat Q H₂)).comp
        (fderiv ℝ (fderiv ℝ Ψ) (rotMat Q A))).comp (rotMatCLM Q)) A :=
    (ContinuousLinearMap.apply ℝ ℝ (rotMat Q H₂)).hasFDerivAt.comp A
      (hD_rot.hasFDerivAt.comp A (rotMatCLM Q).hasFDerivAt)
  have hC2_A : ContDiffAt ℝ 2 Ψ A := by
    have hcomp : Ψ ∘ rotMatCLM Q = Ψ := funext fun X => horth X Q hQ hQ'
    rw [← hcomp]
    exact hC2.comp A (rotMatCLM Q).contDiff.contDiffAt
  have hD_A : DifferentiableAt ℝ (fderiv ℝ Ψ) A :=
    (hC2_A.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hR : HasFDerivAt (fun X => fderiv ℝ Ψ X H₂)
      ((ContinuousLinearMap.apply ℝ ℝ H₂).comp (fderiv ℝ (fderiv ℝ Ψ) A)) A :=
    (ContinuousLinearMap.apply ℝ ℝ H₂).hasFDerivAt.comp A hD_A.hasFDerivAt
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  exact DFunLike.congr_fun heq H₁

/-- Orthogonal equivariance of `matHess`:
`matHess Ψ (rotMat Q A) i j r s = rotTensor4 Q (matHess Ψ A) i j r s`. -/
theorem matHess_rotMat {n : ℕ} {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (horth : ∀ A Q, Qᵀ * Q = 1 → Q * Qᵀ = 1 → Ψ (rotMat Q A) = Ψ A)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hC2 : ContDiffAt ℝ 2 Ψ (rotMat Q A)) (i j r s : Fin n) :
    matHess Ψ (rotMat Q A) i j r s = rotTensor4 Q (matHess Ψ A) i j r s := by
  let H₁ := Q * symUnit i j * Qᵀ
  let H₂ := Q * symUnit r s * Qᵀ
  have hsym : ∀ a b : Fin n, (Q * symUnit a b * Qᵀ).IsHermitian := fun a b => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hsu := symUnit_isHermitian a b
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsu
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsu, Matrix.mul_assoc]
  have hrot : ∀ a b : Fin n, rotMat Q (Q * symUnit a b * Qᵀ) = symUnit a b := fun a b => by
    simp only [rotMat, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, Matrix.mul_one]
  have h1 : matHess Ψ (rotMat Q A) i j r s =
      fderiv ℝ (fderiv ℝ Ψ) (rotMat Q A) (rotMat Q H₁) (rotMat Q H₂) := by
    rw [matHess, ← hrot i j, ← hrot r s]
  rw [h1, fderiv2_orth_equiv horth hQ hQ' hC2 H₁ H₂,
    fderiv2_apply_hermitian Ψ A (hsym i j) (hsym r s), rotTensor4]
  have hH_ent : ∀ (a b p q : Fin n), (Q * symUnit a b * Qᵀ) p q =
      (Q p a * Q q b + Q p b * Q q a) / 2 := mul_symUnit_mul_transpose Q
  have hswap12 : ∀ (p q u v : Fin n), matHess Ψ A p q u v = matHess Ψ A q p u v := fun p q u v => by
    simp [matHess, symUnit_symm p q]
  have hswap34 : ∀ (p q u v : Fin n), matHess Ψ A p q u v = matHess Ψ A p q v u := fun p q u v => by
    simp [matHess, symUnit_symm u v]
  -- Expand `H₁ p q = (Q p i * Q q j + Q p j * Q q i) / 2`, `H₂ u v = (Q u r * Q v s + Q u s * Q v r) / 2`!
  have hexp :
      (∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * H₁ p q * H₂ u v) =
      ∑ p, ∑ q, ∑ u, ∑ v,
        (matHess Ψ A p q u v * (Q p i * Q q j) * (Q u r * Q v s) +
         matHess Ψ A p q u v * (Q p j * Q q i) * (Q u r * Q v s) +
         matHess Ψ A p q u v * (Q p i * Q q j) * (Q u s * Q v r) +
         matHess Ψ A p q u v * (Q p j * Q q i) * (Q u s * Q v r)) / 4 := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [H₁, H₂, hH_ent]
    ring
  rw [hexp]
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hT2 : (∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * (Q p j * Q q i) * (Q u r * Q v s)) =
      ∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * (Q p i * Q q j) * (Q u r * Q v s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [hswap12 q p u v]; ring
  have hT3 : (∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * (Q p i * Q q j) * (Q u s * Q v r)) =
      ∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * (Q p i * Q q j) * (Q u r * Q v s) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [hswap34 p q v u]; ring
  have hT4 : (∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * (Q p j * Q q i) * (Q u s * Q v r)) =
      ∑ p, ∑ q, ∑ u, ∑ v, matHess Ψ A p q u v * (Q p i * Q q j) * (Q u r * Q v s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [hswap12 q p v u, hswap34 p q v u]; ring
  rw [hT2, hT3, hT4]
  have hring : ∀ S : ℝ, (S + S + S + S) / 4 = S := fun S => by ring
  rw [hring]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Entrywise row-orthogonality of an orthogonal matrix `Q` (`Q * Qᵀ = 1`). -/
private lemma orth_row_sum {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    (p p' : Fin n) : ∑ i : Fin n, Q p i * Q p' i = if p = p' then 1 else 0 := by
  have h := congrFun (congrFun hQ' p) p'
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

/-- Frobenius norm of a matrix is preserved by `rotMat Q`. -/
lemma sum_sq_rotMat {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, (rotMat Q A i j) ^ 2 = ∑ p, ∑ q, (A p q) ^ 2 := by
  have h1 : ∀ i j : Fin n, (rotMat Q A i j) ^ 2 =
      ∑ p, ∑ q, ∑ p', ∑ q', (Q p i * Q p' i) * (Q q j * Q q' j) * (A p q * A p' q') := fun i j => by
    simp only [rotMat_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by ring
  simp_rw [h1]
  have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ,
      (∑ i, ∑ j, ∑ p, ∑ q, ∑ p', ∑ q', f i j p q p' q') =
      ∑ p, ∑ q, ∑ p', ∑ q', ∑ i, ∑ j, f i j p q p' q' := by
    intro f
    have s1 : ∀ i, (∑ j, ∑ p, ∑ q, ∑ p', ∑ q', f i j p q p' q') =
        ∑ p, ∑ q, ∑ p', ∑ q', ∑ j, f i j p q p' q' := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
    simp_rw [s1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
  rw [hswap]
  have hfactor : ∀ p q p' q' : Fin n,
      (∑ i, ∑ j, (Q p i * Q p' i) * (Q q j * Q q' j) * (A p q * A p' q')) =
      (∑ i, Q p i * Q p' i) * (∑ j, Q q j * Q q' j) * (A p q * A p' q') := fun p q p' q' => by
    symm
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hfactor, orth_row_sum hQ']
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp [sq]
    · intro q' _ hq'; simp [hq'.symm]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun q' _ => by simp [hp'.symm]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- Entrywise Cauchy–Schwarz bound: `|rotMat Q A i j| ≤ √(∑ p q, (A p q)^2)`. -/
lemma abs_rotMat_le_frob {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |rotMat Q A i j| ≤ Real.sqrt (∑ p, ∑ q, (A p q) ^ 2) := by
  have hsq : (rotMat Q A i j) ^ 2 ≤ ∑ p, ∑ q, (A p q) ^ 2 := by
    rw [← sum_sq_rotMat hQ' A]
    have h1 : (rotMat Q A i j) ^ 2 ≤ ∑ j', (rotMat Q A i j') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', (rotMat Q A i j') ^ 2 ≤ ∑ i', ∑ j', (rotMat Q A i' j') ^ 2 :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Entrywise bound for `rotTensor3 Q T i j k` using `|Q a b| ≤ 1`. -/
lemma abs_orth_entry_le_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    (p i : Fin n) : |Q p i| ≤ 1 := by
  have h1 : (Q p i) ^ 2 ≤ ∑ j : Fin n, Q p j * Q p j := by
    have := Finset.single_le_sum (f := fun j => Q p j * Q p j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [sq] using this
  simp only [orth_row_sum hQ' p p, ↓reduceIte] at h1
  have hab : |Q p i| ^ 2 ≤ 1 ^ 2 := by rwa [sq_abs, one_pow]
  nlinarith [abs_nonneg (Q p i)]

lemma abs_rotTensor3_le_sum_abs {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    (T : Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) :
    |rotTensor3 Q T i j k| ≤ ∑ p, ∑ q, ∑ r, |T p q r| := by
  unfold rotTensor3
  calc
    |∑ p, ∑ q, ∑ r, Q p i * Q q j * Q r k * T p q r|
        ≤ ∑ p, ∑ q, ∑ r, |Q p i * Q q j * Q r k * T p q r| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ p, ∑ q, ∑ r, |T p q r| := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := abs_orth_entry_le_one hQ' p i
          have h2 := abs_orth_entry_le_one hQ' q j
          have h3 := abs_orth_entry_le_one hQ' r k
          have hp : |Q p i| * |Q q j| * |Q r k| ≤ 1 := by
            have h12 : |Q p i| * |Q q j| ≤ 1 := by
              calc |Q p i| * |Q q j| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |Q p i| * |Q q j| * |Q r k| ≤ 1 * 1 :=
                  mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          nlinarith [abs_nonneg (T p q r)]

lemma abs_rotTensor4_le_sum_abs {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) (i j r s : Fin n) :
    |rotTensor4 Q T i j r s| ≤ ∑ a, ∑ b, ∑ c, ∑ d, |T a b c d| := by
  unfold rotTensor4
  calc
    |∑ a, ∑ b, ∑ c, ∑ d, Q a i * Q b j * Q c r * Q d s * T a b c d|
        ≤ ∑ a, ∑ b, ∑ c, ∑ d, |Q a i * Q b j * Q c r * Q d s * T a b c d| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, |T a b c d| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have h1 := abs_orth_entry_le_one hQ' a i
          have h2 := abs_orth_entry_le_one hQ' b j
          have h3 := abs_orth_entry_le_one hQ' c r
          have h4 := abs_orth_entry_le_one hQ' d s
          have h12 : |Q a i| * |Q b j| ≤ 1 := by
            calc |Q a i| * |Q b j| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have h34 : |Q c r| * |Q d s| ≤ 1 := by
            calc |Q c r| * |Q d s| ≤ 1 * 1 := mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have h1234 : |Q a i| * |Q b j| * |Q c r| * |Q d s| ≤ 1 := by
            have := mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
            linarith
          nlinarith [abs_nonneg (T a b c d)]

/-- Orthogonal conjugation preserves the sorted eigenvalues of a real symmetric matrix. -/
theorem sortedEig_rotMat {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) :
    sortedEig (rotMat_isHermitian Q hA) = sortedEig hA := by
  have hsub : ∀ {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (k : Fin n),
      subtrace (k.val + 1) B = sortedEig hB k + subtrace k.val B := fun hB k => by
    rw [subtrace_eq_sum hB, subtrace_eq_sum hB]
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k.val + 1) =
        insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hk_not : k ∉ Finset.univ.filter (fun j : Fin n => j.val < k.val) := by simp
    rw [hfilt, Finset.sum_insert hk_not]
  funext k
  have h1 := hsub (rotMat_isHermitian Q hA) k
  have h2 := hsub hA k
  have hc1 : subtrace (k.val + 1) (rotMat Q A) = subtrace (k.val + 1) A :=
    subtrace_conj_orthogonal hA hQ hQ' (by omega)
  have hc0 : subtrace k.val (rotMat Q A) = subtrace k.val A :=
    subtrace_conj_orthogonal hA hQ hQ' (by omega)
  linarith

/-! ## 2. Intrinsic Riemannian Geometry Helpers on `(M, g, ∇_LC)` -/

section IntrinsicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} (hn : Module.finrank ℝ E = n)

private abbrev icHomTop : ∀ x : M, TopologicalSpace (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => ContinuousLinearMap.topologicalSpace

private abbrev icBilinTop : ∀ x : M, TopologicalSpace (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => ContinuousLinearMap.topologicalSpace

attribute [local instance] icHomTop icBilinTop

/-- Intrinsic kernel dimension of `α.toFun x` equals the matrix kernel dimension in `tangentBasisAt`. -/
theorem SmoothBilinSection.finrank_ker_eq (α : SmoothBilinSection I M) (x : M) :
    Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin ((α.toSmoothSymTensor I hn).val x))) := by
  let b := tangentBasisAt I hn x
  let A := (α.toSmoothSymTensor I hn).val x
  -- `b.repr : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` sends `ker (α.toFun x)` onto `ker (toEuclideanLin A)`!
  have hker_iff : ∀ v : TangentSpace I x,
      v ∈ LinearMap.ker (α.toFun x).toLinearMap ↔
      b.repr v ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
    intro v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hv
      ext i
      have h0 : α.toFun x v (b i) = 0 := by rw [hv]; rfl
      have hv_exp : v = ∑ j, (b.repr v).ofLp j • b j := (b.sum_repr v).symm
      rw [Matrix.toLpLin_apply]
      change (A *ᵥ (b.repr v).ofLp) i = 0
      simp only [Matrix.mulVec, dotProduct, A, SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, b]
      have hsum : ∑ j, α.toFun x (b i) (b j) * (b.repr v).ofLp j = α.toFun x v (b i) := by
        rw [α.symm x v (b i)]
        conv_rhs => rw [hv_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsum, h0]
    · intro hAv
      ext w
      have hw_exp : w = ∑ i, (b.repr w).ofLp i • b i := (b.sum_repr w).symm
      have hv_exp : v = ∑ j, (b.repr v).ofLp j • b j := (b.sum_repr v).symm
      rw [hw_exp, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have hAi : (Matrix.toEuclideanLin A (b.repr v)).ofLp i = 0 := by rw [hAv]; rfl
      rw [Matrix.toLpLin_apply] at hAi
      change (A *ᵥ (b.repr v).ofLp) i = 0 at hAi
      have hsum : α.toFun x v (b i) = (A *ᵥ (b.repr v).ofLp) i := by
        rw [α.symm x v (b i)]
        conv_lhs => rw [hv_exp]
        rw [map_sum]
        simp only [Matrix.mulVec, dotProduct, A, SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, b]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsum, hAi, mul_zero]
  let e : LinearMap.ker (α.toFun x).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toEuclideanLin A) :=
    { toFun := fun ⟨v, hv⟩ => ⟨b.repr v, (hker_iff v).mp hv⟩
      invFun := fun ⟨u, hu⟩ => ⟨b.repr.symm u, (hker_iff (b.repr.symm u)).mpr (by simpa using hu)⟩
      left_inv := fun ⟨v, _⟩ => by ext; simp
      right_inv := fun ⟨u, _⟩ => by ext; simp
      map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ => by ext; simp
      map_smul' := fun c ⟨v, _⟩ => by ext; simp }
  exact e.finrank_eq

/-- Positive semidefiniteness of `α.toFun x` is equivalent to `((α.toSmoothSymTensor I hn).val x).PosSemidef`. -/
theorem SmoothBilinSection.posSemidef_val_iff (α : SmoothBilinSection I M) (x : M) :
    (∀ v : TangentSpace I x, 0 ≤ α.toFun x v v) ↔
      ((α.toSmoothSymTensor I hn).val x).PosSemidef := by
  let b := tangentBasisAt I hn x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hnn
    refine ⟨(α.toSmoothSymTensor I hn).val_symm x, fun v => ?_⟩
    let w : TangentSpace I x := ∑ i, v i • b i
    have hquad : star v ⬝ᵥ (((α.toSmoothSymTensor I hn).val x) *ᵥ v) = α.toFun x w w := by
      simp only [w, ic_bilin_sum_sum, star_trivial, dotProduct, Matrix.mulVec,
        SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]; exact hnn w
  · intro ⟨_, hpsd⟩ v
    let u : Fin n → ℝ := fun i => (b.repr v).ofLp i
    have hv_exp : v = ∑ i, u i • b i := (b.sum_repr v).symm
    have hquad : α.toFun x v v = star u ⬝ᵥ (((α.toSmoothSymTensor I hn).val x) *ᵥ u) := by
      conv_lhs => rw [hv_exp]
      simp only [ic_bilin_sum_sum, star_trivial, dotProduct, Matrix.mulVec,
        SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]; exact hpsd u

/-- Strict positive definiteness of `α.toFun x` is equivalent to `((α.toSmoothSymTensor I hn).val x).PosDef`. -/
theorem SmoothBilinSection.posDef_val_iff (α : SmoothBilinSection I M) (x : M) :
    (∀ v : TangentSpace I x, v ≠ 0 → 0 < α.toFun x v v) ↔
      ((α.toSmoothSymTensor I hn).val x).PosDef := by
  let b := tangentBasisAt I hn x
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro hpos
    refine ⟨(α.toSmoothSymTensor I hn).val_symm x, fun v hv => ?_⟩
    let w : TangentSpace I x := ∑ i, v i • b i
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      funext i
      have h0 : ⟪b i, w⟫_ℝ = 0 := by rw [hw0, inner_zero_right]
      simp only [w, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hquad : star v ⬝ᵥ (((α.toSmoothSymTensor I hn).val x) *ᵥ v) = α.toFun x w w := by
      simp only [w, ic_bilin_sum_sum, star_trivial, dotProduct, Matrix.mulVec,
        SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]; exact hpos w hw_ne
  · intro ⟨_, hpd⟩ v hv
    let u : Fin n → ℝ := fun i => (b.repr v).ofLp i
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hv
      have h1 : b.repr v = 0 := by ext i; exact congrFun hu0 i
      exact b.repr.injective (by simpa using h1)
    have hv_exp : v = ∑ i, u i • b i := (b.sum_repr v).symm
    have hquad : α.toFun x v v = star u ⬝ᵥ (((α.toSmoothSymTensor I hn).val x) *ᵥ u) := by
      conv_lhs => rw [hv_exp]
      simp only [ic_bilin_sum_sum, star_trivial, dotProduct, Matrix.mulVec,
        SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]; exact hpd hu_ne

omit [I.Boundaryless] [T2Space M] in
/-- **Riemannian Hessian of `f⁻¹`** (proved from TauCeti's `hessian_comp`):
for any `C²` function `f` with `f x > 0`,
`hessian I (f⁻¹) x v v = -(f x)⁻¹ ^ 2 * hessian I f x v v + 2 * (f x)⁻¹ ^ 3 * (mvfderiv I f x v) ^ 2`. -/
theorem hessian_inv_eq {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfpos : 0 < f x)
    (v : TangentSpace I x) :
    hessian I (fun y => (f y)⁻¹) x v v =
      -(f x)⁻¹ ^ 2 * hessian I f x v v + 2 * (f x)⁻¹ ^ 3 * (mvfderiv I f x v) ^ 2 := by
  have hne : f x ≠ 0 := ne_of_gt hfpos
  have hinv_sm : ContDiffAt ℝ 2 (fun t : ℝ => t⁻¹) (f x) := contDiffAt_inv ℝ hne
  have hcomp := TauCeti.Manifold.hessian_comp (h := fun t : ℝ => t⁻¹) hinv_sm hf v v
  have hd1 : deriv (fun t : ℝ => t⁻¹) (f x) = -(f x)⁻¹ ^ 2 := by
    have h := (hasDerivAt_inv hne).deriv
    rw [h, inv_pow]
  have hd2 : deriv (deriv (fun t : ℝ => t⁻¹)) (f x) = 2 * (f x)⁻¹ ^ 3 := by
    have hev : deriv (fun t : ℝ => t⁻¹) =ᶠ[𝓝 (f x)] fun t => -(t ^ 2)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hne] with t ht
      exact (hasDerivAt_inv ht).deriv
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * f x) (f x) := by
      simpa using (hasDerivAt_pow 2 (f x))
    have hinv2 : HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) (-( -(2 * f x) / (f x ^ 2) ^ 2)) (f x) :=
      (hsq.inv (pow_ne_zero 2 hne)).neg
    have hd_eq : deriv (deriv (fun t : ℝ => t⁻¹)) (f x) = -(-(2 * f x) / (f x ^ 2) ^ 2) :=
      (hinv2.congr_of_eventuallyEq hev).deriv
    rw [hd_eq]
    field_simp [hne]
  change hessian I ((fun t : ℝ => t⁻¹) ∘ f) x v v = _
  rw [hcomp, hd1, hd2]
  ring

/-- Relating `rotVec Q (RM.grad f x) m` and `rotMat Q (RM.hess f x) m m` to intrinsic
`mvfderiv I f x` and `hessian I f x` on `v = rotateBasis (tangentBasisAt I hn x) Q hQ m`. -/
lemma rotVec_grad_eq_mvfderiv {f : M → ℝ} {x : M}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (m : Fin n) :
    rotVec Q ((tauCetiRiemannianManifold I hn).grad f x) m =
      mvfderiv I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m) := by
  simp only [rotVec, tauCetiRiemannianManifold, rotateBasis_apply, map_sum, map_smul, smul_eq_mul]

lemma rotMat_hess_eq_hessian {f : M → ℝ} {x : M}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (m : Fin n) :
    rotMat Q ((tauCetiRiemannianManifold I hn).hess f x) m m =
      hessian I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m) := by
  let b := tangentBasisAt I hn x
  let v := rotateBasis b Q hQ m
  have hv : v = ∑ p, Q p m • b p := rotateBasis_apply b Q hQ m
  have h1 : hessian I f x v v = I.hessianForm f x v v := (I.hessianForm_apply f x v v).symm
  rw [show hessian I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)
      (rotateBasis (tangentBasisAt I hn x) Q hQ m) = I.hessianForm f x v v from h1,
    hv, ic_bilin_sum_sum]
  simp only [rotMat_apply, tauCetiRiemannianManifold, Matrix.of_apply]
  have hterm : ∀ p q : Fin n,
      Q p m * Q q m * ((hessian I f x (b p) (b q) + hessian I f x (b q) (b p)) / 2) =
      (Q p m * Q q m * hessian I f x (b p) (b q) + Q p m * Q q m * hessian I f x (b q) (b p)) / 2 :=
    fun p q => by ring
  change (∑ p, ∑ q, Q p m * Q q m * ((hessian I f x (b p) (b q) + hessian I f x (b q) (b p)) / 2)) = _
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  have hswap : (∑ p, ∑ q, Q p m * Q q m * hessian I f x (b q) (b p)) =
      ∑ p, ∑ q, Q p m * Q q m * hessian I f x (b p) (b q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hswap]
  have h2 : ∀ S : ℝ, (S + S) / 2 = S := fun S => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [I.hessianForm_apply]

/-- Relating `rotTensor4 Q (RM.Rm x) i m i m` to the intrinsic `riemannCurvatureTensor`
on orthonormal basis vectors `v i, v m`. -/
lemma rotTensor4_Rm_eq_riemannCurvatureTensor {x : M}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (i m : Fin n) :
    rotTensor4 Q ((tauCetiRiemannianManifold I hn).Rm x) i m i m =
      (leviCivitaConnection I M).riemannCurvatureTensor x
        (rotateBasis (tangentBasisAt I hn x) Q hQ i)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ i) := by
  set cov := leviCivitaConnection I M
  let b := tangentBasisAt I hn x
  let vi := rotateBasis b Q hQ i
  let vm := rotateBasis b Q hQ m
  have hvi : vi = ∑ p, Q p i • b p := rotateBasis_apply b Q hQ i
  have hvm : vm = ∑ q, Q q m • b q := rotateBasis_apply b Q hQ m
  have hR_lin : ∀ (u₁ u₂ u₃ u₄ : TangentSpace I x),
      cov.riemannCurvatureTensor x u₁ u₂ u₃ u₄ =
        ⟪cov.curvatureTensor x u₁ u₂ u₃, u₄⟫_ℝ := fun _ _ _ _ => rfl
  change rotTensor4 Q ((tauCetiRiemannianManifold I hn).Rm x) i m i m =
    ⟪cov.curvatureTensor x vi vm vm, vi⟫_ℝ
  rw [hvi, hvm]
  -- Expand multilinear `curvatureTensor` + `inner` in `b`!
  have hC1 : cov.curvatureTensor x (∑ p, Q p i • b p) =
      ∑ p, Q p i • cov.curvatureTensor x (b p) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ => map_smul _ _ _
  rw [hC1, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
  simp only [rotTensor4, tauCetiRiemannianManifold]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left]
  have hC2 : cov.curvatureTensor x (b p) (∑ q, Q q m • b q) =
      ∑ q, Q q m • cov.curvatureTensor x (b p) (b q) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun q _ => map_smul _ _ _
  rw [hC2, LinearMap.sum_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.smul_apply, real_inner_smul_left, map_sum, sum_inner, Finset.mul_sum]
  have hinner_exp : ∀ s : Fin n,
      ⟪cov.curvatureTensor x (b p) (b q) (Q s m • b s), ∑ r, Q r i • b r⟫_ℝ =
      ∑ r, Q r i * (Q s m * cov.riemannCurvatureTensor x (b p) (b q) (b s) (b r)) := fun s => by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun r _ => by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hR_lin]; ring
  simp_rw [hinner_exp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-! ## 3. Geodesic Matrix Curve Derivatives & Automatic PDE Differentiation -/

/-- Along any geodesic `γ(s) = exp_{x₀}(s • v)` (`v = rotateBasis b₀ Q hQ k`), the parallel-frame
representation `A(s)` of `α : SmoothBilinSection I M` is `O(n)`-conjugate to `α.val (γ s)` near `0`,
satisfies `A 0 = rotMat Q (α.val x₀)`, and has genuine 1st and 2nd derivatives matching
`rotTensor3 Q (α.deriv1 x₀) · · k` and `rotTensor4 Q (α.deriv2 x₀) · · k k`. -/
theorem SmoothBilinSection.exists_geodesic_matrix_derivs (α : SmoothBilinSection I M)
    (x₀ : M) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (k : Fin n) :
    let v := rotateBasis (tangentBasisAt I hn x₀) Q hQ k
    let γ : ℝ → M := fun s => riemannianExp I M x₀ (s • v)
    ∃ A A' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ᶠ s in 𝓝 (0 : ℝ), ∃ O : Matrix (Fin n) (Fin n) ℝ,
        Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ A s = rotMat O ((α.toSmoothSymTensor I hn).val (γ s))) ∧
      A 0 = rotMat Q ((α.toSmoothSymTensor I hn).val x₀) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt A (A' s) s) ∧
      A' 0 = Matrix.of (fun a b => rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x₀) a b k) ∧
      HasDerivAt A' (Matrix.of (fun a b =>
        rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x₀) a b k k)) 0 := by
  intro v γ
  set cov := leviCivitaConnection I M
  let b₀ := tangentBasisAt I hn x₀
  let v₀ := rotateBasis b₀ Q hQ
  obtain ⟨R, hR_pos, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
  let δ : ℝ := R / 2
  have hδ_pos : 0 < δ := half_pos hR_pos
  have hneg_lt : -δ < δ := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hseg : ∀ s ∈ Set.Icc (-δ) δ, s • v ∈ Metric.ball (0 : TangentSpace I x₀) R := fun s hs => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      show ‖v‖ = 1 from v₀.orthonormal.1 k, mul_one]
    have hab : |s| ≤ δ := abs_le.mpr hs
    have hδ_eq : δ = R / 2 := rfl
    linarith
  let P : ∀ (_ : TangentSpace I x₀) (s : ℝ), TangentSpace I (γ s) := fun w s =>
    hN.radialParallelLinearMap b₀ v hneg_lt.le hseg s w
  have hP_orth : ∀ s ∈ Set.Icc (-δ) δ, Orthonormal ℝ (fun a : Fin n => P (v₀ a) s) := fun s hs => by
    rw [orthonormal_iff_ite]
    intro a b
    have hinner := hN.inner_radialParallel b₀ v hneg_lt hseg h0_mem (v₀ a) (v₀ b) hs
    simpa only [P, hN.radialParallelLinearMap_apply, orthonormal_iff_ite.mp v₀.orthonormal a b] using hinner
  let bP : ∀ s ∈ Set.Icc (-δ) δ, OrthonormalBasis (Fin n) ℝ (TangentSpace I (γ s)) := fun s hs =>
    OrthonormalBasis.mk (hP_orth s hs)
      (((hP_orth s hs).linearIndependent.span_eq_top_of_card_eq_finrank' (by
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, hn])).ge)
  -- Smooth extension `W` of the radial coordinate field `normalCoordinateField v` near `x₀`.
  obtain ⟨W, hW_eq, _⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    isCompact_singleton
    (by rw [nhdsSet_singleton]; exact hN.isOpen_image.mem_nhds hN.self_mem_image)
    (hN.contMDiffOn_normalCoordinateField v)
  simp only [nhdsSet_singleton] at hW_eq
  have hW0 : W x₀ = v := by rw [hW_eq.self_of_nhds, hN.normalCoordinateField_self]
  have hcovW0 : cov W x₀ = 0 := by
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (W.contMDiff.mdifferentiableAt (by simp))
      (hN.mdifferentiableAt_normalCoordinateField v hN.self_mem_image)
      Filter.univ_mem hW_eq]
    exact hN.leviCivitaConnection_normalCoordinateField_self v
  let B₁ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y => cov.bilinear α.toFun y (W y)
  have hB₁_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B₁ y)) :=
    CovariantDerivative.contMDiff_apply cov.bilinear W.contMDiff (by simpa using α.smooth)
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => Matrix.of fun a b => α.toFun (γ s) (P (v₀ a) s) (P (v₀ b) s)
  let A' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => Matrix.of fun a b => B₁ (γ s) (P (v₀ a) s) (P (v₀ b) s)
  have hIoo_mem : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => s • v) := contDiff_id.smul contDiff_const
  have hγ_cont0 : ContinuousAt γ 0 :=
    (ContMDiffAt.comp (f := fun s : ℝ => s • v) (g := riemannianExp I M x₀) 0
      (contMDiffAt_riemannianExp (hN.subset_expDomain (hseg 0 h0_mem)))
      hlin.contMDiff.contMDiffAt).continuousAt
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hP0_val : ∀ (B0 : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      (w₁ w₂ : TangentSpace I x₀), B0 (γ 0) (P w₁ 0) (P w₂ 0) = B0 x₀ w₁ w₂ := by
    intro B0 w₁ w₂
    have h0eq : (0 : ℝ) • v = 0 := zero_smul ℝ _
    have h1 : ∀ w : TangentSpace I x₀,
        P w 0 = b₀.normalFrameExpansion (U := Metric.ball 0 R) (riemannianExp I M x₀ (0 • v)) w := by
      intro w; simp only [P, hN.radialParallelLinearMap_apply, hN.radialParallelCoefficients_zero]; rfl
    simp only [h1]
    have hgen : ∀ (q : M) (hq : q = x₀),
        B0 q (b₀.normalFrameExpansion (U := Metric.ball 0 R) q w₁)
          (b₀.normalFrameExpansion (U := Metric.ball 0 R) q w₂) = B0 x₀ w₁ w₂ := by
      rintro _ rfl; simp only [hN.normalFrameExpansion_self]
    exact hgen (riemannianExp I M x₀ ((0 : ℝ) • v)) (by simp [h0eq])
  -- Helper: entrywise `HasDerivAt` lifts to `Matrix (Fin n) (Fin n) ℝ` via `ofContinuousLinearEquiv`!
  have hmat_deriv : ∀ {F : ℝ → Matrix (Fin n) (Fin n) ℝ} {M₀ : Matrix (Fin n) (Fin n) ℝ} {t : ℝ},
      (∀ a b : Fin n, HasDerivAt (fun s => F s a b) (M₀ a b) t) → HasDerivAt F M₀ t := by
    intro F M₀ t h
    have hpi : HasDerivAt (fun s (a b : Fin n) => F s a b) (fun a b => M₀ a b) t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => h a b
    exact (Matrix.ofContinuousLinearEquiv ℝ).hasFDerivAt.comp_hasDerivAt t hpi
  refine ⟨A, A', ?_, ?_, ?_, ?_, ?_⟩
  · -- `A s = rotMat O (α.val (γ s))` for `s ∈ Ioo (-δ) δ`!
    filter_upwards [hIoo_mem] with s hs
    have hsIcc : s ∈ Set.Icc (-δ) δ := Set.Ioo_subset_Icc_self hs
    let O := basisTransitionMat (tangentBasisAt I hn (γ s)) (bP s hsIcc)
    refine ⟨O, basisTransitionMat_transpose_mul _ _, basisTransitionMat_mul_transpose _ _, ?_⟩
    ext a b
    simp only [A, Matrix.of_apply, rotMat_apply, SmoothBilinSection.toSmoothSymTensor]
    have ha : P (v₀ a) s = ∑ p, O p a • tangentBasisAt I hn (γ s) p := by
      simpa [bP, O] using (sum_basisTransitionMat_smul (tangentBasisAt I hn (γ s)) (bP s hsIcc) a).symm
    have hb : P (v₀ b) s = ∑ q, O q b • tangentBasisAt I hn (γ s) q := by
      simpa [bP, O] using (sum_basisTransitionMat_smul (tangentBasisAt I hn (γ s)) (bP s hsIcc) b).symm
    rw [ha, hb, ic_bilin_sum_sum]
  · -- `A 0 = rotMat Q (α.val x₀)`!
    ext a b
    rw [show A 0 a b = α.toFun x₀ (v₀ a) (v₀ b) from hP0_val α.toFun (v₀ a) (v₀ b)]
    simp only [rotMat_apply, SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, v₀, rotateBasis_apply]
    exact ic_bilin_sum_sum Finset.univ Finset.univ (α.toFun x₀) _ _ _ _
  · -- `∀ᶠ s in 𝓝 0, HasDerivAt A (A' s) s`!
    have hW_γ : ∀ᶠ s in 𝓝 (0 : ℝ),
        W (γ s) = normalCoordinateField I M x₀ (Metric.ball 0 R) v (γ s) :=
      hγ_cont0.tendsto.eventually (by rwa [hγ0])
    filter_upwards [hIoo_mem, hW_γ] with s hs hWs
    have hsIcc : s ∈ Set.Icc (-δ) δ := Set.Ioo_subset_Icc_self hs
    refine hmat_deriv fun a b => ?_
    have hd := hasDerivAt_bilinear_along_radialParallel I α.toFun α.smooth hN b₀ v
      hneg_lt.le hseg (v₀ a) (v₀ b) hsIcc
    have hvel : curveVelocity I (fun r => riemannianExp I M x₀ (r • v)) s = W (γ s) := by
      rw [hWs]
      exact hN.curveVelocity_riemannianExp_smul_eq_normalCoordinateField (hseg s hsIcc)
    exact hd.congr_deriv (by simp only [A', Matrix.of_apply, B₁, γ, P, cov, hvel])
  · -- `A' 0 = Matrix.of (rotTensor3 Q (α.deriv1 x₀) · · k)`!
    ext a b
    simp only [A', Matrix.of_apply, SmoothBilinSection.toSmoothSymTensor]
    have h1 : B₁ (γ 0) (P (v₀ a) 0) (P (v₀ b) 0) = cov.bilinear α.toFun x₀ v (v₀ a) (v₀ b) := by
      rw [hP0_val B₁ (v₀ a) (v₀ b)]; simp only [B₁, hW0]
    rw [h1, cov.bilinear_apply (α.smooth.mdifferentiableAt (by simp))]
    simp only [v, v₀, rotateBasis_apply, rotTensor3, b₀]
    have hD1 : cov.derivBilinearTensor α.toFun x₀ (∑ p, Q p a • b₀ p) =
        ∑ p, Q p a • cov.derivBilinearTensor α.toFun x₀ (b₀ p) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun p _ => map_smul _ _ _
    rw [hD1, ic_clm_sum_apply, ic_clm_sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ic_clm_smul_apply, ic_clm_smul_apply, smul_eq_mul, ic_bilin_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · -- `HasDerivAt A' (Matrix.of (rotTensor4 Q (α.deriv2 x₀) · · k k)) 0`!
    refine hmat_deriv fun a b => ?_
    have hd := hasDerivAt_bilinear_along_radialParallel I B₁ hB₁_sm hN b₀ v
      hneg_lt.le hseg (v₀ a) (v₀ b) h0_mem
    refine hd.congr_deriv ?_
    have hvel0 : curveVelocity I (fun r => riemannianExp I M x₀ (r • v)) 0 =
        normalCoordinateField I M x₀ (Metric.ball 0 R) v (γ 0) :=
      hN.curveVelocity_riemannianExp_smul_eq_normalCoordinateField (hseg 0 h0_mem)
    rw [hvel0]
    have htmp : cov.bilinear B₁ (γ 0)
        (normalCoordinateField I M x₀ (Metric.ball 0 R) v (γ 0)) (P (v₀ a) 0) (P (v₀ b) 0) =
        cov.bilinear B₁ x₀ v (v₀ a) (v₀ b) := by
      have h := hP0_val (fun y => cov.bilinear B₁ y (normalCoordinateField I M x₀ (Metric.ball 0 R) v y))
        (v₀ a) (v₀ b)
      simpa only [hN.normalCoordinateField_self] using h
    rw [htmp]
    have hsec := secondCovariantDerivative_apply cov.bilinear cov α.smooth x₀ W.contMDiff v
    have hsec_eval := congrArg (fun L : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ => L (v₀ a) (v₀ b)) hsec
    have hz0 : (0 : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀) v = 0 := rfl
    rw [hW0, hcovW0, hz0, map_zero, sub_zero] at hsec_eval
    change cov.bilinear B₁ x₀ v (v₀ a) (v₀ b) = _
    rw [← hsec_eval, Matrix.of_apply]
    simp only [SmoothBilinSection.toSmoothSymTensor, v, v₀, rotateBasis_apply, rotTensor4]
    have hS0 : cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (∑ s', Q s' k • b₀ s') =
        ∑ s', Q s' k • cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') := by
      rw [map_sum]; refine Finset.sum_congr rfl fun s' _ => map_smul _ _ _
    rw [hS0, LinearMap.sum_apply, ic_clm_sum_apply, ic_clm_sum_apply]
    have hs1 : ∀ s' : Fin n,
        (Q s' k • cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s'))
          (∑ r, Q r k • b₀ r) (∑ p, Q p a • b₀ p) (∑ q, Q q b • b₀ q) =
        ∑ r, ∑ p, ∑ q, Q s' k * (Q r k * Q p a * Q q b *
          cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q)) := by
      intro s'
      rw [LinearMap.smul_apply, ic_clm_smul_apply, ic_clm_smul_apply, smul_eq_mul]
      have hR0 : cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (∑ r, Q r k • b₀ r) =
          ∑ r, Q r k • cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun r _ => map_smul _ _ _
      rw [hR0, ic_clm_sum_apply, ic_clm_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ic_clm_smul_apply, ic_clm_smul_apply, smul_eq_mul,
        ic_bilin_sum_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    refine (Finset.sum_congr rfl fun s' _ => hs1 s').trans ?_
    calc
      ∑ s', ∑ r, ∑ p, ∑ q, Q s' k * (Q r k * Q p a * Q q b *
          cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q))
          = ∑ s', ∑ p, ∑ q, ∑ r, Q p a * Q q b * Q r k * Q s' k *
              cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q) := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ p, ∑ q, ∑ r, ∑ s', Q p a * Q q b * Q r k * Q s' k *
              cov.bilinear.secondCovariantDerivative cov α.toFun x₀ (b₀ s') (b₀ r) (b₀ p) (b₀ q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_comm

/-- **Proved PDE 1st & 2nd Covariant Derivatives** for `Ψ(α(x)) = f(x)` on any smooth Riemannian
manifold `(M, g, ∇_LC)`! Eliminates postulated `hpde_d1` and `hpde_d2` completely. -/
theorem smooth_homogeneous_pde_derivs {Γ : CurvatureCone n}
    (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (α : SmoothBilinSection I M)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpde : ∀ x, Ψ.val ((α.toSmoothSymTensor I hn).val x) = f x)
    (x : M) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (k : Fin n) :
    (∑ i, ∑ j, rotMat Q (matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j *
        rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) i j k =
      rotVec Q ((tauCetiRiemannianManifold I hn).grad f x) k) ∧
    ((∑ i, ∑ j, ∑ r, ∑ s,
        rotTensor4 Q (matHess Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j r s *
          rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) i j k *
          rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) r s k) +
      (∑ i, ∑ j, rotMat Q (matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j *
          rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) i j k k) -
      rotMat Q ((tauCetiRiemannianManifold I hn).hess f x) k k = 0) := by
  let v := rotateBasis (tangentBasisAt I hn x) Q hQ k
  let γ : ℝ → M := fun s => riemannianExp I M x (s • v)
  obtain ⟨A, A', hA_conj, hA0, hA_d1, hA'0, hA''0⟩ :=
    α.exists_geodesic_matrix_derivs I hn x hQ k
  -- `Ψ (A s) = f (γ s)` near `0` by `O(n)`-invariance of `Ψ`!
  have hΨ_eq_f : (fun s => Ψ.val (A s)) =ᶠ[𝓝 (0 : ℝ)] (fun s => f (γ s)) := by
    filter_upwards [hA_conj] with s ⟨O, hO, hO', hAs⟩
    rw [hAs, Ψ.orth_inv _ O hO hO', hpde (γ s)]
  -- `A 0 = rotMat Q (α.val x)` is symmetric and `Γ`-admissible, so `Ψ` is `C²` near `A 0`!
  have hA0_sym : (A 0).IsHermitian := by
    rw [hA0, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hαs := (α.toSmoothSymTensor I hn).val_symm x
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hαs
    simp [rotMat, Matrix.transpose_mul, hαs, Matrix.mul_assoc]
  have hA0_adm : sortedEig hA0_sym ∈ Γ.carrier := by
    have hrot_eig := sortedEig_rotMat ((α.toSmoothSymTensor I hn).val_symm x) hQ hQ'
    have heq : sortedEig hA0_sym = sortedEig ((α.toSmoothSymTensor I hn).val_symm x) :=
      (sortedEig_congr hA0_sym (rotMat_isHermitian Q ((α.toSmoothSymTensor I hn).val_symm x)) hA0).trans hrot_eig
    rw [heq]; exact hadm x
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ.val (A 0) := Ψ.smooth (A 0) hA0_sym hA0_adm
  have hΨ_diff_ev : ∀ᶠ X in 𝓝 (A 0), DifferentiableAt ℝ Ψ.val X :=
    (hΨ_c2.eventually (by norm_num)).mono fun X hX => hX.differentiableAt (by norm_num)
  -- First derivative of `s ↦ Ψ (A s)` near `0`:
  have hL_d1_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => Ψ.val (A t))
      (fderiv ℝ Ψ.val (A s) (A' s)) s := by
    filter_upwards [hA_d1, hA_d1.self_of_nhds.continuousAt.tendsto.eventually hΨ_diff_ev] with s hs hΨs
    exact hΨs.hasFDerivAt.comp_hasDerivAt s hs
  -- Second derivative of `s ↦ Ψ (A s)` at `0`:
  have hFD_diff : DifferentiableAt ℝ (fderiv ℝ Ψ.val) (A 0) :=
    (hΨ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL_d2 : HasDerivAt (fun s => deriv (fun t => Ψ.val (A t)) s)
      (fderiv ℝ (fderiv ℝ Ψ.val) (A 0) (A' 0) (A' 0) +
        fderiv ℝ Ψ.val (A 0) (Matrix.of fun a b =>
          rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) a b k k)) 0 := by
    have hFD_comp : HasDerivAt (fun s => fderiv ℝ Ψ.val (A s))
        (fderiv ℝ (fderiv ℝ Ψ.val) (A 0) (A' 0)) 0 :=
      hFD_diff.hasFDerivAt.comp_hasDerivAt 0 hA_d1.self_of_nhds
    have hclm := hFD_comp.clm_apply hA''0
    have hev : deriv (fun t => Ψ.val (A t)) =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ Ψ.val (A s) (A' s) :=
      hL_d1_ev.mono fun s hs => hs.deriv
    exact hclm.congr_of_eventuallyEq hev
  -- First & second derivatives of `s ↦ f (γ s)` at `0`!
  have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hf x).of_le (by simp)
  have hR_d1 : HasDerivAt (fun s => f (γ s)) (mvfderiv I f x v) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul (hf_c2.mdifferentiableAt (by norm_num)) v
  have hR_d2 : HasDerivAt (fun s => deriv (fun t => f (γ t)) s) (hessian I f x v v) 0 :=
    TauCeti.Manifold.hasDerivAt_deriv_comp_riemannianExp hf_c2 v
  -- Equate 1st and 2nd derivatives at `0`!
  have h1_eq : fderiv ℝ Ψ.val (A 0) (A' 0) = mvfderiv I f x v :=
    (hL_d1_ev.self_of_nhds.congr_of_eventuallyEq hΨ_eq_f.symm).unique hR_d1
  have h2_eq : fderiv ℝ (fderiv ℝ Ψ.val) (A 0) (A' 0) (A' 0) +
      fderiv ℝ Ψ.val (A 0) (Matrix.of fun a b =>
        rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) a b k k) =
      hessian I f x v v := by
    have hev_d : deriv (fun t => Ψ.val (A t)) =ᶠ[𝓝 (0 : ℝ)] deriv (fun t => f (γ t)) :=
      hΨ_eq_f.eventuallyEq_nhds.mono fun s hs => hs.deriv_eq
    exact (hL_d2.congr_of_eventuallyEq hev_d.symm).unique hR_d2
  -- Expand `fderiv` and `fderiv2` in `matGrad` and `matHess` using symmetry of `A' 0` and `A'' 0`!
  have hA'0_sym : (A' 0).IsHermitian := by
    rw [hA'0, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, rotTensor3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    rw [(α.toSmoothSymTensor I hn).deriv1_symm12 x q p r]; ring
  have hA''0_sym : (Matrix.of fun a b =>
      rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) a b k k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, rotTensor4]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [(α.toSmoothSymTensor I hn).deriv2_symm12 x q p r s']; ring
  have hgrad_rot : ∀ i j : Fin n, matGrad Ψ.val (A 0) i j =
      rotMat Q (matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j := fun i j => by
    rw [hA0]
    exact matGrad_rotMat Ψ.orth_inv hQ hQ' (by rw [← hA0]; exact hΨ_c2.differentiableAt (by norm_num)) i j
  have hhess_rot : ∀ i j r s : Fin n, matHess Ψ.val (A 0) i j r s =
      rotTensor4 Q (matHess Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j r s := fun i j r s => by
    rw [hA0]
    exact matHess_rotMat Ψ.orth_inv hQ hQ' (by rw [← hA0]; exact hΨ_c2) i j r s
  constructor
  · rw [fderiv_apply_hermitian Ψ.val (A 0) hA'0_sym] at h1_eq
    rw [rotVec_grad_eq_mvfderiv I hn hQ k, ← h1_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hgrad_rot i j, hA'0, Matrix.of_apply]
  · rw [fderiv2_apply_hermitian Ψ.val (A 0) hA'0_sym hA'0_sym,
      fderiv_apply_hermitian Ψ.val (A 0) hA''0_sym] at h2_eq
    rw [rotMat_hess_eq_hessian I hn hQ k, ← h2_eq]
    have ht1 : (∑ i, ∑ j, ∑ r, ∑ s,
          rotTensor4 Q (matHess Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j r s *
            rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) i j k *
            rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) r s k) =
        ∑ i, ∑ j, ∑ r, ∑ s, matHess Ψ.val (A 0) i j r s * A' 0 i j * A' 0 r s := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hhess_rot i j r s, hA'0, Matrix.of_apply, Matrix.of_apply]
    have ht2 : (∑ i, ∑ j, rotMat Q (matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x)) i j *
          rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) i j k k) =
        ∑ i, ∑ j, matGrad Ψ.val (A 0) i j *
          (Matrix.of fun a b => rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) a b k k) i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hgrad_rot i j, Matrix.of_apply]
    rw [ht1, ht2]; ring

set_option maxHeartbeats 400000 in
/-- **Proved Local Uniform Bounds & Ellipticity (`hlocal_bnds`)** for ANY `SmoothHomogeneousCurvatureFn`
and ANY `SmoothBilinSection I M` on any smooth Riemannian manifold `(M, g, ∇_LC)`!
Uses `normalOrthonormalFrame`, compactness of `Metric.closedBall 0 (R / 2)`, and $O(n)$-invariance
of matrix eigenvalues and tensor norms. -/
theorem smooth_homogeneous_local_bounds {Γ : CurvatureCone n}
    (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (α : SmoothBilinSection I M)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
            ∑ i, ∑ j, matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) i j * v i * v j) ∧
          (∀ i j, |matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) i j| ≤ LamF) ∧
          (∀ i j r s, |matHess Ψ.val ((α.toSmoothSymTensor I hn).val x) i j r s| ≤ Mbound) ∧
          (∀ i j r s, |(2 / Ψ.val ((α.toSmoothSymTensor I hn).val x)) *
            matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) i j *
            matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) r s| ≤ Mbound) ∧
          (∀ i j k l, |(tauCetiRiemannianManifold I hn).Rm x i j k l| ≤ Mbound) ∧
          (∀ a b c, |(α.toSmoothSymTensor I hn).deriv1 x a b c| ≤ Mbound) := by
  set cov := leviCivitaConnection I M
  let b₀ := tangentBasisAt I hn x₀
  obtain ⟨R, hR_pos, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
  let Ubig : Set M := riemannianExp I M x₀ '' Metric.ball 0 R
  have hUbig_open : IsOpen Ubig := hN.isOpen_image
  -- Take compact `K = exp_{x₀} '' closedBall 0 (R / 2)` containing open `U = exp_{x₀} '' ball 0 (R / 2)`!
  let U : Set M := riemannianExp I M x₀ '' Metric.ball (0 : TangentSpace I x₀) (R / 2)
  let K : Set M := riemannianExp I M x₀ '' Metric.closedBall (0 : TangentSpace I x₀) (R / 2)
  have hball_sub : Metric.closedBall (0 : TangentSpace I x₀) (R / 2) ⊆ Metric.ball 0 R := fun v hv => by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hU_sub_K : U ⊆ K := Set.image_mono Metric.ball_subset_closedBall
  have hK_sub_Ubig : K ⊆ Ubig := Set.image_mono hball_sub
  have hx₀U : x₀ ∈ U := ⟨0, Metric.mem_ball_self (half_pos hR_pos), riemannianExp_zero x₀⟩
  have hU_open : IsOpen U := by
    have heq : U = Ubig ∩ (riemannianLog I M x₀ (Metric.ball 0 R)) ⁻¹'
        Metric.ball (0 : TangentSpace I x₀) (R / 2) := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩
        have hvR : v ∈ Metric.ball (0 : TangentSpace I x₀) R :=
          hball_sub (Metric.ball_subset_closedBall hv)
        exact ⟨⟨v, hvR, rfl⟩, by simpa [hN.riemannianLog_riemannianExp hvR] using hv⟩
      · rintro ⟨⟨v, hvR, rfl⟩, hlog⟩
        rw [Set.mem_preimage, hN.riemannianLog_riemannianExp hvR] at hlog
        exact ⟨v, hlog, rfl⟩
    rw [heq]
    have hlog_cont : ContinuousOn (riemannianLog I M x₀ (Metric.ball 0 R)) Ubig :=
      (hN.contMDiffOn_riemannianLog).continuousOn
    exact hlog_cont.isOpen_inter_preimage hUbig_open Metric.isOpen_ball
  have hK_comp : IsCompact K := by
    have hexp_cont : ContinuousOn (riemannianExp I M x₀) (Metric.closedBall 0 (R / 2)) :=
      ((contMDiffOn_riemannianExp (I := I) x₀).mono (hball_sub.trans hN.subset_expDomain)).continuousOn
    exact (isCompact_closedBall (0 : TangentSpace I x₀) (R / 2)).image_of_continuousOn hexp_cont
  -- Smooth local orthonormal frame `Ef a z = normalOrthonormalFrame ... a z` on `Ubig`!
  let Ef : Fin n → Π z : M, TangentSpace I z := fun a =>
    normalOrthonormalFrame I M x₀ (Metric.ball 0 R) b₀ a
  have hEf_sm : ∀ a : Fin n, ContMDiffOn I I.tangent ∞ (T% (Ef a)) Ubig := fun a =>
    hN.contMDiffOn_normalOrthonormalFrame b₀ a
  let bEf : ∀ z ∈ Ubig, OrthonormalBasis (Fin n) ℝ (TangentSpace I z) := fun z hz =>
    OrthonormalBasis.mk (hN.orthonormal_normalOrthonormalFrame b₀ hz)
      ((hN.isLocalFrameOn_normalOrthonormalFrame b₀).generating hz)
  -- Smooth matrix `A_E z` of `α` in `Ef`!
  let A_E : M → Matrix (Fin n) (Fin n) ℝ := fun z =>
    Matrix.of fun a b => α.toFun z (Ef a z) (Ef b z)
  have hAE_cont : ContinuousOn A_E Ubig := by
    have hent : ∀ a b : Fin n, ContinuousOn (fun z => A_E z a b) Ubig := fun a b =>
      (α.smooth.contMDiffOn.clm_bundle_apply₂_trivial (hEf_sm a) (hEf_sm b)).continuousOn
    have hpi : ContinuousOn (fun z (a b : Fin n) => A_E z a b) Ubig :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hent a b
    exact (Matrix.ofContinuousLinearEquiv ℝ).continuous.comp_continuousOn hpi
  -- Orthogonal transition `O z` from `bEf z` to `tangentBasisAt z`, so `α.val z = rotMat (O z) (A_E z)`!
  have hconj : ∀ z ∈ Ubig, ∃ O : Matrix (Fin n) (Fin n) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      (α.toSmoothSymTensor I hn).val z = rotMat O (A_E z) := fun z hz => by
    let O := basisTransitionMat (bEf z hz) (tangentBasisAt I hn z)
    refine ⟨O, basisTransitionMat_transpose_mul _ _, basisTransitionMat_mul_transpose _ _, ?_⟩
    ext i j
    simp only [SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, rotMat_apply, A_E]
    have hi : tangentBasisAt I hn z i = ∑ p, O p i • Ef p z := by
      simpa [bEf, O] using (sum_basisTransitionMat_smul (bEf z hz) (tangentBasisAt I hn z) i).symm
    have hj : tangentBasisAt I hn z j = ∑ q, O q j • Ef q z := by
      simpa [bEf, O] using (sum_basisTransitionMat_smul (bEf z hz) (tangentBasisAt I hn z) j).symm
    rw [hi, hj, ic_bilin_sum_sum]
  have hAE_sym : ∀ z ∈ Ubig, (A_E z).IsHermitian := fun z _ => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b; exact α.symm z (Ef b z) (Ef a z)
  have hAE_adm : ∀ z (hz : z ∈ Ubig), sortedEig (hAE_sym z hz) ∈ Γ.carrier := fun z hz => by
    obtain ⟨O, hO, hO', hval⟩ := hconj z hz
    have h1 : A_E z = rotMat Oᵀ ((α.toSmoothSymTensor I hn).val z) := by
      rw [hval]; simp only [rotMat, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc O Oᵀ, hO', Matrix.one_mul, Matrix.mul_one]
    have hrot := sortedEig_rotMat ((α.toSmoothSymTensor I hn).val_symm z)
      (by rw [Matrix.transpose_transpose]; exact hO')
      (by rw [Matrix.transpose_transpose]; exact hO)
    have heq : sortedEig (hAE_sym z hz) = sortedEig ((α.toSmoothSymTensor I hn).val_symm z) :=
      (sortedEig_congr (hAE_sym z hz) _ h1).trans hrot
    rw [heq]; exact hadm z
  -- Continuity of `Ψ(A_E z)`, `matGrad Ψ (A_E z)`, `matHess Ψ (A_E z)` on `Ubig`!
  have hΨ_cont : ContinuousOn (fun z => Ψ.val (A_E z)) Ubig := fun z hz =>
    (Ψ.smooth (A_E z) (hAE_sym z hz) (hAE_adm z hz)).continuousAt.comp_continuousWithinAt (hAE_cont z hz)
  have hGrad_cont : ∀ a b : Fin n, ContinuousOn (fun z => matGrad Ψ.val (A_E z) a b) Ubig := fun a b z hz => by
    have hsm := Ψ.smooth (A_E z) (hAE_sym z hz) (hAE_adm z hz)
    have hfd_cont : ContinuousAt (fderiv ℝ Ψ.val) (A_E z) :=
      (hsm.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (ContinuousLinearMap.apply ℝ ℝ (symUnit a b)).continuous.continuousAt.comp_continuousWithinAt
      (hfd_cont.comp_continuousWithinAt (hAE_cont z hz))
  have hHess_cont : ∀ a b c d : Fin n, ContinuousOn (fun z => matHess Ψ.val (A_E z) a b c d) Ubig :=
    fun a b c d z hz => by
      have hsm := Ψ.smooth (A_E z) (hAE_sym z hz) (hAE_adm z hz)
      have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ Ψ.val)) (A_E z) :=
        ((hsm.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt
      have h1 := (ContinuousLinearMap.apply ℝ (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) (symUnit a b)).continuous.continuousAt.comp_continuousWithinAt
        (hfd2_cont.comp_continuousWithinAt (hAE_cont z hz))
      exact (ContinuousLinearMap.apply ℝ ℝ (symUnit c d)).continuous.continuousAt.comp_continuousWithinAt h1
  -- Continuity of `Rm_E z a b c d` and `D1_E z a b c` on `Ubig`!
  let Rm_E : M → Fin n → Fin n → Fin n → Fin n → ℝ := fun z a b c d =>
    cov.riemannCurvatureTensor z (Ef a z) (Ef b z) (Ef d z) (Ef c z)
  have hRmE_cont : ∀ a b c d : Fin n, ContinuousOn (fun z => Rm_E z a b c d) Ubig := by
    intro a b c d z hz
    -- Extend `Ef a, Ef b, Ef c, Ef d` locally near `z ∈ Ubig`!
    have hext (p : Fin n) := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
      isCompact_singleton (by rw [nhdsSet_singleton]; exact hUbig_open.mem_nhds hz) (hEf_sm p)
    choose e he_eq _ using hext
    simp only [nhdsSet_singleton] at he_eq
    have hcurv_sm : ContMDiff I I.tangent ∞
        (T% (fun y => cov.curvatureTensor y (e a y) (e b y) (e d y))) := by
      have he_sm1 : ∀ p : Fin n, CMDiff (∞ + 1) (T% (fun y => e p y)) := fun p => by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using (e p).contMDiff
      have hbd : CMDiff (∞ + 1) (T% (fun w => cov (e d) w (e b w))) := by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
          CovariantDerivative.contMDiff_apply cov (e b).contMDiff (he_sm1 d)
      have had' : CMDiff (∞ + 1) (T% (fun w => cov (e d) w (e a w))) := by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
          CovariantDerivative.contMDiff_apply cov (e a).contMDiff (he_sm1 d)
      have h1 : CMDiff ∞ (T% (fun y => cov (fun w => cov (e d) w (e b w)) y (e a y))) :=
        CovariantDerivative.contMDiff_apply cov (e a).contMDiff hbd
      have h2 : CMDiff ∞ (T% (fun y => cov (fun w => cov (e d) w (e a w)) y (e b y))) :=
        CovariantDerivative.contMDiff_apply cov (e b).contMDiff had'
      have h3 : CMDiff ∞ (T% (fun y => cov (e d) y (VectorField.mlieBracket I (e a) (e b) y))) :=
        CovariantDerivative.contMDiff_apply cov
          (VectorField.contMDiff_mlieBracket (e a).contMDiff (e b).contMDiff) (he_sm1 d)
      exact ((h1.sub_section h2).sub_section h3).congr fun y =>
        congrArg (TotalSpace.mk' E (E := TangentSpace I) y) (by
          rw [cov.curvatureTensor_apply y (e a).contMDiff (e b).contMDiff (e d).contMDiff,
            cov.curvatureOperator_apply]; rfl)
    have hglob : ContMDiff I 𝓘(ℝ) ∞
        (fun y => cov.riemannCurvatureTensor y (e a y) (e b y) (e d y) (e c y)) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hcurv_sm (e c).contMDiff
    refine (hglob.continuous.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [he_eq a, he_eq b, he_eq c, he_eq d] with y ha hb hc hd
    simp only [Rm_E, ha, hb, hc, hd]
  let D1_E : M → Fin n → Fin n → Fin n → ℝ := fun z a b c =>
    cov.derivBilinearTensor α.toFun z (Ef a z) (Ef b z) (Ef c z)
  have hD1E_cont : ∀ a b c : Fin n, ContinuousOn (fun z => D1_E z a b c) Ubig := by
    intro a b c z hz
    have hext (p : Fin n) := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
      isCompact_singleton (by rw [nhdsSet_singleton]; exact hUbig_open.mem_nhds hz) (hEf_sm p)
    choose e he_eq _ using hext
    simp only [nhdsSet_singleton] at he_eq
    have hB_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w →L[ℝ] ℝ) y
          (cov.bilinear α.toFun y (e c y))) :=
      CovariantDerivative.contMDiff_apply cov.bilinear (e c).contMDiff (by simpa using α.smooth)
    have hglob : ContMDiff I 𝓘(ℝ) ∞ (fun y => cov.derivBilinearTensor α.toFun y (e a y) (e b y) (e c y)) := by
      have heq : (fun y => cov.derivBilinearTensor α.toFun y (e a y) (e b y) (e c y)) =
          fun y => cov.bilinear α.toFun y (e c y) (e a y) (e b y) := funext fun y =>
        (cov.bilinear_apply (α.smooth.mdifferentiableAt (by simp)) (e c y) (e a y) (e b y)).symm
      rw [heq]
      exact contMDiffOn_univ.mp (hB_sm.contMDiffOn.clm_bundle_apply₂_trivial
        (e a).contMDiff.contMDiffOn (e b).contMDiff.contMDiffOn)
    refine (hglob.continuous.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [he_eq a, he_eq b, he_eq c] with y ha hb hc
    simp only [D1_E, ha, hb, hc]
  -- Bound 1: Uniform ellipticity `lamF > 0` on `K` via compactness of `K × unitSphere`!
  have hlamF_ex : ∃ lamF : ℝ, 0 < lamF ∧ ∀ z ∈ K, ∀ v : Fin n → ℝ,
      lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, matGrad Ψ.val (A_E z) i j * v i * v j := by
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, zero_lt_one, fun _ _ v => by simp⟩
    · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, Nat.pos_of_ne_zero hn0⟩
      have he0S : e0 ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _
      have hKS_comp : IsCompact (K ×ˢ S) := hK_comp.prod hS_comp
      have hKS_ne : (K ×ˢ S).Nonempty := ⟨(x₀, e0), hU_sub_K hx₀U, he0S⟩
      let q : M × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
        ∑ i, ∑ j, matGrad Ψ.val (A_E p.1) i j * (p.2.ofLp i) * (p.2.ofLp j)
      have hq_cont : ContinuousOn q (K ×ˢ S) := by
        refine ic_continuousOn_sum fun i _ => ic_continuousOn_sum fun j _ => ?_
        have h1 : ContinuousOn (fun p : M × EuclideanSpace ℝ (Fin n) => matGrad Ψ.val (A_E p.1) i j)
            (K ×ˢ S) :=
          ((hGrad_cont i j).mono hK_sub_Ubig).comp continuousOn_fst (fun p hp => hp.1)
        have h2 : ContinuousOn (fun p : M × EuclideanSpace ℝ (Fin n) => p.2.ofLp i) (K ×ˢ S) :=
          ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
        have h3 : ContinuousOn (fun p : M × EuclideanSpace ℝ (Fin n) => p.2.ofLp j) (K ×ˢ S) :=
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn
        exact (h1.mul h2).mul h3
      obtain ⟨⟨z₀, u₀⟩, ⟨hz₀K, hu₀S⟩, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne hq_cont
      have hu₀_ne : (fun i => u₀.ofLp i) ≠ 0 := by
        intro h0
        have hu0 : u₀ = 0 := by ext i; exact congrFun h0 i
        rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu₀S
        norm_num at hu₀S
      have hpd0 : (matGrad Ψ.val (A_E z₀)).PosDef :=
        Ψ.strictly_elliptic (A_E z₀) (hAE_sym z₀ (hK_sub_Ubig hz₀K)) (hAE_adm z₀ (hK_sub_Ubig hz₀K))
      have hlam_pos : 0 < q (z₀, u₀) := by
        have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd0).2 hu₀_ne
        have hquad : star (fun i => u₀.ofLp i) ⬝ᵥ (matGrad Ψ.val (A_E z₀) *ᵥ (fun i => u₀.ofLp i)) =
            q (z₀, u₀) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, q]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rwa [← hquad]
      refine ⟨q (z₀, u₀), hlam_pos, fun z hzK v => ?_⟩
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      by_cases hw0 : ‖w‖ = 0
      · have hv0 : ∀ i, v i = 0 := fun i => by
          have : w = 0 := norm_eq_zero.mp hw0
          exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => u.ofLp i) this
        simp [hv0]
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
        have huS : u ∈ S := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ (ne_of_gt hw_pos)]
        have hle : q (z₀, u₀) ≤ q (z, u) := hmin ⟨hzK, huS⟩
        have hw_sq : ∑ i : Fin n, (v i) ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        have hscale : ∑ i, ∑ j, matGrad Ψ.val (A_E z) i j * v i * v j = ‖w‖ ^ 2 * q (z, u) := by
          simp only [q, u, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hwi : w.ofLp i = v i := rfl
          have hwj : w.ofLp j = v j := rfl
          rw [hwi, hwj]; field_simp [ne_of_gt hw_pos]
        rw [hw_sq, hscale, mul_comm (q (z₀, u₀))]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  -- Bound 2: Upper bounds on compact `K` for all continuous `O(n)`-invariant norms!
  have hK_ne : K.Nonempty := ⟨x₀, hU_sub_K hx₀U⟩
  have hmax_on : ∀ (g : M → ℝ), ContinuousOn g Ubig → (∀ z ∈ K, 0 ≤ g z) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, g z ≤ C := fun g hg hnn => by
    obtain ⟨z₁, hz₁, hmax⟩ := hK_comp.exists_isMaxOn hK_ne (hg.mono hK_sub_Ubig)
    exact ⟨g z₁, hnn z₁ hz₁, fun z hz => hmax hz⟩
  obtain ⟨lamF, hlamF_pos, hlamF⟩ := hlamF_ex
  obtain ⟨LamF, hLamF_nn, hLamF⟩ := hmax_on
    (fun z => Real.sqrt (∑ a, ∑ b, (matGrad Ψ.val (A_E z) a b) ^ 2))
    (Real.continuous_sqrt.comp_continuousOn
      (ic_continuousOn_sum fun a _ => ic_continuousOn_sum fun b _ => (hGrad_cont a b).pow 2))
    (fun _ _ => Real.sqrt_nonneg _)
  obtain ⟨MHess, hMHess_nn, hMHess⟩ := hmax_on
    (fun z => ∑ a, ∑ b, ∑ c, ∑ d, |matHess Ψ.val (A_E z) a b c d|)
    (ic_continuousOn_sum fun a _ =>
      ic_continuousOn_sum fun b _ =>
        ic_continuousOn_sum fun c _ =>
          ic_continuousOn_sum fun d _ => (hHess_cont a b c d).abs)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨MInvΨ, hMInvΨ_nn, hMInvΨ⟩ := hmax_on
    (fun z => 2 / Ψ.val (A_E z))
    (fun z hz => continuousAt_const.continuousWithinAt.div (hΨ_cont z hz)
      (ne_of_gt (Ψ.pos (A_E z) (hAE_sym z hz) (hAE_adm z hz))))
    (fun z hz => div_nonneg (by norm_num) (le_of_lt (Ψ.pos (A_E z) (hAE_sym z (hK_sub_Ubig hz))
      (hAE_adm z (hK_sub_Ubig hz)))))
  obtain ⟨MRm, hMRm_nn, hMRm⟩ := hmax_on
    (fun z => ∑ a, ∑ b, ∑ c, ∑ d, |Rm_E z a b c d|)
    (ic_continuousOn_sum fun a _ =>
      ic_continuousOn_sum fun b _ =>
        ic_continuousOn_sum fun c _ =>
          ic_continuousOn_sum fun d _ => (hRmE_cont a b c d).abs)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨MD1, hMD1_nn, hMD1⟩ := hmax_on
    (fun z => ∑ a, ∑ b, ∑ c, |D1_E z a b c|)
    (ic_continuousOn_sum fun a _ =>
      ic_continuousOn_sum fun b _ =>
        ic_continuousOn_sum fun c _ => (hD1E_cont a b c).abs)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let Mbound : ℝ := max (max MHess (MInvΨ * LamF ^ 2)) (max MRm MD1)
  have hMb_nn : 0 ≤ Mbound :=
    le_trans hMHess_nn (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨U, hU_open, hx₀U, lamF, LamF, Mbound, hlamF_pos, hLamF_nn, hMb_nn, fun x hxU => ?_⟩
  have hxK : x ∈ K := hU_sub_K hxU
  have hxUbig : x ∈ Ubig := hK_sub_Ubig hxK
  let O := basisTransitionMat (bEf x hxUbig) (tangentBasisAt I hn x)
  have hO : Oᵀ * O = 1 := basisTransitionMat_transpose_mul _ _
  have hO' : O * Oᵀ = 1 := basisTransitionMat_mul_transpose _ _
  have hO_exp : ∀ m : Fin n, tangentBasisAt I hn x m = ∑ a, O a m • Ef a x := fun m => by
    simpa [bEf, O] using (sum_basisTransitionMat_smul (bEf x hxUbig) (tangentBasisAt I hn x) m).symm
  have hval_eq : (α.toSmoothSymTensor I hn).val x = rotMat O (A_E x) := by
    ext i j
    simp only [SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, rotMat_apply, A_E]
    rw [hO_exp i, hO_exp j, ic_bilin_sum_sum]
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ.val ((α.toSmoothSymTensor I hn).val x) :=
    Ψ.smooth _ ((α.toSmoothSymTensor I hn).val_symm x) (hadm x)
  have hG_rot : matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) =
      rotMat O (matGrad Ψ.val (A_E x)) := by
    ext i j; rw [hval_eq]
    exact matGrad_rotMat Ψ.orth_inv hO hO' (by rw [← hval_eq]; exact hΨ_c2.differentiableAt (by norm_num)) i j
  have hH_rot : ∀ i j r s, matHess Ψ.val ((α.toSmoothSymTensor I hn).val x) i j r s =
      rotTensor4 O (matHess Ψ.val (A_E x)) i j r s := fun i j r s => by
    rw [hval_eq]
    exact matHess_rotMat Ψ.orth_inv hO hO' (by rw [← hval_eq]; exact hΨ_c2) i j r s
  have hG_bnd : ∀ i j, |matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) i j| ≤ LamF := fun i j => by
    rw [hG_rot]
    exact le_trans (abs_rotMat_le_frob hO' _ i j) (hLamF x hxK)
  refine ⟨?_, hG_bnd, ?_, ?_, ?_, ?_⟩
  · -- Uniform ellipticity!
    intro v
    let u : Fin n → ℝ := fun a => ∑ i, O a i * v i
    have hu_norm : ∑ a, (u a) ^ 2 = ∑ i, (v i) ^ 2 := by
      have h1 : ∀ a, u a = rotVec Oᵀ v a := fun a => by
        simp [u, rotVec, Matrix.transpose_apply]
      simp_rw [h1]
      exact rotVec_norm_sq (by simpa using hO) v
    have hquad : ∑ i, ∑ j, matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) i j * v i * v j =
        ∑ a, ∑ b, matGrad Ψ.val (A_E x) a b * u a * u b := by
      simp_rw [hG_rot, rotMat_apply]
      calc
        ∑ i, ∑ j, (∑ a, ∑ b, O a i * O b j * matGrad Ψ.val (A_E x) a b) * v i * v j
            = ∑ i, ∑ j, ∑ a, ∑ b, matGrad Ψ.val (A_E x) a b * (O a i * v i) * (O b j * v j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a, ∑ b, ∑ i, ∑ j, matGrad Ψ.val (A_E x) a b * (O a i * v i) * (O b j * v j) := by
              have s1 : ∀ i, (∑ j, ∑ a, ∑ b, matGrad Ψ.val (A_E x) a b * (O a i * v i) * (O b j * v j)) =
                  ∑ a, ∑ b, ∑ j, matGrad Ψ.val (A_E x) a b * (O a i * v i) * (O b j * v j) := fun i => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
              simp_rw [s1]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ b, matGrad Ψ.val (A_E x) a b * u a * u b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              have hprod_sum : ∀ (c : ℝ) (f g : Fin n → ℝ),
                  (∑ i, ∑ j, c * f i * g j) = c * (∑ i, f i) * (∑ j, g j) := fun c f g => by
                rw [Finset.mul_sum (a := c), Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
              exact hprod_sum (matGrad Ψ.val (A_E x) a b) (fun i => O a i * v i) (fun j => O b j * v j)
    rw [hquad, ← hu_norm]
    exact hlamF x hxK u
  · -- `|matHess| ≤ Mbound`!
    intro i j r s
    rw [hH_rot i j r s]
    exact le_trans (abs_rotTensor4_le_sum_abs hO' _ i j r s)
      (le_trans (hMHess x hxK) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · -- `|(2 / Ψ) * matGrad * matGrad| ≤ Mbound`!
    intro i j r s
    have hΨeq : Ψ.val ((α.toSmoothSymTensor I hn).val x) = Ψ.val (A_E x) := by
      rw [hval_eq, Ψ.orth_inv _ O hO hO']
    rw [hΨeq, abs_mul, abs_mul]
    have hpos : 0 < 2 / Ψ.val (A_E x) :=
      div_pos (by norm_num) (Ψ.pos (A_E x) (hAE_sym x hxUbig) (hAE_adm x hxUbig))
    rw [abs_of_pos hpos]
    have h1 := hMInvΨ x hxK
    have h2 := hG_bnd i j
    have h3 := hG_bnd r s
    have hmul : 2 / Ψ.val (A_E x) * |matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) i j| *
        |matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x) r s| ≤ MInvΨ * LamF ^ 2 := by
      calc
        _ ≤ MInvΨ * LamF * LamF :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hMInvΨ_nn) h3 (abs_nonneg _)
            (mul_nonneg hMInvΨ_nn hLamF_nn)
        _ = MInvΨ * LamF ^ 2 := by ring
    exact le_trans hmul (le_trans (le_max_right _ _) (le_max_left _ _))
  · -- `|Rm| ≤ Mbound`!
    intro i j k l
    have hRm_eq : (tauCetiRiemannianManifold I hn).Rm x i j k l = rotTensor4 O (Rm_E x) i j k l := by
      have hR_lin : ∀ (u₁ u₂ u₃ u₄ : TangentSpace I x),
          cov.riemannCurvatureTensor x u₁ u₂ u₃ u₄ = ⟪cov.curvatureTensor x u₁ u₂ u₃, u₄⟫_ℝ :=
        fun _ _ _ _ => rfl
      simp only [tauCetiRiemannianManifold, hO_exp, rotTensor4]
      change ⟪cov.curvatureTensor x (∑ a, O a i • Ef a x) (∑ b, O b j • Ef b x) (∑ d, O d l • Ef d x),
        ∑ c, O c k • Ef c x⟫_ℝ = _
      have hC1 : cov.curvatureTensor x (∑ a, O a i • Ef a x) =
          ∑ a, O a i • cov.curvatureTensor x (Ef a x) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul _ _ _
      rw [hC1, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left]
      have hC2 : cov.curvatureTensor x (Ef a x) (∑ b, O b j • Ef b x) =
          ∑ b, O b j • cov.curvatureTensor x (Ef a x) (Ef b x) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun b _ => map_smul _ _ _
      rw [hC2, LinearMap.sum_apply, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [LinearMap.smul_apply, real_inner_smul_left, map_sum, sum_inner, Finset.mul_sum]
      have hinner_exp : ∀ d : Fin n,
          ⟪cov.curvatureTensor x (Ef a x) (Ef b x) (O d l • Ef d x), ∑ c, O c k • Ef c x⟫_ℝ =
          ∑ c, O c k * (O d l * Rm_E x a b c d) := fun d => by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun c _ => by
          rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hR_lin]
          change O d l * (O c k * Rm_E x a b c d) = _
          ring
      simp_rw [hinner_exp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hRm_eq]
    exact le_trans (abs_rotTensor4_le_sum_abs hO' (Rm_E x) i j k l)
      (le_trans (hMRm x hxK) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · -- `|deriv1| ≤ Mbound`!
    intro a b c
    have hD1_eq : (α.toSmoothSymTensor I hn).deriv1 x a b c = rotTensor3 O (D1_E x) a b c := by
      simp only [SmoothBilinSection.toSmoothSymTensor, hO_exp, rotTensor3]
      have hL1 : cov.derivBilinearTensor α.toFun x (∑ p, O p a • Ef p x) =
          ∑ p, O p a • cov.derivBilinearTensor α.toFun x (Ef p x) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun p _ => map_smul _ _ _
      rw [hL1, ic_clm_sum_apply, ic_clm_sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ic_clm_smul_apply, ic_clm_smul_apply, smul_eq_mul, ic_bilin_sum_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by change O p a * (O q b * O r c * D1_E x p q r) = _; ring
    rw [hD1_eq]
    exact le_trans (abs_rotTensor3_le_sum_abs hO' (D1_E x) a b c)
      (le_trans (hMD1 x hxK) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-! ## 4. Fully Intrinsic Riemannian Statements of Bryan–Ivaki–Scheuer's Core Theorems -/

/-- **Intrinsic Lemma 3.2 (Subtrace Viscosity Test-Function Identities)** on any genuine smooth
Riemannian manifold `(M, g, ∇_LC)` with genuine `mgradient I` and `hessian I`. -/
theorem lemma_3_2_subtrace_viscosity_riemannian {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (α : SmoothBilinSection I M)
    (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hdiag : rotMat Q ((α.toSmoothSymTensor I hn).val x₀) = Matrix.diagonal lam)
    {ξ : M → ℝ} (hξ_sm : ContMDiffAt I 𝓘(ℝ) 2 ξ x₀)
    (hξ_eq : ξ x₀ = subtrace m ((α.toSmoothSymTensor I hn).val x₀))
    (hξ_le : ∀ᶠ y in 𝓝 x₀, ξ y ≤ subtrace m ((α.toSmoothSymTensor I hn).val y))
    (i : Fin n) :
    let hA0 : (rotMat Q ((α.toSmoothSymTensor I hn).val x₀)).IsHermitian :=
      rotMat_isHermitian Q ((α.toSmoothSymTensor I hn).val_symm x₀)
    let Dm := multCutoff hA0 m hm1 hmn
    let v := rotateBasis (tangentBasisAt I hn x₀) Q hQ i
    mvfderiv I ξ x₀ v =
      ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x₀) k k i ∧
    hessian I ξ x₀ v v ≤
      (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x₀) k k i i) -
      2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        ∑ r ∈ Finset.univ.filter (fun j : Fin n => Dm ≤ j.val),
          (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x₀) k r i) ^ 2 / (lam r - lam k) := by
  have hsup : IsManifoldLowerSupportAt (tauCetiRiemannianManifold I hn)
      (fun x => subtrace m ((α.toSmoothSymTensor I hn).val x)) ξ x₀ :=
    ⟨hξ_sm, hξ_le, hξ_eq⟩
  have h32 := lemma_3_2_subtrace_viscosity hm1 hmn (α.toSmoothSymTensor I hn) x₀ Q hQ hQ'
    lam hlam_mono hdiag hsup i
  dsimp only
  rw [← rotVec_grad_eq_mvfderiv I hn hQ i, ← rotMat_hess_eq_hessian I hn hQ i]
  exact h32

/-- **Intrinsic Corollary 3.3 (Controlling `∇α` at a lower support)** on any genuine smooth
Riemannian manifold `(M, g, ∇_LC)`. -/
theorem corollary_3_3_nabla_alpha_riemannian {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (α : SmoothBilinSection I M)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hker : ∀ x, m - 1 ≤ Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap))
    (x₀ : M) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hdiag : rotMat Q ((α.toSmoothSymTensor I hn).val x₀) = Matrix.diagonal lam)
    {ξ : M → ℝ} (hξ_sm : ContMDiffAt I 𝓘(ℝ) 2 ξ x₀)
    (hξ_eq : ξ x₀ = subtrace m ((α.toSmoothSymTensor I hn).val x₀))
    (hξ_le : ∀ᶠ y in 𝓝 x₀, ξ y ≤ subtrace m ((α.toSmoothSymTensor I hn).val y))
    (i : Fin n) :
    let hA0 : (rotMat Q ((α.toSmoothSymTensor I hn).val x₀)).IsHermitian :=
      rotMat_isHermitian Q ((α.toSmoothSymTensor I hn).val_symm x₀)
    let D1 := multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn)
    let Dm := multCutoff hA0 m hm1 hmn
    let v := rotateBasis (tangentBasisAt I hn x₀) Q hQ i
    (lam ⟨0, by omega⟩ = 0 →
      ∀ k l : Fin n, k.val < D1 → l.val < D1 →
        rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x₀) k l i = 0) ∧
    (0 < lam ⟨m - 1, by omega⟩ →
      ∀ k l : Fin n, m - 1 ≤ k.val → k.val < Dm → m - 1 ≤ l.val → l.val < Dm →
        rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x₀) k l i =
          if k = l then mvfderiv I ξ x₀ v else 0) := by
  have hsup : IsManifoldLowerSupportAt (tauCetiRiemannianManifold I hn)
      (fun x => subtrace m ((α.toSmoothSymTensor I hn).val x)) ξ x₀ :=
    ⟨hξ_sm, hξ_le, hξ_eq⟩
  have h33 := corollary_3_3_nabla_alpha hm1 hmn (α.toSmoothSymTensor I hn)
    (fun x => (α.posSemidef_val_iff I hn x).mp (hpsd x))
    (fun x => by rw [← α.finrank_ker_eq I hn x]; exact hker x)
    x₀ Q hQ hQ' lam hlam_mono hdiag hsup i
  dsimp only
  rw [← rotVec_grad_eq_mvfderiv I hn hQ i]
  exact h33

/-- **Intrinsic Theorem 3.4 (Viscosity Differential Inequality for `σ_m(α)`)** on any genuine
smooth Riemannian manifold `(M, g, ∇_LC)`. -/
theorem theorem_3_4_viscosity_inequality_riemannian {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Γ : CurvatureCone n}
    (F : PointwiseCurvatureFn (tauCetiRiemannianManifold I hn) Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaF F ((α.toSmoothSymTensor I hn).val x) Q x
            (fun a b => rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) k k a) ^ 2)))
    (hker : ∀ x, m - 1 ≤ Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap)) :
    ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF c : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ c ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
            ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA ((α.toSmoothSymTensor I hn).val x) x i j| ≤ LamF) ∧
          ∀ ξ : M → ℝ,
            ContMDiffAt I 𝓘(ℝ) 2 ξ x →
            ξ x = subtrace m ((α.toSmoothSymTensor I hn).val x) →
            (∀ᶠ y in 𝓝 x, ξ y ≤ subtrace m ((α.toSmoothSymTensor I hn).val y)) →
            ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
                hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) ≤
              c * (ξ x + ‖mgradient I ξ x‖) := by
  have h34 := theorem_3_4_viscosity_inequality hm1 hmn F (α.toSmoothSymTensor I hn)
    (hcod.toIsCodazzi I hn)
    (fun x => (α.posSemidef_val_iff I hn x).mp (hpsd x))
    hadm hpde homega
    (fun x => by rw [← α.finrank_ker_eq I hn x]; exact hker x)
  intro x₀
  obtain ⟨U, hUo, hx₀, lamF, LamF, c, h1, h2, h3, hU⟩ := h34 x₀
  refine ⟨U, hUo, hx₀, lamF, LamF, c, h1, h2, h3, fun x hx => ?_⟩
  obtain ⟨hell, hbnd, hsup⟩ := hU x hx
  refine ⟨hell, hbnd, fun ξ hsm heq hle => ?_⟩
  have hres := hsup ξ ⟨hsm, hle, heq⟩
  have hnorm : Real.sqrt (∑ i : Fin n,
      ((tauCetiRiemannianManifold I hn).grad ξ x i) ^ 2) = ‖mgradient I ξ x‖ := by
    let b := tangentBasisAt I hn x
    have hgrad_eq : ∀ i : Fin n,
        (tauCetiRiemannianManifold I hn).grad ξ x i = ⟪mgradient I ξ x, b i⟫_ℝ := fun i => by
      simp only [tauCetiRiemannianManifold, inner_mgradient, b]
    have hsq : ∑ i : Fin n, ⟪mgradient I ξ x, b i⟫_ℝ ^ 2 = ‖mgradient I ξ x‖ ^ 2 := by
      have hparseval := b.sum_sq_norm_inner_right (mgradient I ξ x)
      rw [← hparseval]
      refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    simp_rw [hgrad_eq]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm] at hres
  have hlhs_eq :
      ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
        (tauCetiRiemannianManifold I hn).hess ξ x i j =
      ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
        hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) := by
    simp only [tauCetiRiemannianManifold, Matrix.of_apply]
    have hterm : ∀ i j : Fin n,
        F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
          ((hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) +
            hessian I ξ x (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)) / 2) =
        (F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
            hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) +
          F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
            hessian I ξ x (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)) / 2 := fun i j => by ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    have hsym : ∀ i j : Fin n,
        F.dA ((α.toSmoothSymTensor I hn).val x) x j i =
        F.dA ((α.toSmoothSymTensor I hn).val x) x i j := fun i j => by
      have h := F.dA_symm ((α.toSmoothSymTensor I hn).val x) x
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact congrFun (congrFun h i) j
    have hswap : (∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
          hessian I ξ x (tangentBasisAt I hn x j) (tangentBasisAt I hn x i)) =
        ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
          hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]
    rw [hswap]
    have h2 : ∀ S : ℝ, (S + S) / 2 = S := fun S => by ring
    exact h2 _
  rwa [← hlhs_eq]

/-- **Intrinsic Theorem 1.5 (Non-Homogeneous Constant Rank Theorem)** on any connected smooth
Riemannian manifold `(M, g, ∇_LC)`. -/
theorem theorem_1_5_nonhomogeneous_crt_riemannian [ConnectedSpace M]
    {Γ : CurvatureCone n}
    (F : PointwiseCurvatureFn (tauCetiRiemannianManifold I hn) Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaF F ((α.toSmoothSymTensor I hn).val x) Q x
            (fun a b => rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) k k a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (α.toFun y).toLinearMap) := by
  intro x y
  rw [α.finrank_ker_eq I hn x, α.finrank_ker_eq I hn y]
  exact theorem_1_5_nonhomogeneous_crt F (α.toSmoothSymTensor I hn)
    (hcod.toIsCodazzi I hn)
    (fun z => (α.posSemidef_val_iff I hn z).mp (hpsd z))
    hadm hpde homega x y

/-- **Intrinsic Homogeneous CRT (General Curvature-Adjusted Form)** on any connected smooth
finite-dimensional Riemannian manifold `(M, g, ∇_LC)`.

Unifies **Theorem 1.2** (standard homogeneous CRT), **Theorem 2.2** ($L_p$-Christoffel–Minkowski on
$\mathbb{H}^n$ and $\mathbb{S}^n$), and **Theorem 2.5** (hypersurfaces in Riemannian and Lorentzian
spaceforms), deriving all PDE derivatives and local uniform bounds automatically from smoothness. -/
theorem theorem_homogeneous_crt_riemannian_of_omega_bound [ConnectedSpace M]
    {Γ : CurvatureCone n}
    (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (f : M → ℝ) (hf_sm : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hpde : ∀ x, Ψ.val ((α.toSmoothSymTensor I hn).val x) = f x)
    (homega_f : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
        (hQ : Qᵀ * Q = 1), Q * Qᵀ = 1 →
        rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ m : Fin n,
          2 * (f x)⁻¹ * (mvfderiv I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)) ^ 2 -
            hessian I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)
              (rotateBasis (tangentBasisAt I hn x) Q hQ m) +
            ∑ i : Fin n, rotMat Q (matGrad Ψ.val ((α.toSmoothSymTensor I hn).val x)) i i * lam i *
              (leviCivitaConnection I M).riemannCurvatureTensor x
                (rotateBasis (tangentBasisAt I hn x) Q hQ i)
                (rotateBasis (tangentBasisAt I hn x) Q hQ m)
                (rotateBasis (tangentBasisAt I hn x) Q hQ m)
                (rotateBasis (tangentBasisAt I hn x) Q hQ i) ≥
            -c₀ * (lam m + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) m m a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (α.toFun y).toLinearMap) := by
  let RM := tauCetiRiemannianManifold (M := M) I hn
  have _ := hf_pos
  let αT := α.toSmoothSymTensor I hn
  let ΨH := Ψ.toHomogeneousCurvatureFn
  let F : PointwiseCurvatureCore RM Γ :=
    { val := fun A x => Ψ.val A - f x
      dA := fun A _ => matGrad Ψ.val A
      d2A := fun A _ => matHess Ψ.val A
      dx := fun _ x k => -(RM.grad f x k)
      dxdA := fun _ _ _ _ _ => 0
      d2x := fun _ x k l => -(RM.hess f x k l)
      Phi := fun A _ i j r s => (2 / Ψ.val A) * matGrad Ψ.val A i j * matGrad Ψ.val A r s
      dA_symm := fun A _ => matGrad_isHermitian Ψ.val A
      strictly_elliptic := fun A hA _ had => Ψ.strictly_elliptic A hA had
      dA_diag_in_eigenframe := fun A Q _ lam hQ hQ' hdiag =>
        ΨH.dA_diag_in_eigenframe A Q lam hQ hQ' hdiag
      dA_cont_eps := fun A hA had _ => ΨH.dA_cont_eps A hA had
      d2A_cont_eps := fun A hA had _ => ΨH.d2A_cont_eps A hA had
      Phi_cont_eps := fun A hA had _ i j r s => by
        have hval := ΨH.val_cont_eps A hA had
        have hne : Ψ.val (A + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := by
          simpa using ne_of_gt (Ψ.pos A hA had)
        exact ((continuousAt_const.div hval hne).mul (ΨH.dA_cont_eps A hA had i j)).mul
          (ΨH.dA_cont_eps A hA had r s)
      phi_inverse_concave := fun B Q _ μ hQ hQ' hdiag hμ η hη => by
        have hB : B.IsHermitian := by
          have hB_eq : B = Q * Matrix.diagonal μ * Qᵀ := by
            calc B = 1 * B * 1 := by simp
              _ = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQ']
              _ = Q * (Qᵀ * B * Q) * Qᵀ := by simp [Matrix.mul_assoc]
              _ = Q * Matrix.diagonal μ * Qᵀ := by rw [← rotMat, hdiag]
          rw [hB_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
        have hand := andrews_inverse_concavity ΨH B Q hB μ hQ hQ' hdiag hμ η hη
        have hPhi_eq :
            ∑ i, ∑ j, ∑ r, ∑ s,
              rotTensor4 Q (fun a b c d => (2 / Ψ.val B) * matGrad Ψ.val B a b * matGrad Ψ.val B c d) i j r s * η i j * η r s =
            (2 / Ψ.val B) * (∑ i, ∑ j, rotMat Q (matGrad Ψ.val B) i j * η i j) ^ 2 := by
          simp_rw [rotTensor4_outer_sq]
          exact sum4_outer_sq (rotMat Q (matGrad Ψ.val B)) η (2 / Ψ.val B)
        rw [hPhi_eq]; exact hand }
  have hloc := smooth_homogeneous_local_bounds I hn Ψ α hadm
  have hlocal_bnds_core : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, F.dA (αT.val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA (αT.val x) x i j| ≤ LamF) ∧
          (∀ i j r s, |F.d2A (αT.val x) x i j r s| ≤ Mbound) ∧
          (∀ i j r s, |F.Phi (αT.val x) x i j r s| ≤ Mbound) ∧
          (∀ k i j, |F.dxdA (αT.val x) x k i j| ≤ Mbound) ∧
          (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
          (∀ a b c, |αT.deriv1 x a b c| ≤ Mbound) := fun x₀ => by
    obtain ⟨U, hUo, hx₀, lamF, LamF, Mb, h1, h2, h3, hU⟩ := hloc x₀
    refine ⟨U, hUo, hx₀, lamF, LamF, Mb, h1, h2, h3, fun x hx => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hU x hx
    exact ⟨a1, a2, a3, a4, fun _ _ _ => by simpa [F] using h3, a5, a6⟩
  have hpde_d2_core : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
      (∑ i, ∑ j, ∑ r, ∑ s,
          rotTensor4 Q (F.d2A (αT.val x) x) i j r s *
            rotTensor3 Q (αT.deriv1 x) i j k * rotTensor3 Q (αT.deriv1 x) r s k) +
      2 * (∑ i, ∑ j, rotTensor3 Q (F.dxdA (αT.val x) x) k i j * rotTensor3 Q (αT.deriv1 x) i j k) +
      (∑ i, ∑ j, rotMat Q (F.dA (αT.val x) x) i j * rotTensor4 Q (αT.deriv2 x) i j k k) +
      rotMat Q (Matrix.of (F.d2x (αT.val x) x)) k k = 0 := fun x Q hQ hQ' k => by
    have h2 := (smooth_homogeneous_pde_derivs I hn Ψ α hadm hf_sm hpde x hQ hQ' k).2
    have hdxdA0 : ∀ i j : Fin n, rotTensor3 Q (F.dxdA (αT.val x) x) k i j = 0 := fun i j => by
      simp [F, rotTensor3]
    have hd2x_neg : rotMat Q (Matrix.of (F.d2x (αT.val x) x)) k k = -rotMat Q (RM.hess f x) k k := by
      simp only [F, rotMat_apply, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
    simp_rw [hdxdA0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hd2x_neg]
    exact h2
  have homega_core : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (αT.val x) = Matrix.diagonal lam →
        ∀ m : Fin n,
          omegaFCore F (αT.val x) Q x (fun a b => rotTensor3 Q (αT.deriv1 x) a b m) m ≥
            -cω * (lam m + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (αT.deriv1 x) m m a) ^ 2)) := by
    intro x₀
    obtain ⟨U, hUo, hx₀, c₀, hc₀, hU⟩ := homega_f x₀
    refine ⟨U, hUo, hx₀, c₀, hc₀, fun x hx Q lam hQ hQ' hdiag m => ?_⟩
    have hΨ_eq : Ψ.val (αT.val x) = f x := hpde x
    have hpde1_m := (smooth_homogeneous_pde_derivs I hn Ψ α hadm hf_sm hpde x hQ hQ' m).1
    have hF1_diag : ∀ i j : Fin n, i ≠ j → rotMat Q (matGrad Ψ.val (αT.val x)) i j = 0 :=
      ΨH.dA_diag_in_eigenframe (αT.val x) Q lam hQ hQ' hdiag
    have homega_eq :
        omegaFCore F (αT.val x) Q x (fun a b => rotTensor3 Q (αT.deriv1 x) a b m) m =
        2 * (f x)⁻¹ * (rotVec Q (RM.grad f x) m) ^ 2 - rotMat Q (RM.hess f x) m m +
          ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m := by
      unfold omegaFCore
      have hPhi_val :
          ∑ i, ∑ j, ∑ r, ∑ s,
            rotTensor4 Q (F.Phi (αT.val x) x) i j r s *
              rotTensor3 Q (αT.deriv1 x) i j m * rotTensor3 Q (αT.deriv1 x) r s m =
          2 * (f x)⁻¹ * (rotVec Q (RM.grad f x) m) ^ 2 := by
        have hfac : ∀ i j r s : Fin n,
            rotTensor4 Q (F.Phi (αT.val x) x) i j r s =
            (2 / f x) * rotMat Q (matGrad Ψ.val (αT.val x)) i j *
              rotMat Q (matGrad Ψ.val (αT.val x)) r s := fun i j r s => by
          change rotTensor4 Q (fun a b c d => (2 / Ψ.val (αT.val x)) *
            matGrad Ψ.val (αT.val x) a b * matGrad Ψ.val (αT.val x) c d) i j r s = _
          rw [hΨ_eq, rotTensor4_outer_sq]
        simp_rw [hfac]
        rw [sum4_outer_sq (rotMat Q (matGrad Ψ.val (αT.val x)))
          (fun i j => rotTensor3 Q (αT.deriv1 x) i j m) (2 / f x), hpde1_m, div_eq_mul_inv]
      have hd2x_val : rotMat Q (Matrix.of (F.d2x (αT.val x) x)) m m = -rotMat Q (RM.hess f x) m m := by
        simp only [F, rotMat_apply, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
      have hdxdA_val : ∑ i, ∑ j, rotTensor3 Q (F.dxdA (αT.val x) x) m i j *
          rotTensor3 Q (αT.deriv1 x) i j m = 0 := by simp [F, rotTensor3]
      have hcurv_eq :
          ∑ i, ∑ j, ∑ p, rotMat Q (F.dA (αT.val x) x) i j * rotMat Q (αT.val x) p i *
            rotTensor4 Q (RM.Rm x) p m j m =
          ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [hdiag, Finset.sum_eq_single i]
          · simp [F]
          · intro p _ hp; simp [hp]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro j _ hj
          refine Finset.sum_eq_zero fun p _ => ?_
          have h0 : rotMat Q (F.dA (αT.val x) x) i j = 0 := hF1_diag i j hj.symm
          simp [h0]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hPhi_val, hd2x_val, hdxdA_val, hcurv_eq]; ring
    have hsum_rm :
        (∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i * rotTensor4 Q (RM.Rm x) i m i m) =
        ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i *
          (leviCivitaConnection I M).riemannCurvatureTensor x
            (rotateBasis (tangentBasisAt I hn x) Q hQ i)
            (rotateBasis (tangentBasisAt I hn x) Q hQ m)
            (rotateBasis (tangentBasisAt I hn x) Q hQ m)
            (rotateBasis (tangentBasisAt I hn x) Q hQ i) :=
      Finset.sum_congr rfl fun i _ => by rw [rotTensor4_Rm_eq_riemannCurvatureTensor I hn hQ i m]
    rw [homega_eq, rotVec_grad_eq_mvfderiv I hn hQ m, rotMat_hess_eq_hessian I hn hQ m, hsum_rm]
    exact hU x hx Q lam hQ hQ' hdiag m
  intro x y
  rw [α.finrank_ker_eq I hn x, α.finrank_ker_eq I hn y]
  exact theorem_1_5_nonhomogeneous_crt_core F αT (hcod.toIsCodazzi I hn)
    (fun z => (α.posSemidef_val_iff I hn z).mp (hpsd z))
    hadm hlocal_bnds_core hpde_d2_core homega_core x y

/-- **Fully Intrinsic Theorem 1.2 (Homogeneous Constant Rank Theorem, Bryan–Ivaki–Scheuer 2023 /
Caffarelli–Guan–Ma [CGM07, Thm. 1.4])** on ANY connected smooth finite-dimensional Riemannian
manifold `(M, g, ∇_LC)`!

**Zero postulated bridges**: takes ONLY:
- genuine Riemannian manifold `(M, g, ∇_LC)`,
- genuine smooth curvature function `Ψ : SmoothHomogeneousCurvatureFn n Γ`,
- genuine smooth symmetric `(0,2)`-tensor `α : SmoothBilinSection I M` satisfying genuine
  Levi-Civita Codazzi symmetry `IsLeviCivitaCodazzi I α`,
- genuine smooth positive RHS `f : M → ℝ` with `Ψ(α) = f`,
- continuous sectional curvature lower bound `τ : M → ℝ` via `riemannCurvatureTensor`,
- genuine Riemannian Hessian inequality `∇²(f⁻¹) + τ f⁻¹ g ≥ 0` via `TauCeti.Manifold.hessian`. -/
theorem theorem_1_2_homogeneous_crt_riemannian [ConnectedSpace M]
    {Γ : CurvatureCone n}
    (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (f : M → ℝ) (hf_sm : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hpde : ∀ x, Ψ.val ((α.toSmoothSymTensor I hn).val x) = f x)
    (τ : M → ℝ) (hτ_cont : Continuous τ)
    (hsec_lb : ∀ (x : M) (u v : TangentSpace I x),
      ⟪u, u⟫_ℝ = 1 → ⟪v, v⟫_ℝ = 1 → ⟪u, v⟫_ℝ = 0 →
      τ x ≤ (leviCivitaConnection I M).riemannCurvatureTensor x u v v u)
    (hinv_conv : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ hessian I (fun y => (f y)⁻¹) x v v + τ x * (f x)⁻¹ * ⟪v, v⟫_ℝ) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (α.toFun y).toLinearMap) := by
  let RM := tauCetiRiemannianManifold (M := M) I hn
  have _ := hf_pos
  let αT := α.toSmoothSymTensor I hn
  let ΨH := Ψ.toHomogeneousCurvatureFn
  have hloc := smooth_homogeneous_local_bounds I hn Ψ α hadm
  refine theorem_homogeneous_crt_riemannian_of_omega_bound I hn Ψ α hcod hpsd hadm
    f hf_sm hf_pos hpde ?_
  intro x₀
  obtain ⟨U₁, hU₁o, hx₀₁, lamF, LamF, _, hlamF, hLamF, _, hU₁⟩ := hloc x₀
  let U₂ : Set M := {x : M | |τ x - τ x₀| < 1}
  have hU₂o : IsOpen U₂ := isOpen_Iio.preimage ((hτ_cont.sub continuous_const).abs)
  have hx₀₂ : x₀ ∈ U₂ := by simp [U₂]
  let Mτ : ℝ := |τ x₀| + 1
  have hMτ : 0 ≤ Mτ := by positivity
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hx₀₁, hx₀₂⟩, Mτ * ((n : ℝ) ^ 2 * LamF), by positivity, ?_⟩
  intro x ⟨hx₁, hx₂⟩ Q lam hQ hQ' hdiag m
  obtain ⟨hF_ell, hF_bnd, _, _, _, _⟩ := hU₁ x hx₁
  have hτ_bnd : |τ x| ≤ Mτ := by
    have h1 : |τ x - τ x₀| < 1 := hx₂
    have h2 := abs_sub_abs_le_abs_sub (τ x) (τ x₀)
    linarith
  have hΨ_eq : Ψ.val (αT.val x) = f x := hpde x
  have hfpos : 0 < f x := hf_pos x
  have hF1_bnds : ∀ i : Fin n, lamF ≤ rotMat Q (matGrad Ψ.val (αT.val x)) i i ∧
      rotMat Q (matGrad Ψ.val (αT.val x)) i i ≤ (n : ℝ) ^ 2 * LamF := fun i =>
    rotMat_diag_bounds hQ hLamF hF_ell hF_bnd i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i :=
    posSemidef_diag_nonneg ((α.posSemidef_val_iff I hn x).mp (hpsd x)) hdiag
  have hRm_mm : (leviCivitaConnection I M).riemannCurvatureTensor x
      (rotateBasis (tangentBasisAt I hn x) Q hQ m)
      (rotateBasis (tangentBasisAt I hn x) Q hQ m)
      (rotateBasis (tangentBasisAt I hn x) Q hQ m)
      (rotateBasis (tangentBasisAt I hn x) Q hQ m) = 0 := by
    rw [← rotTensor4_Rm_eq_riemannCurvatureTensor I hn hQ m m]
    exact rotTensor4_diag_zero Q (RM.Rm x) (RM.Rm_antisymm12 x) m
  have hsec_Q : ∀ i : Fin n, i ≠ m →
      τ x ≤ (leviCivitaConnection I M).riemannCurvatureTensor x
        (rotateBasis (tangentBasisAt I hn x) Q hQ i)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ i) := fun i him => by
    let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
    have h1 : ⟪vQ i, vQ i⟫_ℝ = 1 := by simp
    have h2 : ⟪vQ m, vQ m⟫_ℝ = 1 := by simp
    have h3 : ⟪vQ i, vQ m⟫_ℝ = 0 := by simp [him]
    exact hsec_lb x (vQ i) (vQ m) h1 h2 h3
  have hcurv_lb :
      ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i *
        (leviCivitaConnection I M).riemannCurvatureTensor x
          (rotateBasis (tangentBasisAt I hn x) Q hQ i)
          (rotateBasis (tangentBasisAt I hn x) Q hQ m)
          (rotateBasis (tangentBasisAt I hn x) Q hQ m)
          (rotateBasis (tangentBasisAt I hn x) Q hQ i) ≥
      τ x * f x - τ x * rotMat Q (matGrad Ψ.val (αT.val x)) m m * lam m := by
    have heuler : ∑ i : Fin n, rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i = f x := by
      rw [← hΨ_eq]
      exact ΨH.euler_one_homog (αT.val x) Q lam hQ hQ' hdiag (αT.val_symm x) (hadm x)
    have hsplit : τ x * f x - τ x * rotMat Q (matGrad Ψ.val (αT.val x)) m m * lam m =
        ∑ i : Fin n, if i = m then 0 else τ x * (rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hcompl : Finset.univ.filter (fun i : Fin n => ¬ i = m) = Finset.univ.erase m := by
        ext i; simp [Finset.mem_erase]
      rw [hcompl, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ m), heuler]; ring
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases him : i = m
    · subst him; rw [hRm_mm]; simp
    · simp only [him, ↓reduceIte]
      have hnn : 0 ≤ rotMat Q (matGrad Ψ.val (αT.val x)) i i * lam i :=
        mul_nonneg (le_trans (le_of_lt hlamF) (hF1_bnds i).1) (hlam_nn i)
      linarith [mul_le_mul_of_nonneg_left (hsec_Q i him) hnn]
  have htau_psi_bnd :
      -(Mτ * ((n : ℝ) ^ 2 * LamF)) * lam m ≤ -(τ x * rotMat Q (matGrad Ψ.val (αT.val x)) m m * lam m) := by
    have h1 : τ x ≤ Mτ := (abs_le.mp hτ_bnd).2
    have h2 : rotMat Q (matGrad Ψ.val (αT.val x)) m m ≤ (n : ℝ) ^ 2 * LamF := (hF1_bnds m).2
    have h3 : 0 ≤ rotMat Q (matGrad Ψ.val (αT.val x)) m m := le_trans (le_of_lt hlamF) (hF1_bnds m).1
    have hprod : τ x * rotMat Q (matGrad Ψ.val (αT.val x)) m m ≤ Mτ * ((n : ℝ) ^ 2 * LamF) := by
      by_cases hτnn : 0 ≤ τ x
      · exact mul_le_mul h1 h2 h3 hMτ
      · have hneg : τ x * rotMat Q (matGrad Ψ.val (αT.val x)) m m ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hτnn) h3
        have hpos : 0 ≤ Mτ * ((n : ℝ) ^ 2 * LamF) := by positivity
        linarith
    nlinarith [hlam_nn m]
  have hinv_m : 0 ≤ 2 * (f x)⁻¹ * (mvfderiv I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)) ^ 2 -
      hessian I f x (rotateBasis (tangentBasisAt I hn x) Q hQ m)
        (rotateBasis (tangentBasisAt I hn x) Q hQ m) + τ x * f x := by
    let vm := rotateBasis (tangentBasisAt I hn x) Q hQ m
    have hvm_unit : ⟪vm, vm⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (rotateBasis (tangentBasisAt I hn x) Q hQ).orthonormal.1 m,
        one_pow]
    have hc := hinv_conv x vm
    rw [hessian_inv_eq I ((hf_sm x).of_le (by simp)) hfpos vm, hvm_unit, mul_one] at hc
    have hmul := mul_nonneg (sq_nonneg (f x)) hc
    have halg : (f x) ^ 2 * (-(f x)⁻¹ ^ 2 * hessian I f x vm vm +
        2 * (f x)⁻¹ ^ 3 * (mvfderiv I f x vm) ^ 2 + τ x * (f x)⁻¹) =
        2 * (f x)⁻¹ * (mvfderiv I f x vm) ^ 2 - hessian I f x vm vm + τ x * f x := by
      field_simp [ne_of_gt hfpos]; ring
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (∑ a : Fin n, (rotTensor3 Q (αT.deriv1 x) m m a) ^ 2) :=
    Real.sqrt_nonneg _
  have hc_sqrt : 0 ≤ Mτ * ((n : ℝ) ^ 2 * LamF) *
      Real.sqrt (∑ a : Fin n, (rotTensor3 Q (αT.deriv1 x) m m a) ^ 2) := by positivity
  linarith

/-- **Full-Rank Corollary of Intrinsic Theorem 1.2**:
Under the hypotheses of `theorem_1_2_homogeneous_crt_riemannian`, if `α` is strictly positive
definite at a single point `y₀ ∈ M`, then `α` is strictly positive definite **everywhere** on `M`. -/
theorem theorem_1_2_full_rank_riemannian [ConnectedSpace M]
    {Γ : CurvatureCone n}
    (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (f : M → ℝ) (hf_sm : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hpde : ∀ x, Ψ.val ((α.toSmoothSymTensor I hn).val x) = f x)
    (τ : M → ℝ) (hτ_cont : Continuous τ)
    (hsec_lb : ∀ (x : M) (u v : TangentSpace I x),
      ⟪u, u⟫_ℝ = 1 → ⟪v, v⟫_ℝ = 1 → ⟪u, v⟫_ℝ = 0 →
      τ x ≤ (leviCivitaConnection I M).riemannCurvatureTensor x u v v u)
    (hinv_conv : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ hessian I (fun y => (f y)⁻¹) x v v + τ x * (f x)⁻¹ * ⟪v, v⟫_ℝ)
    {y₀ : M} (hy₀ : ∀ v : TangentSpace I y₀, v ≠ 0 → 0 < α.toFun y₀ v v) :
    ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < α.toFun x v v := by
  have hconst := theorem_1_2_homogeneous_crt_riemannian I hn Ψ α hcod hpsd hadm f hf_sm hf_pos
    hpde τ hτ_cont hsec_lb hinv_conv
  have hconst_mat : ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin ((α.toSmoothSymTensor I hn).val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin ((α.toSmoothSymTensor I hn).val y))) :=
    fun x y => by rw [← α.finrank_ker_eq I hn x, ← α.finrank_ker_eq I hn y]; exact hconst x y
  have hpd := posDef_everywhere_of_const_ker
    (fun z => (α.posSemidef_val_iff I hn z).mp (hpsd z))
    hconst_mat ((α.posDef_val_iff I hn y₀).mp hy₀)
  exact fun x => (α.posDef_val_iff I hn x).mpr (hpd x)

end IntrinsicHelpers

end CrtViscosity

