import CrtViscosity.Geometry.SubtraceViscosity

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter

namespace CrtViscosity

/-- An open convex symmetric cone `Γ ⊆ ℝ^n` containing the positive orthant `Γ_+`. -/
structure CurvatureCone (n : ℕ) where
  carrier : Set (Fin n → ℝ)
  isOpen : IsOpen carrier
  convex : Convex ℝ carrier
  contains_pos : ∀ lam : Fin n → ℝ, (∀ i, 0 < lam i) → lam ∈ carrier
  symm : ∀ (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), lam ∈ carrier → lam ∘ σ ∈ carrier

/-- Core pointwise curvature operator `F(A, x)` on `(M, g)` with `Φ`-inverse concavity,
separated from any specific tensor solution `α` (Bryan–Ivaki–Scheuer Definitions 1.3 and 1.4). -/
structure PointwiseCurvatureCore {M : Type*} [TopologicalSpace M] {n : ℕ}
    (RM : RiemannianManifold M n) (Γ : CurvatureCone n) where
  val : Matrix (Fin n) (Fin n) ℝ → M → ℝ
  dA : Matrix (Fin n) (Fin n) ℝ → M → Matrix (Fin n) (Fin n) ℝ
  d2A : Matrix (Fin n) (Fin n) ℝ → M → Fin n → Fin n → Fin n → Fin n → ℝ
  dx : Matrix (Fin n) (Fin n) ℝ → M → Fin n → ℝ
  dxdA : Matrix (Fin n) (Fin n) ℝ → M → Fin n → Fin n → Fin n → ℝ
  d2x : Matrix (Fin n) (Fin n) ℝ → M → Fin n → Fin n → ℝ
  Phi : Matrix (Fin n) (Fin n) ℝ → M → Fin n → Fin n → Fin n → Fin n → ℝ
  /-- `F^{ij}` is symmetric. -/
  dA_symm : ∀ A x, (dA A x).IsHermitian
  /-- Strict ellipticity: at any `A` with eigenvalues in `Γ`, `F^{ij}` is positive definite. -/
  strictly_elliptic : ∀ A (hA : A.IsHermitian) x, sortedEig hA ∈ Γ.carrier →
    (dA A x).PosDef
  /-- In an orthonormal eigenframe `Q` that diagonalizes `A`, `rotMat Q (dA A x)` is diagonal. -/
  dA_diag_in_eigenframe : ∀ (A Q : Matrix (Fin n) (Fin n) ℝ) (x : M) (lam : Fin n → ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q A = Matrix.diagonal lam →
    ∀ i j : Fin n, i ≠ j → rotMat Q (dA A x) i j = 0
  /-- Continuity of all derivatives along positive perturbations `A + ε I` at `Γ`-admissible `A` as `ε → 0`. -/
  dA_cont_eps : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x i j,
    ContinuousAt (fun ε : ℝ => dA (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) x i j) 0
  d2A_cont_eps : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x i j r s,
    ContinuousAt (fun ε : ℝ => d2A (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) x i j r s) 0
  Phi_cont_eps : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ x i j r s,
    ContinuousAt (fun ε : ℝ => Phi (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) x i j r s) 0
  /-- `Φ`-inverse concavity (Definition 1.4(i)): for any positive definite `B` diagonalized in
  an orthonormal frame `Q` as `diag(μ)` (`μ_j > 0`) and any symmetric `η`:
  `F^{ij,rs} η_{ij} η_{rs} + 2 ∑_{i,j} F^{ii} μ_j⁻¹ η_{ij}^2 ≥ Φ^{ij,rs} η_{ij} η_{rs}`. -/
  phi_inverse_concave : ∀ (B Q : Matrix (Fin n) (Fin n) ℝ) (x : M) (μ : Fin n → ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q B = Matrix.diagonal μ → (∀ j, 0 < μ j) →
    ∀ η : Fin n → Fin n → ℝ, (∀ a b, η a b = η b a) →
      (∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (d2A B x) i j r s * η i j * η r s) +
        2 * (∑ i, ∑ j, rotMat Q (dA B x) i i * (η i j) ^ 2 / μ j) ≥
      ∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (Phi B x) i j r s * η i j * η r s

/-- Coordinate formulation with estimates and the differentiated equation as inputs.
For Theorem 1.6, `SmoothCRT` proves both facts for the tensor in the equation
and applies the core theorem directly. -/
structure PointwiseCurvatureFn {M : Type*} [TopologicalSpace M] {n : ℕ}
    (RM : RiemannianManifold M n) (Γ : CurvatureCone n)
    extends PointwiseCurvatureCore RM Γ where
  /-- Local uniform bounds and ellipticity along a continuous `Γ`-admissible tensor `α`. -/
  local_bounds : ∀ (α : SmoothSymTensor RM),
    (∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier) →
    ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, dA (α.val x) x i j * v i * v j) ∧
          (∀ i j, |dA (α.val x) x i j| ≤ LamF) ∧
          (∀ i j r s, |d2A (α.val x) x i j r s| ≤ Mbound) ∧
          (∀ i j r s, |Phi (α.val x) x i j r s| ≤ Mbound) ∧
          (∀ k i j, |dxdA (α.val x) x k i j| ≤ Mbound) ∧
          (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
          (∀ a b c, |α.deriv1 x a b c| ≤ Mbound)
  /-- Second covariant derivative of the PDE `F(α, x) = 0` in any orthonormal frame `Q`
  (Bryan–Ivaki–Scheuer Eq. (3.11)):
  `0 = F^{ij,rs} α_{ij;k} α_{rs;k} + 2 D_{x^k} F^{ij} α_{ij;k} + F^{ij} α_{ij;kk} + D^2_{x^k x^k} F`. -/
  pde_deriv2 : ∀ (α : SmoothSymTensor RM), (∀ x, val (α.val x) x = 0) →
    ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
      (∑ i, ∑ j, ∑ r, ∑ s,
          rotTensor4 Q (d2A (α.val x) x) i j r s *
            rotTensor3 Q (α.deriv1 x) i j k * rotTensor3 Q (α.deriv1 x) r s k) +
      2 * (∑ i, ∑ j, rotTensor3 Q (dxdA (α.val x) x) k i j * rotTensor3 Q (α.deriv1 x) i j k) +
      (∑ i, ∑ j, rotMat Q (dA (α.val x) x) i j * rotTensor4 Q (α.deriv2 x) i j k k) +
      rotMat Q (Matrix.of (d2x (α.val x) x)) k k = 0

/-- Curvature-adjusted modulus of `Φ`-inverse concavity `ω_F(α)(η, e_k)` evaluated in an
orthonormal frame `Q` at `x` for a `PointwiseCurvatureCore`. -/
def omegaFCore {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureCore RM Γ)
    (A Q : Matrix (Fin n) (Fin n) ℝ) (x : M)
    (η : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.Phi A x) i j r s * η i j * η r s) +
  rotMat Q (Matrix.of (F.d2x A x)) k k +
  2 * (∑ i, ∑ j, rotTensor3 Q (F.dxdA A x) k i j * η i j) +
  ∑ i, ∑ j, ∑ p, rotMat Q (F.dA A x) i j * rotMat Q A p i * rotTensor4 Q (RM.Rm x) p k j k

/-- Curvature-adjusted modulus of `Φ`-inverse concavity `ω_F(α)(η, e_k)` evaluated in an
orthonormal frame `Q` at `x` (Bryan–Ivaki–Scheuer Definition 1.4(ii), Eq. (1.12)–(1.13)):
`ω_F(α)(η, e_k) = Φ^{ij,rs} η_{ij} η_{rs} + D^2_{x^k x^k} F + 2 D_{x^k} F^{ij} η_{ij} + ∑_{i,j,p} F^{ij} α_{pi} R_{pkjk}`. -/
def omegaF {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureFn RM Γ)
    (A Q : Matrix (Fin n) (Fin n) ℝ) (x : M)
    (η : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  omegaFCore F.toPointwiseCurvatureCore A Q x η k

/-- Helper: Young's inequality in the exact form of Eq. (3.24):
for `a > 0`, `ξ > 0`, `C ≥ 0`, `t : ℝ`:
`C * |t| ≤ a * t^2 / ξ + (C^2 / (4 * a)) * ξ`. -/
theorem young_viscosity {a ξ C t : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    C * |t| ≤ a * t ^ 2 / ξ + (C ^ 2 / (4 * a)) * ξ := by
  have hsq : 0 ≤ (2 * a * |t| - C * ξ) ^ 2 := sq_nonneg _
  have hden : 0 < 4 * a * ξ := by positivity
  have h1 : 4 * a * C * |t| * ξ ≤ 4 * a ^ 2 * t ^ 2 + C ^ 2 * ξ ^ 2 := by
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [hsq, habs]
  have h2 : C * |t| = (4 * a * C * |t| * ξ) / (4 * a * ξ) := by
    field_simp [ne_of_gt ha, ne_of_gt hξ]
  have h3 : a * t ^ 2 / ξ + (C ^ 2 / (4 * a)) * ξ = (4 * a ^ 2 * t ^ 2 + C ^ 2 * ξ ^ 2) / (4 * a * ξ) := by
    field_simp [ne_of_gt ha, ne_of_gt hξ]
  rw [h2, h3]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hden)

/-- Helper: orthogonal frame bound `|Q p a| ≤ 1` when `Qᵀ * Q = 1`. -/
theorem abs_entry_le_one_of_orth {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (p a : Fin n) : |Q p a| ≤ 1 := by
  have hcol : ∑ r : Fin n, (Q r a) ^ 2 = 1 := by
    have h := congrFun (congrFun hQ a) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [sq] using h
  have hterm : (Q p a) ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (fun r _ => sq_nonneg (Q r a)) (Finset.mem_univ p)
  have h1 : |Q p a| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hterm
  nlinarith [abs_nonneg (Q p a)]

set_option linter.unusedVariables.analyzeTactics true in
/-- Entry bound on a rotated `(0,3)` tensor: if `|T p q r| ≤ M` and `Q` is orthogonal,
then `|rotTensor3 Q T a b c| ≤ n^3 * M`. -/
theorem abs_rotTensor3_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {T : Fin n → Fin n → Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ p q r, |T p q r| ≤ M) (a b c : Fin n) :
    |rotTensor3 Q T a b c| ≤ (n : ℝ) ^ 3 * M := by
  clear hM
  unfold rotTensor3
  calc
    |∑ p, ∑ q, ∑ r, Q p a * Q q b * Q r c * T p q r|
        ≤ ∑ p, ∑ q, ∑ r, |Q p a * Q q b * Q r c * T p q r| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, ∑ _r : Fin n, M := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := abs_entry_le_one_of_orth hQ p a
          have h2 := abs_entry_le_one_of_orth hQ q b
          have h3 := abs_entry_le_one_of_orth hQ r c
          have h4 := hT p q r
          have h12 : |Q p a| * |Q q b| ≤ 1 := by nlinarith [abs_nonneg (Q p a), abs_nonneg (Q q b)]
          have h123 : |Q p a| * |Q q b| * |Q r c| ≤ 1 := by
            nlinarith [abs_nonneg (Q p a), abs_nonneg (Q q b), abs_nonneg (Q r c)]
          nlinarith [abs_nonneg (T p q r)]
    _ = (n : ℝ) ^ 3 * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option linter.unusedVariables.analyzeTactics true in
/-- Entry bound on a rotated `(0,4)` tensor: if `|T p q r s| ≤ M` and `Q` is orthogonal,
then `|rotTensor4 Q T a b c d| ≤ n^4 * M`. -/
theorem abs_rotTensor4_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {T : Fin n → Fin n → Fin n → Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ p q r s, |T p q r s| ≤ M) (a b c d : Fin n) :
    |rotTensor4 Q T a b c d| ≤ (n : ℝ) ^ 4 * M := by
  clear hM
  unfold rotTensor4
  calc
    |∑ p, ∑ q, ∑ r, ∑ s, Q p a * Q q b * Q r c * Q s d * T p q r s|
        ≤ ∑ p, ∑ q, ∑ r, ∑ s, |Q p a * Q q b * Q r c * Q s d * T p q r s| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, ∑ _r : Fin n, ∑ _s : Fin n, M := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have h1 := abs_entry_le_one_of_orth hQ p a
          have h2 := abs_entry_le_one_of_orth hQ q b
          have h3 := abs_entry_le_one_of_orth hQ r c
          have h4 := abs_entry_le_one_of_orth hQ s d
          have h5 := hT p q r s
          have h12 : |Q p a| * |Q q b| ≤ 1 := by nlinarith [abs_nonneg (Q p a), abs_nonneg (Q q b)]
          have h123 : |Q p a| * |Q q b| * |Q r c| ≤ 1 := by
            nlinarith [abs_nonneg (Q p a), abs_nonneg (Q q b), abs_nonneg (Q r c)]
          have h1234 : |Q p a| * |Q q b| * |Q r c| * |Q s d| ≤ 1 := by
            nlinarith [abs_nonneg (Q p a), abs_nonneg (Q q b), abs_nonneg (Q r c), abs_nonneg (Q s d)]
          nlinarith [abs_nonneg (T p q r s)]
    _ = (n : ℝ) ^ 4 * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option linter.unusedVariables.analyzeTactics true in
/-- Diagonal elliptic bounds in any orthogonal frame `Q`:
if `lamF * ∑ v_i^2 ≤ ∑ A_{ij} v_i v_j` and `|A_{ij}| ≤ LamF`, then `lamF ≤ (rotMat Q A) i i ≤ n^2 * LamF`. -/
theorem rotMat_diag_bounds {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) {lamF LamF : ℝ} (hLamF : 0 ≤ LamF)
    (hell : ∀ v : Fin n → ℝ, lamF * (∑ p, (v p) ^ 2) ≤ ∑ p, ∑ q, A p q * v p * v q)
    (hbnd : ∀ p q, |A p q| ≤ LamF) (i : Fin n) :
    lamF ≤ rotMat Q A i i ∧ rotMat Q A i i ≤ (n : ℝ) ^ 2 * LamF := by
  clear hLamF
  rw [rotMat_apply]
  constructor
  · have hcol : ∑ p : Fin n, (Q p i) ^ 2 = 1 := by
      have h := congrFun (congrFun hQ i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simpa [sq] using h
    have h1 := hell (fun p => Q p i)
    rw [hcol, mul_one] at h1
    have heq : ∑ p, ∑ q, Q p i * Q q i * A p q = ∑ p, ∑ q, A p q * Q p i * Q q i :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    linarith
  · calc
      ∑ p, ∑ q, Q p i * Q q i * A p q
          ≤ ∑ _p : Fin n, ∑ _q : Fin n, LamF := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            have h1 : Q p i * Q q i * A p q ≤ |Q p i * Q q i * A p q| := le_abs_self _
            rw [abs_mul, abs_mul] at h1
            have hp := abs_entry_le_one_of_orth hQ p i
            have hq := abs_entry_le_one_of_orth hQ q i
            have ha := hbnd p q
            have hpq : |Q p i| * |Q q i| ≤ 1 := by nlinarith [abs_nonneg (Q p i), abs_nonneg (Q q i)]
            nlinarith [abs_nonneg (A p q)]
      _ = (n : ℝ) ^ 2 * LamF := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Trace contraction identity for orthogonal frame `Q`:
`∑ i j, A i j * H i j = ∑ i j, rotMat Q A i j * rotMat Q H i j`. -/
theorem sum_mul_rotMat {n : ℕ} {Q A H : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1) :
    ∑ i : Fin n, ∑ j : Fin n, rotMat Q A i j * rotMat Q H i j =
      ∑ p : Fin n, ∑ q : Fin n, A p q * H p q := by
  have hQdot : ∀ u v : Fin n, ∑ i : Fin n, Q u i * Q v i = if u = v then 1 else 0 := fun u v => by
    have h1 : ∑ i : Fin n, Q u i * Q v i = (Q * Qᵀ) u v := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hQ', Matrix.one_apply]
  simp_rw [rotMat_apply]
  calc
    ∑ i, ∑ j, (∑ p, ∑ q, Q p i * Q q j * A p q) * (∑ r, ∑ s, Q r i * Q s j * H r s)
        = ∑ p, ∑ q, ∑ r, ∑ s, (∑ i, Q p i * Q r i) * (∑ j, Q q j * Q s j) * (A p q * H r s) := by
          have h1 : ∀ i j,
              (∑ p, ∑ q, Q p i * Q q j * A p q) * (∑ r, ∑ s, Q r i * Q s j * H r s) =
              ∑ p, ∑ q, ∑ r, ∑ s, (Q p i * Q r i) * (Q q j * Q s j) * (A p q * H r s) := by
            intro i j
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          simp_rw [h1]
          -- Pull `p, q, r, s` outside `i, j`.
          have pull_j : ∀ i,
              (∑ j, ∑ p, ∑ q, ∑ r, ∑ s, (Q p i * Q r i) * (Q q j * Q s j) * (A p q * H r s)) =
              ∑ p, ∑ q, ∑ r, ∑ s, ∑ j, (Q p i * Q r i) * (Q q j * Q s j) * (A p q * H r s) := by
            intro i
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          simp_rw [pull_j]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ p, ∑ q, A p q * H p q := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [hQdot]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro s _ hs; simp [hs.symm]
            · intro h; exact (h (Finset.mem_univ q)).elim
          · intro r _ hr; simp [hr.symm]
          · intro h; exact (h (Finset.mem_univ p)).elim

/-- Fast helper: finite sum of functions continuous at `0` is continuous at `0` (avoids `fun_prop` overhead). -/
private theorem continuousAt_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) 0) :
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

/-- Limit form of `Φ`-inverse concavity on `A + ε I` as `ε → 0⁺` for a symmetric matrix `η`
supported on indices `j ≥ Dm` where `lam j > 0`. -/
private theorem phi_inverse_concave_limit {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureCore RM Γ)
    (A Q : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hadm : sortedEig hA ∈ Γ.carrier)
    (x : M) (lam : Fin n → ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hdiag : rotMat Q A = Matrix.diagonal lam)
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (Dm : ℕ) (hlam_pos_ge : ∀ j : Fin n, Dm ≤ j.val → 0 < lam j)
    (η : Fin n → Fin n → ℝ) (hη_sym : ∀ a b, η a b = η b a)
    (hη_zero_lt : ∀ i j : Fin n, j.val < Dm → η i j = 0) :
    -(∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.d2A A x) i j r s * η i j * η r s) -
      2 * (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, rotMat Q (F.dA A x) i i * (η i j) ^ 2 / lam j) ≤
    -(∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.Phi A x) i j r s * η i j * η r s) := by
  let lhs_eps : ℝ → ℝ := fun ε =>
    (∑ i, ∑ j, ∑ r, ∑ s,
        rotTensor4 Q (F.d2A (A + ε • 1) x) i j r s * η i j * η r s) +
    2 * (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
          ∑ i : Fin n, rotMat Q (F.dA (A + ε • 1) x) i i * (η i j) ^ 2 / (lam j + ε))
  let rhs_eps : ℝ → ℝ := fun ε =>
    ∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.Phi (A + ε • 1) x) i j r s * η i j * η r s
  have hineq_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), rhs_eps ε ≤ lhs_eps ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdiag_eps : rotMat Q (A + ε • 1) = Matrix.diagonal (fun j => lam j + ε) := by
      simp only [rotMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hQ]
      change rotMat Q A + ε • (1 : Matrix (Fin n) (Fin n) ℝ) = _
      rw [hdiag]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
        Matrix.one_apply]
      split_ifs <;> ring
    have hpos_eps : ∀ j : Fin n, 0 < lam j + ε := fun j => by linarith [hlam_nn j]
    have hphi := F.phi_inverse_concave (A + ε • 1) Q x (fun j => lam j + ε)
      hQ hQ' hdiag_eps hpos_eps η hη_sym
    have hsum_drop :
        ∑ i : Fin n, ∑ j : Fin n, rotMat Q (F.dA (A + ε • 1) x) i i * (η i j) ^ 2 / (lam j + ε) =
        ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
          ∑ i : Fin n, rotMat Q (F.dA (A + ε • 1) x) i i * (η i j) ^ 2 / (lam j + ε) := by
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hη_zero_lt i j hj]
      simp
    rw [hsum_drop] at hphi
    exact hphi
  have hrot_dA_cont : ∀ i : Fin n,
      ContinuousAt (fun ε : ℝ => rotMat Q (F.dA (A + ε • 1) x) i i) 0 := fun i => by
    have heq : (fun ε : ℝ => rotMat Q (F.dA (A + ε • 1) x) i i) =
        fun ε : ℝ => ∑ p, ∑ q, Q p i * Q q i * F.dA (A + ε • 1) x p q :=
      funext fun ε => rotMat_apply Q _ i i
    rw [heq]
    exact continuousAt_finset_sum_zero _ _ fun p _ =>
      continuousAt_finset_sum_zero _ _ fun q _ =>
        continuousAt_const.mul (F.dA_cont_eps A hA hadm x p q)
  have hrot_d2A_cont : ∀ i j r s : Fin n,
      ContinuousAt (fun ε : ℝ => rotTensor4 Q (F.d2A (A + ε • 1) x) i j r s) 0 := fun i j r s =>
    continuousAt_finset_sum_zero _ _ fun p _ =>
      continuousAt_finset_sum_zero _ _ fun q _ =>
        continuousAt_finset_sum_zero _ _ fun u _ =>
          continuousAt_finset_sum_zero _ _ fun v _ =>
            continuousAt_const.mul (F.d2A_cont_eps A hA hadm x p q u v)
  have hrot_Phi_cont : ∀ i j r s : Fin n,
      ContinuousAt (fun ε : ℝ => rotTensor4 Q (F.Phi (A + ε • 1) x) i j r s) 0 := fun i j r s =>
    continuousAt_finset_sum_zero _ _ fun p _ =>
      continuousAt_finset_sum_zero _ _ fun q _ =>
        continuousAt_finset_sum_zero _ _ fun u _ =>
          continuousAt_finset_sum_zero _ _ fun v _ =>
            continuousAt_const.mul (F.Phi_cont_eps A hA hadm x p q u v)
  have hlhs_cont : ContinuousAt lhs_eps 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => ∑ i, ∑ j, ∑ r, ∑ s,
        rotTensor4 Q (F.d2A (A + ε • 1) x) i j r s * η i j * η r s) 0 :=
      continuousAt_finset_sum_zero _ _ fun i _ =>
        continuousAt_finset_sum_zero _ _ fun j _ =>
          continuousAt_finset_sum_zero _ _ fun r _ =>
            continuousAt_finset_sum_zero _ _ fun s _ =>
              ((hrot_d2A_cont i j r s).mul continuousAt_const).mul continuousAt_const
    have h2 : ContinuousAt (fun ε : ℝ =>
        2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
          ∑ i : Fin n, rotMat Q (F.dA (A + ε • 1) x) i i * (η i j) ^ 2 / (lam j + ε)) 0 := by
      refine continuousAt_const.mul ?_
      refine continuousAt_finset_sum_zero (Finset.univ.filter (fun r : Fin n => Dm ≤ r.val))
        (fun j ε => ∑ i : Fin n, rotMat Q (F.dA (A + ε • 1) x) i i * (η i j) ^ 2 / (lam j + ε)) ?_
      intro j hj
      refine continuousAt_finset_sum_zero Finset.univ
        (fun i ε => rotMat Q (F.dA (A + ε • 1) x) i i * (η i j) ^ 2 / (lam j + ε)) ?_
      intro i _
      have hden_ne : lam j + (0 : ℝ) ≠ 0 :=
        ne_of_gt (by linarith [hlam_pos_ge j (Finset.mem_filter.mp hj).2])
      exact ((hrot_dA_cont i).mul continuousAt_const).div
        (continuousAt_const.add continuousAt_id) hden_ne
    exact h1.add h2
  have hrhs_cont : ContinuousAt rhs_eps 0 :=
    continuousAt_finset_sum_zero _ _ fun i _ =>
      continuousAt_finset_sum_zero _ _ fun j _ =>
        continuousAt_finset_sum_zero _ _ fun r _ =>
          continuousAt_finset_sum_zero _ _ fun s _ =>
            ((hrot_Phi_cont i j r s).mul continuousAt_const).mul continuousAt_const
  have hlim := le_of_tendsto_of_tendsto
    (hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds) hineq_eps
  have hlhs0 : lhs_eps 0 =
      (∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.d2A A x) i j r s * η i j * η r s) +
      2 * (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, rotMat Q (F.dA A x) i i * (η i j) ^ 2 / lam j) := by
    simp [lhs_eps]
  have hrhs0 : rhs_eps 0 =
      ∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.Phi A x) i j r s * η i j * η r s := by
    simp [rhs_eps]
  rw [hlhs0, hrhs0] at hlim
  linarith

/-- Add the inequalities for all the subtraces on pp. 16–18. The q-th
inequality contributes q copies of the error bound and a quadratic term.
For q = m the quadratic term has already been included in the bound. -/
private lemma sum_subtrace_estimates {m : ℕ} (hm : 1 ≤ m) {L E : ℝ} (hE : 0 ≤ E)
    (loss : ℕ → ℝ) (hlast : L ≤ (m : ℝ) * E)
    (hearlier : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ (q : ℝ) * E - loss q) :
    L ≤ (m : ℝ)^2 * E - ∑ q ∈ Finset.Ico 1 m, loss q := by
  have hsum : 0 ≤ ∑ q ∈ Finset.Ico 1 m, ((q : ℝ) * E - loss q) :=
    Finset.sum_nonneg fun q hq =>
      hearlier q (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2
  rw [Finset.sum_sub_distrib] at hsum
  have hbound : ∑ q ∈ Finset.Ico 1 m, (q : ℝ) * E ≤ ((m : ℝ) - 1) * ((m : ℝ) * E) := by
    calc
      _ ≤ ∑ _q ∈ Finset.Ico 1 m, (m : ℝ) * E := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ hE
        exact_mod_cast (Finset.mem_Ico.mp hq).2.le
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hm, Nat.cast_one]
  linarith only [hsum,hbound,hlast]

set_option maxHeartbeats 1400000 in
/-- **Core Bryan–Ivaki–Scheuer Theorem 3.4 (`viscosity`)** taking a `PointwiseCurvatureCore`
together with local bounds and the 2nd PDE derivative specifically for the solution tensor `α`. -/
theorem theorem_3_4_viscosity_inequality_core {M : Type*} [TopologicalSpace M] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureCore RM Γ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hlocal_bnds : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, F.dA (α.val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA (α.val x) x i j| ≤ LamF) ∧
          (∀ i j r s, |F.d2A (α.val x) x i j r s| ≤ Mbound) ∧
          (∀ i j r s, |F.Phi (α.val x) x i j r s| ≤ Mbound) ∧
          (∀ k i j, |F.dxdA (α.val x) x k i j| ≤ Mbound) ∧
          (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
          (∀ a b c, |α.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
      (∑ i, ∑ j, ∑ r, ∑ s,
          rotTensor4 Q (F.d2A (α.val x) x) i j r s *
            rotTensor3 Q (α.deriv1 x) i j k * rotTensor3 Q (α.deriv1 x) r s k) +
      2 * (∑ i, ∑ j, rotTensor3 Q (F.dxdA (α.val x) x) k i j * rotTensor3 Q (α.deriv1 x) i j k) +
      (∑ i, ∑ j, rotMat Q (F.dA (α.val x) x) i j * rotTensor4 Q (α.deriv2 x) i j k k) +
      rotMat Q (Matrix.of (F.d2x (α.val x) x)) k k = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (α.val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaFCore F (α.val x) Q x (fun a b => rotTensor3 Q (α.deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) k k a) ^ 2)))
    (hker : ∀ x, m - 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x)))) :
    ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF c : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ c ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, F.dA (α.val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA (α.val x) x i j| ≤ LamF) ∧
          ∀ ξ : M → ℝ, IsManifoldLowerSupportAt RM (fun z => subtrace m (α.val z)) ξ x →
            ∑ i : Fin n, ∑ j : Fin n, F.dA (α.val x) x i j * RM.hess ξ x i j ≤
              c * (ξ x + Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2)) := by
  intro x₀
  obtain ⟨U₁, hU₁_open, hx₀U₁, lamF, LamF, Mb, hlamF_pos, hLamF_nn, hMb_nn, hU₁_bnds⟩ :=
    hlocal_bnds x₀
  obtain ⟨U₂, hU₂_open, hx₀U₂, cω, hcω_nn, hU₂_omega⟩ := homega x₀
  let U := U₁ ∩ U₂
  -- Explicit uniform constant `c` valid across all `x ∈ U` (independent of `x` and `ξ`!).
  let Fmax : ℝ := (n : ℝ) ^ 2 * LamF
  let M4 : ℝ := (n : ℝ) ^ 4 * Mb
  let M3 : ℝ := (n : ℝ) ^ 3 * Mb
  let C_diff : ℝ := (m : ℝ) ^ 2 * (8 * (n : ℝ) ^ 2 * M4 * M3 + cω)
  let C_xi : ℝ := (m : ℝ) ^ 2 * ((n : ℝ) * Fmax * M4 + cω) +
      (n : ℝ) ^ 3 * ((2 * C_diff) ^ 2 / (8 * lamF))
  let C_grad : ℝ := C_diff * (n : ℝ) ^ 3
  let c : ℝ := max C_xi C_grad
  have hFmax_nn : 0 ≤ Fmax := by positivity
  have hM4_nn : 0 ≤ M4 := by positivity
  have hM3_nn : 0 ≤ M3 := by positivity
  have hCdiff_nn : 0 ≤ C_diff := by positivity
  have hCxi_nn : 0 ≤ C_xi := by positivity
  have hCgrad_nn : 0 ≤ C_grad := by positivity
  have hc_nn : 0 ≤ c := le_trans hCxi_nn (le_max_left _ _)
  refine ⟨U, hU₁_open.inter hU₂_open, ⟨hx₀U₁, hx₀U₂⟩, lamF, LamF, c, hlamF_pos, hLamF_nn, hc_nn, ?_⟩
  intro x ⟨hxU₁, hxU₂⟩
  obtain ⟨hF_ell, hF_bnd, hF2_bnd, hPhi_bnd, hFxdA_bnd, hRm_bnd, hα1_bnd⟩ := hU₁_bnds x hxU₁
  refine ⟨hF_ell, hF_bnd, ?_⟩
  intro ξ hξ
  -- Choose the canonical sorted orthonormal eigenbasis `Q` of `α.val x`.
  let Q : Matrix (Fin n) (Fin n) ℝ := sortedEigenMat (α.val_symm x)
  have hQ : Qᵀ * Q = 1 := sortedEigenMat_transpose_mul (α.val_symm x)
  have hQ' : Q * Qᵀ = 1 := sortedEigenMat_mul_transpose (α.val_symm x)
  let lam : Fin n → ℝ := sortedEig (α.val_symm x)
  have hlam_mono : Monotone lam := sortedEig_mono (α.val_symm x)
  have hdiag : rotMat Q (α.val x) = Matrix.diagonal lam := rotMat_sortedEigenMat (α.val_symm x)
  have hA0 : (rotMat Q (α.val x)).IsHermitian := rotMat_isHermitian Q (α.val_symm x)
  have hsort_eq : sortedEig hA0 = lam := by
    have hD : (Matrix.diagonal lam).IsHermitian := by rwa [← hdiag]
    have h1 := sortedEig_diagonal hlam_mono hD
    exact (sortedEig_congr hA0 hD hdiag).trans h1
  -- All eigenvalues are non-negative, and `λ_0 = ... = λ_{m-2} = 0`.
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i => posSemidef_sortedEig_nonneg (hpsd x) i
  have hlam_zero_lt : ∀ i : Fin n, i.val < m - 1 → lam i = 0 := by
    intro i hi
    have hsub0 : subtrace (m - 1) (α.val x) = 0 :=
      (posSemidef_subtrace_eq_zero_iff_le_finrank_ker (hpsd x) (by omega)).mpr (hker x)
    exact (posSemidef_subtrace_eq_zero_iff (hpsd x) (m - 1)).mp hsub0 i hi
  -- Hence `ξ x = G_m(α(x)) = λ_{m-1} ≥ 0`.
  have hξ_val : ξ x = lam ⟨m - 1, by omega⟩ := by
    rw [hξ.2.2]
    dsimp only
    rw [subtrace_eq_sum (α.val_symm x)]
    have hsplit : Finset.univ.filter (fun j : Fin n => j.val < m) =
        insert ⟨m - 1, by omega⟩ (Finset.univ.filter (fun j : Fin n => j.val < m - 1)) := by
      ext j; simp [Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ j ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1), lam j = 0 :=
      Finset.sum_eq_zero fun j hj => hlam_zero_lt j (Finset.mem_filter.mp hj).2
    simp [lam, hrest]
  have hξ_nn : 0 ≤ ξ x := by rw [hξ_val]; exact hlam_nn _
  -- Shorthand notation in frame `Q` at `x`.
  let F1 : Matrix (Fin n) (Fin n) ℝ := rotMat Q (F.dA (α.val x) x)
  let F2 : Fin n → Fin n → Fin n → Fin n → ℝ := rotTensor4 Q (F.d2A (α.val x) x)
  let ΦQ : Fin n → Fin n → Fin n → Fin n → ℝ := rotTensor4 Q (F.Phi (α.val x) x)
  let FxA : Fin n → Fin n → Fin n → ℝ := rotTensor3 Q (F.dxdA (α.val x) x)
  let Fxx : Fin n → ℝ := fun k => rotMat Q (Matrix.of (F.d2x (α.val x) x)) k k
  let RmQ : Fin n → Fin n → Fin n → Fin n → ℝ := rotTensor4 Q (RM.Rm x)
  let α1 : Fin n → Fin n → Fin n → ℝ := rotTensor3 Q (α.deriv1 x)
  let α2 : Fin n → Fin n → Fin n → Fin n → ℝ := rotTensor4 Q (α.deriv2 x)
  let gξ : Fin n → ℝ := rotVec Q (RM.grad ξ x)
  let Hξ : Matrix (Fin n) (Fin n) ℝ := rotMat Q (RM.hess ξ x)
  have hF1_diag : ∀ i j : Fin n, i ≠ j → F1 i j = 0 :=
    F.dA_diag_in_eigenframe (α.val x) Q x lam hQ hQ' hdiag
  have hF1_bnds : ∀ i : Fin n, lamF ≤ F1 i i ∧ F1 i i ≤ Fmax := fun i =>
    rotMat_diag_bounds hQ hLamF_nn hF_ell hF_bnd i
  have hF1_pos : ∀ i : Fin n, 0 < F1 i i := fun i => lt_of_lt_of_le hlamF_pos (hF1_bnds i).1
  -- Total symmetry of `α1` in frame `Q` (Codazzi!).
  have hα1_sym12 : ∀ a b c, α1 a b c = α1 b a c :=
    rotTensor3_symm12 Q (α.deriv1 x) (α.deriv1_symm12 x)
  have hα1_sym23 : ∀ a b c, α1 a b c = α1 a c b :=
    rotTensor3_symm23 Q (α.deriv1 x) (hcod.deriv1_symm23 x)
  have hα1_sym13 : ∀ a b c, α1 a b c = α1 c b a := fun a b c => by
    rw [hα1_sym12 a b c, hα1_sym23 b a c, hα1_sym12 b c a]
  -- Entry bounds in frame `Q`.
  have hF2_M4 : ∀ i j r s, |F2 i j r s| ≤ M4 := abs_rotTensor4_le hQ hMb_nn hF2_bnd
  have hPhi_M4 : ∀ i j r s, |ΦQ i j r s| ≤ M4 := abs_rotTensor4_le hQ hMb_nn hPhi_bnd
  have hRm_M4 : ∀ i j r s, |RmQ i j r s| ≤ M4 := abs_rotTensor4_le hQ hMb_nn hRm_bnd
  have hFxA_M3 : ∀ k i j, |FxA k i j| ≤ M3 := abs_rotTensor3_le hQ hMb_nn hFxdA_bnd
  have hα1_M3 : ∀ a b c, |α1 a b c| ≤ M3 := abs_rotTensor3_le hQ hMb_nn hα1_bnd
  -- Rewrite LHS `∑ i j, F.dA * RM.hess ξ` as `∑ i, F1 i i * Hξ i i`.
  have hLHS_eq : ∑ i : Fin n, ∑ j : Fin n, F.dA (α.val x) x i j * RM.hess ξ x i j =
      ∑ i : Fin n, F1 i i * Hξ i i := by
    rw [← sum_mul_rotMat hQ']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      change F1 i j * Hξ i j = 0
      rw [hF1_diag i j hji.symm, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  -- Rewrite gradient norm using orthogonal invariance `rotVec_norm_sq`.
  have hgrad_norm_eq : Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2) =
      Real.sqrt (∑ i : Fin n, (gξ i) ^ 2) := by
    congr 1; exact (rotVec_norm_sq hQ' (RM.grad ξ x)).symm
  rw [hLHS_eq, hgrad_norm_eq]
  -- Multiplicity cutoffs `Dq` for `1 ≤ q ≤ m`.
  let Dm : ℕ := multCutoff hA0 m hm1 hmn
  have hDm_ge : m ≤ Dm := le_multCutoff hA0 hm1 hmn
  -- Step 1: Collect Lemma 3.2 inequalities for `q = m` (support `ξ`) and `1 ≤ q ≤ m - 1` (support `0`).
  have hlem_m : ∀ i : Fin n,
      Hξ i i ≤
        (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), α2 k k i i) -
        2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
          ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            (α1 k j i) ^ 2 / (lam j - lam k) := fun i =>
    (lemma_3_2_subtrace_viscosity hm1 hmn α x Q hQ hQ' lam hlam_mono hdiag hξ i).2
  have hlem_q : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqm : q < m) (i : Fin n),
      let Dq := multCutoff hA0 q hq1 (by omega)
      0 ≤ (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q), α2 k k i i) -
        2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
          ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dq ≤ r.val),
            (α1 k j i) ^ 2 / (lam j - lam k) := by
    intro q hq1 hqm i Dq
    have hzero_supp : IsManifoldLowerSupportAt RM (fun z => subtrace q (α.val z)) (fun _ => 0) x := by
      refine ⟨RM.isSmoothFun_zero x, Filter.Eventually.of_forall fun z => posSemidef_subtrace_nonneg (hpsd z) q, ?_⟩
      have hsub0 : subtrace q (α.val x) = 0 :=
        (posSemidef_subtrace_eq_zero_iff_le_finrank_ker (hpsd x) (by omega)).mpr
          (le_trans (by omega) (hker x))
      exact hsub0.symm
    have h2 := (lemma_3_2_subtrace_viscosity hq1 (by omega) α x Q hQ hQ' lam hlam_mono hdiag hzero_supp i).2
    have hhess0 : rotMat Q (RM.hess (fun _ => 0) x) i i = 0 := by
      rw [rotMat_apply]; simp [RM.hess_zero]
    simpa [hhess0, Dq, α1, α2] using h2
  -- Key per-`k` (`k < m`) bound using Codazzi commutation + PDE differentiation + `Φ`-inverse concavity!
  let S_bad : ℝ := ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
      ∑ c ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b c a|
  have hS_bad_nn : 0 ≤ S_bad :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hper_k : ∀ k : Fin n, k.val < m →
      (∑ i : Fin n, F1 i i * α2 k k i i) -
        2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
          ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) ≤
      ((n : ℝ) * Fmax * M4 + cω) * ξ x +
        (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad := by
    intro k hk
    -- 1. Commute `α2 k k i i` using `codazzi_commute_rot`:
    --    `α2 k k i i = α2 i i k k - RmQ i k i k * lam i - RmQ k i i k * lam k`.
    have hcomm : ∀ i : Fin n,
        α2 k k i i = α2 i i k k - RmQ i k i k * lam i - RmQ k i i k * lam k := by
      intro i
      have hc := codazzi_commute_rot hcod x hQ' i i k k
      have hsum1 : ∑ p : Fin n, RmQ p k i k * rotMat Q (α.val x) p i = RmQ i k i k * lam i := by
        rw [hdiag]
        rw [Finset.sum_eq_single i]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hsum2 : ∑ p : Fin n, RmQ p i i k * rotMat Q (α.val x) p k = RmQ k i i k * lam k := by
        rw [hdiag]
        rw [Finset.sum_eq_single k]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ k)).elim
      change α2 i i k k = α2 k k i i + (∑ p, RmQ p k i k * rotMat Q (α.val x) p i) +
        (∑ p, RmQ p i i k * rotMat Q (α.val x) p k) at hc
      rw [hsum1, hsum2] at hc
      linarith
    -- 2. Substitute PDE second derivative (Eq. 3.11) for `∑ i, F1 i i * α2 i i k k`:
    have hpde_k : ∑ i : Fin n, F1 i i * α2 i i k k =
        -(∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * α1 i j k * α1 r s k) -
        2 * (∑ i, ∑ j, FxA k i j * α1 i j k) - Fxx k := by
      have h := hpde_d2 x Q hQ hQ' k
      have hdiag_F : ∑ i, ∑ j, F1 i j * α2 i j k k = ∑ i, F1 i i * α2 i i k k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · intro j _ hj; rw [hF1_diag i j hj.symm, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      change (∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * α1 i j k * α1 r s k) +
        2 * (∑ i, ∑ j, FxA k i j * α1 i j k) +
        (∑ i, ∑ j, F1 i j * α2 i j k k) + Fxx k = 0 at h
      rw [hdiag_F] at h
      linarith
    -- 3. Bound `- ∑ i, F1 i i * RmQ k i i k * lam k ≤ n * Fmax * M4 * ξ x`.
    have hlamk_le : lam k ≤ ξ x := by
      rw [hξ_val]
      exact hlam_mono (show k ≤ ⟨m - 1, by omega⟩ by change k.val ≤ m - 1; omega)
    have hcurv_k : -(∑ i : Fin n, F1 i i * (RmQ k i i k * lam k)) ≤ (n : ℝ) * Fmax * M4 * ξ x := by
      calc
        -(∑ i : Fin n, F1 i i * (RmQ k i i k * lam k))
            = ∑ i : Fin n, -(F1 i i * RmQ k i i k) * lam k := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ _i : Fin n, Fmax * M4 * ξ x := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : -(F1 i i * RmQ k i i k) ≤ Fmax * M4 := by
                have ha : |RmQ k i i k| ≤ M4 := hRm_M4 k i i k
                have hf1 : 0 ≤ F1 i i := le_of_lt (hF1_pos i)
                have hf2 : F1 i i ≤ Fmax := (hF1_bnds i).2
                have hneg : -RmQ k i i k ≤ M4 := by linarith [(abs_le.mp ha).1]
                have hmul1 : F1 i i * (-RmQ k i i k) ≤ F1 i i * M4 :=
                  mul_le_mul_of_nonneg_left hneg hf1
                have hmul2 : F1 i i * M4 ≤ Fmax * M4 := mul_le_mul_of_nonneg_right hf2 hM4_nn
                linarith
              have h2 : -(F1 i i * RmQ k i i k) * lam k ≤ (Fmax * M4) * lam k :=
                mul_le_mul_of_nonneg_right h1 (hlam_nn k)
              have h3 : (Fmax * M4) * lam k ≤ (Fmax * M4) * ξ x :=
                mul_le_mul_of_nonneg_left hlamk_le (by positivity)
              linarith
        _ = (n : ℝ) * Fmax * M4 * ξ x := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- 4. Define the truncated symmetric matrix `η` supported on `{i ≥ Dm, j ≥ Dm}`.
    let η : Fin n → Fin n → ℝ := fun i j =>
      if Dm ≤ i.val ∧ Dm ≤ j.val then α1 i j k else 0
    have hη_sym : ∀ a b, η a b = η b a := fun a b => by
      simp only [η]
      by_cases h1 : Dm ≤ a.val ∧ Dm ≤ b.val
      · simp [h1, hα1_sym12]
      · have h2 : ¬ (Dm ≤ b.val ∧ Dm ≤ a.val) := fun ⟨hb, ha⟩ => h1 ⟨ha, hb⟩
        simp [h1, h2]
    -- Helper: any single entry `|α1 b c a|` with `b < Dm, c < Dm` is `≤ S_bad`!
    have hα1_le_Sbad : ∀ a b c : Fin n, b.val < Dm → c.val < Dm → |α1 b c a| ≤ S_bad := by
      intro a b c hb hc
      have h1 : |α1 b c a| ≤ ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b c' a| :=
        Finset.single_le_sum (f := fun c' : Fin n => |α1 b c' a|) (fun _ _ => abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
      have h2 : ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b c' a| ≤
          ∑ b' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
            ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b' c' a| :=
        Finset.single_le_sum
          (f := fun b' : Fin n => ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b' c' a|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      have h3 : (∑ b' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
            ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b' c' a|) ≤ S_bad :=
        Finset.single_le_sum
          (f := fun a' : Fin n => ∑ b' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
            ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b' c' a'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)
      linarith
    -- Key sum bound: `∑ i j, |α1 i j k - η i j| ≤ 2 * S_bad`!
    have hdiff_sum : ∑ i : Fin n, ∑ j : Fin n, |α1 i j k - η i j| ≤ 2 * S_bad := by
      -- For every `(i, j)`, `|α1 i j k - η i j|` is `0` if `Dm ≤ i ∧ Dm ≤ j`, else `|α1 i j k|`.
      -- If `i < Dm`, by Codazzi `α1 i j k = α1 i k j` has BOTH `i < Dm` and `k < m ≤ Dm`!
      -- If `j < Dm`, by Codazzi `α1 i j k = α1 j k i` has BOTH `j < Dm` and `k < m ≤ Dm`!
      have hterm : ∀ i j : Fin n, |α1 i j k - η i j| ≤
          (if i.val < Dm then |α1 i k j| else 0) + (if j.val < Dm then |α1 j k i| else 0) := by
        intro i j
        by_cases h : Dm ≤ i.val ∧ Dm ≤ j.val
        · simp [η, h, not_lt.mpr h.1, not_lt.mpr h.2]
        · simp only [η, h, ↓reduceIte, sub_zero]
          by_cases hi : i.val < Dm
          · have heq : α1 i j k = α1 i k j := hα1_sym23 i j k
            rw [heq]
            have hnn : 0 ≤ if j.val < Dm then |α1 j k i| else 0 := by split_ifs <;> positivity
            simp only [hi, ↓reduceIte]; linarith
          · have hj : j.val < Dm := by omega
            have heq : α1 i j k = α1 j k i := by rw [hα1_sym12 i j k, hα1_sym23 j i k]
            rw [heq]
            simp only [hi, hj, ↓reduceIte, zero_add, le_refl]
      have hkDm : k.val < Dm := lt_of_lt_of_le hk hDm_ge
      have hsum1 : ∑ i : Fin n, ∑ j : Fin n, (if i.val < Dm then |α1 i k j| else 0) ≤ S_bad := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (f := fun c' : Fin n => |α1 i c' j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkDm⟩)
      have hsum2 : ∑ i : Fin n, ∑ j : Fin n, (if j.val < Dm then |α1 j k i| else 0) ≤ S_bad := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_le_sum fun j _ => ?_
        exact Finset.single_le_sum (f := fun c' : Fin n => |α1 j c' i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkDm⟩)
      calc
        ∑ i : Fin n, ∑ j : Fin n, |α1 i j k - η i j|
            ≤ ∑ i : Fin n, ∑ j : Fin n,
                ((if i.val < Dm then |α1 i k j| else 0) + (if j.val < Dm then |α1 j k i| else 0)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (∑ i, ∑ j, if i.val < Dm then |α1 i k j| else 0) +
            (∑ i, ∑ j, if j.val < Dm then |α1 j k i| else 0) := by
              simp_rw [Finset.sum_add_distrib]
        _ ≤ 2 * S_bad := by linarith
    -- Helper: for any 4-tensor `T` with `|T i j r s| ≤ M4`,
    -- `|∑ i j r s, T i j r s * (α1 i j k * α1 r s k - η i j * η r s)| ≤ 4 * n^2 * M4 * M3 * S_bad`!
    have h4tensor_diff : ∀ T : Fin n → Fin n → Fin n → Fin n → ℝ,
        (∀ i j r s, |T i j r s| ≤ M4) →
        |∑ i, ∑ j, ∑ r, ∑ s, T i j r s * (α1 i j k * α1 r s k - η i j * η r s)| ≤
          4 * (n : ℝ) ^ 2 * M4 * M3 * S_bad := by
      intro T hT
      have hη_M3 : ∀ a b, |η a b| ≤ M3 := fun a b => by
        simp only [η]; split_ifs
        · exact hα1_M3 a b k
        · simpa using hM3_nn
      have hstep : ∀ i j r s,
          |T i j r s * (α1 i j k * α1 r s k - η i j * η r s)| ≤
          M4 * M3 * (|α1 i j k - η i j| + |α1 r s k - η r s|) := by
        intro i j r s
        have hsplit : α1 i j k * α1 r s k - η i j * η r s =
            (α1 i j k - η i j) * α1 r s k + η i j * (α1 r s k - η r s) := by ring
        rw [hsplit, abs_mul]
        have htri : |(α1 i j k - η i j) * α1 r s k + η i j * (α1 r s k - η r s)| ≤
            |α1 i j k - η i j| * |α1 r s k| + |η i j| * |α1 r s k - η r s| := by
          simpa [abs_mul] using abs_add_le ((α1 i j k - η i j) * α1 r s k) (η i j * (α1 r s k - η r s))
        have h1 : |α1 i j k - η i j| * |α1 r s k| ≤ |α1 i j k - η i j| * M3 :=
          mul_le_mul_of_nonneg_left (hα1_M3 r s k) (abs_nonneg _)
        have h2 : |η i j| * |α1 r s k - η r s| ≤ M3 * |α1 r s k - η r s| :=
          mul_le_mul_of_nonneg_right (hη_M3 i j) (abs_nonneg _)
        have h3 : |(α1 i j k - η i j) * α1 r s k + η i j * (α1 r s k - η r s)| ≤
            M3 * (|α1 i j k - η i j| + |α1 r s k - η r s|) := by linarith
        calc
          |T i j r s| * |(α1 i j k - η i j) * α1 r s k + η i j * (α1 r s k - η r s)|
              ≤ M4 * (M3 * (|α1 i j k - η i j| + |α1 r s k - η r s|)) :=
                mul_le_mul (hT i j r s) h3 (abs_nonneg _) hM4_nn
          _ = M4 * M3 * (|α1 i j k - η i j| + |α1 r s k - η r s|) := by ring
      calc
        |∑ i, ∑ j, ∑ r, ∑ s, T i j r s * (α1 i j k * α1 r s k - η i j * η r s)|
            ≤ ∑ i, ∑ j, ∑ r, ∑ s, |T i j r s * (α1 i j k * α1 r s k - η i j * η r s)| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
              exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ∑ r, ∑ s, M4 * M3 * (|α1 i j k - η i j| + |α1 r s k - η r s|) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hstep i j r s
        _ = 2 * (n : ℝ) ^ 2 * M4 * M3 * (∑ i, ∑ j, |α1 i j k - η i j|) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hA : ∑ i : Fin n, ∑ j : Fin n, ∑ _r : Fin n, ∑ _s : Fin n, |α1 i j k - η i j| =
                  (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |α1 i j k - η i j| := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum]
                ring
              have hB : ∑ _i : Fin n, ∑ _j : Fin n, ∑ r : Fin n, ∑ s : Fin n, |α1 r s k - η r s| =
                  (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |α1 i j k - η i j| := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
              rw [hA, hB]; ring
        _ ≤ 2 * (n : ℝ) ^ 2 * M4 * M3 * (2 * S_bad) :=
              mul_le_mul_of_nonneg_left hdiff_sum (by positivity)
        _ = 4 * (n : ℝ) ^ 2 * M4 * M3 * S_bad := by ring
    -- 5. Apply `Φ`-inverse concavity on `α_ε = α + ε I` and take `ε → 0⁺`!
    have hphi_lim :
        -(∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * η i j * η r s) -
          2 * (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                ∑ i : Fin n, F1 i i * (η i j) ^ 2 / lam j) ≤
        -(∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * η i j * η r s) :=
      phi_inverse_concave_limit F (α.val x) Q (α.val_symm x) (hadm x) x lam hQ hQ' hdiag hlam_nn
        Dm (fun j hj => by
          have hlt := sortedEig_lt_of_ge_multCutoff hA0 hm1 hmn hk hj
          rw [hsort_eq] at hlt
          linarith [hlam_nn k])
        η hη_sym (fun i j hj => by simp [η, not_le.mpr hj])
    -- 6. Compare `-2 ∑_{j ≥ Dm} ∑_i F1 i i * (α1 k j i)^2 / (lam j - lam k)` with `-2 ∑_{j ≥ Dm} ∑_i F1 i i * (η i j)^2 / lam j`:
    have hneg_drop :
        -(2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) ≤
        -(2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, F1 i i * (η i j) ^ 2 / lam j) := by
      suffices h :
          ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, F1 i i * (η i j) ^ 2 / lam j ≤
          ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) by linarith
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => ?_
      have hjDm : Dm ≤ j.val := (Finset.mem_filter.mp hj).2
      have hlt : lam k < lam j := by
        have := sortedEig_lt_of_ge_multCutoff hA0 hm1 hmn hk hjDm
        rwa [hsort_eq] at this
      have hdiff_pos : 0 < lam j - lam k := by linarith
      have hlamj_pos : 0 < lam j := by linarith [hlam_nn k]
      have hnum_nn : 0 ≤ F1 i i * (α1 k j i) ^ 2 := mul_nonneg (le_of_lt (hF1_pos i)) (sq_nonneg _)
      by_cases hiDm : Dm ≤ i.val
      · have hη_eq : η i j = α1 k j i := by
          simp only [η, hiDm, hjDm, and_self, ↓reduceIte]
          exact hα1_sym13 i j k
        rw [hη_eq]
        exact div_le_div_of_nonneg_left hnum_nn hdiff_pos (by linarith [hlam_nn k])
      · have hη0 : η i j = 0 := by simp [η, hiDm]
        rw [hη0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
        exact div_nonneg hnum_nn (le_of_lt hdiff_pos)
    -- 7. Compare `ω_F` at `α1 · · k` vs at `η`!
    have homega_eval :
        omegaFCore F (α.val x) Q x (fun a b => α1 a b k) k =
        (∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * α1 i j k * α1 r s k) +
        Fxx k + 2 * (∑ i, ∑ j, FxA k i j * α1 i j k) +
        ∑ i : Fin n, F1 i i * lam i * RmQ i k i k := by
      unfold omegaFCore
      congr 1
      -- Simplify the curvature trace term using diagonal `F1` and diagonal `α`!
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [hdiag]
        rw [Finset.sum_eq_single i]
        · simp [F1, RmQ]
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro j _ hj
        refine Finset.sum_eq_zero fun p _ => ?_
        have h0 : rotMat Q (F.dA (α.val x) x) i j = 0 := hF1_diag i j hj.symm
        simp [h0]
      · intro h; exact (h (Finset.mem_univ i)).elim
    -- Bound the `ω_F` assumption from `hU₂_omega`:
    have homega_lo :
        -omegaFCore F (α.val x) Q x (fun a b => α1 a b k) k ≤ cω * ξ x + cω * S_bad := by
      have h := hU₂_omega x hxU₂ Q lam hQ hQ' hdiag k
      have hsqrt_le : Real.sqrt (∑ a : Fin n, (α1 k k a) ^ 2) ≤ S_bad := by
        rw [Real.sqrt_le_left hS_bad_nn]
        have hsum_le : ∑ a : Fin n, |α1 k k a| ≤ S_bad := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hkDm : k.val < Dm := lt_of_lt_of_le hk hDm_ge
          have h1 : |α1 k k a| ≤ ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 k c' a| :=
            Finset.single_le_sum (f := fun c' : Fin n => |α1 k c' a|) (fun _ _ => abs_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkDm⟩)
          have h2 : (∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 k c' a|) ≤
              ∑ b' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
                ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b' c' a| :=
            Finset.single_le_sum
              (f := fun b' : Fin n => ∑ c' ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b' c' a|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkDm⟩)
          exact le_trans h1 h2
        calc
          ∑ a : Fin n, (α1 k k a) ^ 2 = ∑ a : Fin n, |α1 k k a| ^ 2 := by simp [sq_abs]
          _ ≤ (∑ a : Fin n, |α1 k k a|) ^ 2 := by
                rw [sq, Finset.sum_mul]
                refine Finset.sum_le_sum fun a _ => ?_
                rw [Finset.mul_sum]
                have hle := Finset.single_le_sum (f := fun b => |α1 k k a| * |α1 k k b|)
                  (fun b _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
                simpa [sq] using hle
          _ ≤ S_bad ^ 2 := sq_le_sq' (by linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (α1 k k a)]) hsum_le
      have h1 : cω * (lam k + Real.sqrt (∑ a : Fin n, (α1 k k a) ^ 2)) ≤ cω * (ξ x + S_bad) :=
        mul_le_mul_of_nonneg_left (by linarith) hcω_nn
      linarith
    -- Assemble all pieces for index `k`!
    have hF2_diff :
        -(∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * α1 i j k * α1 r s k) ≤
        -(∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * η i j * η r s) + 4 * (n : ℝ) ^ 2 * M4 * M3 * S_bad := by
      have h := h4tensor_diff F2 hF2_M4
      have hrew : (∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * α1 i j k * α1 r s k) -
          (∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * η i j * η r s) =
          ∑ i, ∑ j, ∑ r, ∑ s, F2 i j r s * (α1 i j k * α1 r s k - η i j * η r s) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      have hle := (abs_le.mp h).1
      linarith
    have hPhi_diff :
        -(∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * η i j * η r s) ≤
        -(∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * α1 i j k * α1 r s k) + 4 * (n : ℝ) ^ 2 * M4 * M3 * S_bad := by
      have h := h4tensor_diff ΦQ hPhi_M4
      have hrew : (∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * α1 i j k * α1 r s k) -
          (∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * η i j * η r s) =
          ∑ i, ∑ j, ∑ r, ∑ s, ΦQ i j r s * (α1 i j k * α1 r s k - η i j * η r s) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      have hle := (abs_le.mp h).2
      linarith
    --Wait: check the factor on `M4 * M3 * S_bad`! `hF2_diff` has `4 n^2 M4 M3 S_bad` AND `hPhi_diff` has `4 n^2 M4 M3 S_bad` = `8 n^2 M4 M3 S_bad`!
    -- Good catch! We also didn't even need `2 * M3` for `FxA` because `FxA` wasn't swapped to `η` at all (it stays `α1` in BOTH `hpde_k` and `omegaF`!!)!
    -- Wait: let's check `C_diff`! `4 n^2 M4 M3 + 4 n^2 M4 M3 = 8 n^2 M4 M3` — we'll update `C_diff` to `8 * n^2 * M4 * M3 + cω`!
    have hcomm_sum :
        ∑ i : Fin n, F1 i i * α2 k k i i =
        (∑ i : Fin n, F1 i i * α2 i i k k) -
        (∑ i : Fin n, F1 i i * lam i * RmQ i k i k) -
        (∑ i : Fin n, F1 i i * (RmQ k i i k * lam k)) := by
      simp_rw [hcomm, mul_sub, Finset.sum_sub_distrib]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Step 2: Sum `hlem_m` and `hlem_q` (`1 ≤ q < m`) weighted by `F1 i i > 0`.
  -- First derive the `q = m` weighted inequality:
  have hm_weighted :
      ∑ i : Fin n, F1 i i * Hξ i i ≤
      ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        ((∑ i : Fin n, F1 i i * α2 k k i i) -
          2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) := by
    have hmul : ∀ i : Fin n, F1 i i * Hξ i i ≤
        F1 i i * ((∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), α2 k k i i) -
          2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
            ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
              (α1 k j i) ^ 2 / (lam j - lam k)) := fun i =>
      mul_le_mul_of_nonneg_left (hlem_m i) (le_of_lt (hF1_pos i))
    calc
      ∑ i : Fin n, F1 i i * Hξ i i
          ≤ ∑ i : Fin n, F1 i i *
              ((∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), α2 k k i i) -
                2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                  ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                    (α1 k j i) ^ 2 / (lam j - lam k)) := Finset.sum_le_sum fun i _ => hmul i
      _ = (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), ∑ i : Fin n, F1 i i * α2 k k i i) -
          2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
            ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
              ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            have hpart1 :
                ∑ i : Fin n, F1 i i * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), α2 k k i i =
                ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m), ∑ i : Fin n, F1 i i * α2 k k i i := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            have hpart2 :
                ∑ i : Fin n, F1 i i *
                  (2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                    ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                      (α1 k j i) ^ 2 / (lam j - lam k)) =
                2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                  ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                    ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
              have hstep : ∀ i : Fin n,
                  F1 i i * (2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                    ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                      (α1 k j i) ^ 2 / (lam j - lam k)) =
                  2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                    ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                      F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := fun i => by
                rw [← mul_assoc, mul_comm (F1 i i) 2, mul_assoc]
                refine congrArg (2 * ·) ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              calc
                ∑ i : Fin n, F1 i i *
                    (2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                      ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                        (α1 k j i) ^ 2 / (lam j - lam k))
                    = ∑ i : Fin n, 2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                        ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                          F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) :=
                      Finset.sum_congr rfl fun i _ => hstep i
                _ = 2 * ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                        ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                          F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := (Finset.mul_sum _ _ _).symm
                _ = 2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
                      ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                        ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
                      refine congrArg (2 * ·) ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            rw [hpart1, hpart2]
      _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Bound the `q = m` RHS using `hper_k`:
  have hRHS_m_le :
      ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        ((∑ i : Fin n, F1 i i * α2 k k i i) -
          2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) ≤
      (m : ℝ) * (((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
            (((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) :=
            Finset.sum_le_sum fun k hk => hper_k k (Finset.mem_filter.mp hk).2
      _ = (m : ℝ) * (((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.univ.filter (fun j : Fin n => j.val < m)).card : ℝ) = (m : ℝ) := by
              exact_mod_cast card_filter_lt_fin m hmn
            rw [hcard]
  have hper_q_nonneg : 0 ≤ ((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad := by
    positivity
  -- For 1 ≤ q < m the first q eigenvalues vanish, whence Dq = D₁.
  let D₁ := multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn)
  have hDle : D₁ ≤ Dm := by
    unfold D₁ Dm multCutoff
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsort_eq] at hi ⊢
    exact hi.trans (hlam_mono (Nat.zero_le _))
  have hDq (q : ℕ) (hq : 1 ≤ q) (hqm : q < m) :
      multCutoff hA0 q hq (by omega) = D₁ := by
    have hz := hlam_zero_lt ⟨q - 1, by omega⟩ (show q - 1 < m - 1 by omega)
    have hz' := hlam_zero_lt ⟨0, by omega⟩ (show (0 : ℕ) < m - 1 by omega)
    unfold D₁ multCutoff
    congr 1
    ext j
    simp only [Finset.mem_filter, hsort_eq, hz, hz', Nat.sub_self]
  let loss (q : ℕ) := 2 * ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < q),
    ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
      ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)
  have hloss (q : ℕ) (hq : q ∈ Finset.Ico 1 m) : 0 ≤ loss q := by
    have hqm := (Finset.mem_Ico.mp hq).2
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_)
    have hk' := (Finset.mem_filter.mp hk).2
    rw [hlam_zero_lt k (by omega), sub_zero]
    exact div_nonneg (mul_nonneg (hF1_pos i).le (sq_nonneg _)) (hlam_nn j)
  have hall := sum_subtrace_estimates hm1 hper_q_nonneg loss
    (hm_weighted.trans hRHS_m_le)
  have hearlier : ∀ q : ℕ, 1 ≤ q → q < m →
      0 ≤ (q : ℝ) * (((n : ℝ) * Fmax * M4 + cω) * ξ x +
        (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) - loss q := by
    intro q hq1 hqm
    have hq_weighted :
        0 ≤ (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              ((∑ i : Fin n, F1 i i * α2 k k i i) -
                2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                  ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k))) -
            2 * ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < q),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
      have hmul : ∀ i : Fin n, 0 ≤
          F1 i i * ((∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q), α2 k k i i) -
            2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                (α1 k j i) ^ 2 / (lam j - lam k)) := fun i => by
        have h := hlem_q q hq1 hqm i
        rw [hDq q hq1 hqm] at h
        exact mul_nonneg (le_of_lt (hF1_pos i)) h
      have hsum0 : 0 ≤ ∑ i : Fin n, F1 i i *
          ((∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q), α2 k k i i) -
            2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                (α1 k j i) ^ 2 / (lam j - lam k)) :=
        Finset.sum_nonneg fun i _ => hmul i
      have hsplit_j : ∀ (k : Fin n), k.val < q → ∀ (i : Fin n),
          ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
            F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) =
          (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
            F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) +
          (∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
            F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) := by
        intro k _hk i
        have hunion : Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val) =
            Finset.univ.filter (fun r : Fin n => Dm ≤ r.val) ∪
            Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.univ.filter (fun r : Fin n => Dm ≤ r.val))
            (Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm)) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
        rw [hunion, Finset.sum_union hdisj]
      -- Rearrange `hsum0` using `hsplit_j`.
      have hrew :
          ∑ i : Fin n, F1 i i *
            ((∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q), α2 k k i i) -
              2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
                ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                  (α1 k j i) ^ 2 / (lam j - lam k)) =
          (∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
            ((∑ i : Fin n, F1 i i * α2 k k i i) -
              2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k))) -
          2 * ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < q),
            ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
              ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hpartA : ∑ i : Fin n, F1 i i * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
            α2 k k i i =
            ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q), ∑ i : Fin n, F1 i i * α2 k k i i := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        have hpartB :
            ∑ i : Fin n, F1 i i * (2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val), (α1 k j i) ^ 2 / (lam j - lam k)) =
            2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) +
            2 * ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < q),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
          have h1 : ∀ i : Fin n,
              F1 i i * (2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
                ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val), (α1 k j i) ^ 2 / (lam j - lam k)) =
              2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
                ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                  F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := fun i => by
            rw [← mul_assoc, mul_comm (F1 i i) 2, mul_assoc]
            refine congrArg (2 * ·) ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∀ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) =
              (∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) +
              (∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) := by
            intro k hk
            simp_rw [hsplit_j k (Finset.mem_filter.mp hk).2, Finset.sum_add_distrib]
            exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
          calc
            ∑ i : Fin n, F1 i i * (2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val), (α1 k j i) ^ 2 / (lam j - lam k))
                = ∑ i : Fin n, 2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
                    ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                      F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) :=
                  Finset.sum_congr rfl fun i _ => h1 i
            _ = 2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
                  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val),
                    F1 i i * (α1 k j i) ^ 2 / (lam j - lam k) := by
                  rw [← Finset.mul_sum, Finset.sum_comm]
            _ = 2 * ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
                  ((∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
                      ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) +
                    (∑ j ∈ Finset.univ.filter (fun r : Fin n => D₁ ≤ r.val ∧ r.val < Dm),
                      ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k))) :=
                  congrArg (2 * ·) (Finset.sum_congr rfl h2)
            _ = _ := by rw [Finset.sum_add_distrib, mul_add]
        rw [hpartA, hpartB, ← Finset.mul_sum]
        ring
      linarith
    -- Bound the positive part of `hq_weighted` using `hper_k`:
    have hRHS_q_le :
        ∑ k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
          ((∑ i : Fin n, F1 i i * α2 k k i i) -
            2 * ∑ j ∈ Finset.univ.filter (fun r : Fin n => Dm ≤ r.val),
              ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / (lam j - lam k)) ≤
        (q : ℝ) *
          (((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) := by
      calc
        _ ≤ ∑ _k ∈ Finset.univ.filter (fun j : Fin n => j.val < q),
              (((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) :=
              Finset.sum_le_sum fun k hk => hper_k k (by have := (Finset.mem_filter.mp hk).2; omega)
        _ = (q : ℝ) *
              (((n : ℝ) * Fmax * M4 + cω) * ξ x + (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.univ.filter (fun j : Fin n => j.val < q)).card : ℝ) = (q : ℝ) := by
                exact_mod_cast card_filter_lt_fin q (by omega)
              rw [hcard]
    exact hq_weighted.trans (sub_le_sub hRHS_q_le le_rfl)
  have hfull := hall hearlier
  -- Helper: Corollary 3.3 bounds at `x` in frame `Q`.
  have hcor33 := fun i => corollary_3_3_nabla_alpha hm1 hmn α hpsd hker x Q hQ hQ' lam hlam_mono hdiag hξ i
  -- Helper: `|gξ a| ≤ Real.sqrt (∑ r, (gξ r)^2)`.
  have hgξ_le_norm : ∀ a : Fin n, |gξ a| ≤ Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := fun a => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun r _ => sq_nonneg (gξ r)) (Finset.mem_univ a))
  -- Split into Case A (`λ_{m-1} = 0`) vs Case B (`0 < λ_{m-1}`)!
  by_cases hlam_m0 : lam ⟨m - 1, by omega⟩ = 0
  · -- Case A: `λ_{m-1} = 0`, so `λ_0 = ... = λ_{m-1} = 0`, hence `D_1 = D_m` and `S_bad = 0`!
    have hlam0 : lam ⟨0, by omega⟩ = 0 := by
      have h1 : lam ⟨0, by omega⟩ ≤ lam ⟨m - 1, by omega⟩ := hlam_mono (Nat.zero_le _)
      linarith [hlam_nn ⟨0, by omega⟩]
    have hD1_eq_Dm : multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn) = Dm := by
      unfold Dm multCutoff
      congr 1
      ext j
      simp [hsort_eq, hlam0, hlam_m0]
    have hSbad_zero : S_bad = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
      have hb1 : b.val < multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn) := by
        rw [hD1_eq_Dm]; exact (Finset.mem_filter.mp hb).2
      have hc1 : c.val < multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn) := by
        rw [hD1_eq_Dm]; exact (Finset.mem_filter.mp hc).2
      have h0 : α1 b c a = 0 := (hcor33 a).1 hlam0 b c hb1 hc1
      simp [h0]
    have hle1 : ∑ i : Fin n, F1 i i * Hξ i i ≤
        (m : ℝ)^2 * (((n : ℝ) * Fmax * M4 + cω) * ξ x) := by
      have h := hfull.trans (sub_le_self _ (Finset.sum_nonneg hloss))
      simpa only [hSbad_zero, mul_zero, add_zero] using h
    have hle2 : (m : ℝ)^2 * (((n : ℝ) * Fmax * M4 + cω) * ξ x) ≤ C_xi * ξ x := by
      have h2 : (m : ℝ) ^ 2 * ((n : ℝ) * Fmax * M4 + cω) ≤ C_xi := by
        simp only [C_xi]
        have hnn : 0 ≤ (n : ℝ) ^ 3 * ((2 * C_diff) ^ 2 / (8 * lamF)) := by positivity
        linarith
      have h3 : (m : ℝ) ^ 2 * ((n : ℝ) * Fmax * M4 + cω) * ξ x ≤ C_xi * ξ x :=
        mul_le_mul_of_nonneg_right h2 hξ_nn
      linarith
    have hle3 : C_xi * ξ x ≤ c * (ξ x + Real.sqrt (∑ i : Fin n, (gξ i) ^ 2)) := by
      have h1 : C_xi * ξ x ≤ c * ξ x := mul_le_mul_of_nonneg_right (le_max_left _ _) hξ_nn
      have h2 : 0 ≤ c * Real.sqrt (∑ i : Fin n, (gξ i) ^ 2) := mul_nonneg hc_nn (Real.sqrt_nonneg _)
      linarith
    linarith
  · -- Case B: `0 < λ_{m-1} = ξ x`!
    have hlam_m_pos : 0 < lam ⟨m - 1, by omega⟩ :=
      lt_of_le_of_ne (hlam_nn ⟨m - 1, by omega⟩) (Ne.symm hlam_m0)
    have hξ_pos : 0 < ξ x := by rwa [hξ_val]
    -- Subcase B1: `m = 1` (no `b < m - 1` block at all; all of `S_bad` is controlled by `|∇ξ|`!).
    by_cases hm_eq1 : m = 1
    · have hSbad_le_grad : S_bad ≤ (n : ℝ) ^ 3 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
        have hterm : ∀ a : Fin n,
            ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b c a| ≤
            (n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
          intro a
          calc
            ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
                ∑ c ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b c a|
                ≤ ∑ _b ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
                    ∑ _c ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
                      Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
                  refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => ?_
                  have hcor := (hcor33 a).2 hlam_m_pos b c (by omega) (Finset.mem_filter.mp hb).2
                    (by omega) (Finset.mem_filter.mp hc).2
                  change |rotTensor3 Q (α.deriv1 x) b c a| ≤ _
                  rw [hcor]
                  split_ifs
                  · exact hgξ_le_norm a
                  · simp [Real.sqrt_nonneg]
            _ ≤ (n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  have hcard : ((Finset.univ.filter (fun r : Fin n => r.val < Dm)).card : ℝ) ≤ (n : ℝ) := by
                    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by simp)
                  have hsq : ((Finset.univ.filter (fun r : Fin n => r.val < Dm)).card : ℝ) *
                      ((Finset.univ.filter (fun r : Fin n => r.val < Dm)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
                    nlinarith
                  have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (∑ r : Fin n, (gξ r) ^ 2))
                  linarith
        calc
          S_bad ≤ ∑ _a : Fin n, (n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) :=
            Finset.sum_le_sum fun a _ => hterm a
          _ = (n : ℝ) ^ 3 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hcomb := hfull.trans (sub_le_self _ (Finset.sum_nonneg hloss))
      have hm1_r : (m : ℝ) = 1 := by exact_mod_cast hm_eq1
      rw [hm1_r] at hcomb
      have hCxi_ge : ((n : ℝ) * Fmax * M4 + cω) ≤ C_xi := by
        simp only [C_xi, hm1_r, one_pow, one_mul]
        have hnn : 0 ≤ (n : ℝ) ^ 3 * ((2 * C_diff) ^ 2 / (8 * lamF)) := by positivity
        linarith
      have hCdiff_eq : (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) = C_diff := by
        simp only [C_diff, hm1_r, one_pow, one_mul]
      have h1 : ((n : ℝ) * Fmax * M4 + cω) * ξ x ≤ c * ξ x :=
        mul_le_mul_of_nonneg_right (le_trans hCxi_ge (le_max_left _ _)) hξ_nn
      have h2 : (8 * (n : ℝ) ^ 2 * M4 * M3 + cω) * S_bad ≤
          C_grad * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
        rw [hCdiff_eq]
        have := mul_le_mul_of_nonneg_left hSbad_le_grad hCdiff_nn
        simp only [C_grad]; linarith
      have h3 : C_grad * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) ≤
          c * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      linarith
    · -- Subcase B2: `2 ≤ m` and `0 < λ_{m-1} = ξ x`!
      have hm2 : 2 ≤ m := by omega
      have hq1 : 1 ≤ m - 1 := by omega
      have hqm : m - 1 < m := by omega
      have hlam0 : lam ⟨0, by omega⟩ = 0 := hlam_zero_lt ⟨0, by omega⟩ (show (0 : ℕ) < m - 1 by omega)
      have hD1_eq : multCutoff hA0 1 (le_refl 1) (le_trans hm1 hmn) = m - 1 := by
        unfold multCutoff
        have hfilt : Finset.univ.filter (fun j : Fin n => sortedEig hA0 j ≤ sortedEig hA0 ⟨0, by omega⟩) =
            Finset.univ.filter (fun j : Fin n => j.val < m - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsort_eq, hlam0]
          constructor
          · intro hj
            by_contra hge
            push Not at hge
            have hge' : lam ⟨m - 1, by omega⟩ ≤ lam j := hlam_mono (show ⟨m - 1, by omega⟩ ≤ j from hge)
            linarith
          · intro hj; rw [hlam_zero_lt j hj]
        rw [hfilt, card_filter_lt_fin (m - 1) (by omega)]
      -- In the sum of nonnegative quadratic terms keep the q = m - 1 summand.
      have hkeep : loss (m - 1) ≤ ∑ q ∈ Finset.Ico 1 m, loss q :=
        Finset.single_le_sum hloss (Finset.mem_Ico.mpr ⟨hq1, hqm⟩)
      have hpenalty : loss (m - 1) =
            2 * ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / ξ x := by
        unfold loss D₁
        rw [hD1_eq]
        congr 1
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hlamj : lam j = ξ x := by
          rw [hξ_val]
          have h := sortedEig_eq_of_mem_block hA0 hm1 hmn hj1 hj2
          simpa [hsort_eq] using h
        rw [hlamj, hlam_zero_lt k (Finset.mem_filter.mp hk).2, sub_zero]
      have hcombined :
          ∑ i : Fin n, F1 i i * Hξ i i ≤
          (m : ℝ) ^ 2 * ((n : ℝ) * Fmax * M4 + cω) * ξ x + C_diff * S_bad -
          2 * lamF * ∑ a : Fin n,
            ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                (α1 b c a) ^ 2 / ξ x := by
        have hneg_lower :
            2 * lamF * ∑ a : Fin n,
              ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                  (α1 b c a) ^ 2 / ξ x ≤
            2 * ∑ k ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
              ∑ j ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                ∑ i : Fin n, F1 i i * (α1 k j i) ^ 2 / ξ x := by
          rw [mul_assoc, Finset.mul_sum]
          have hswap :
              ∑ a : Fin n,
                ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    lamF * ((α1 b c a) ^ 2 / ξ x) =
              ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                  ∑ a : Fin n, lamF * (α1 b c a) ^ 2 / ξ x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
          have hpush :
              lamF * ∑ a : Fin n,
                ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    (α1 b c a) ^ 2 / ξ x =
              ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                  ∑ a : Fin n, lamF * (α1 b c a) ^ 2 / ξ x := by
            rw [← hswap]
            simp_rw [Finset.mul_sum]
          rw [← Finset.mul_sum, hpush]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hF1_bnds a).1 (sq_nonneg _)) (le_of_lt hξ_pos)
        rw [hpenalty] at hkeep
        unfold C_diff
        linarith only [hfull, hkeep, hneg_lower]
      -- Decompose `S_bad` into the 4 blocks using Corollary 3.3:
      --   (0) `b < m-1, c < m-1`: `0` (Cor 3.3(1))
      --   (1) `m-1 ≤ b < Dm, m-1 ≤ c < Dm`: `≤ n^3 * √(∑ gξ^2)` (Cor 3.3(2))
      --   (2) mixed blocks: `2 * ∑_a ∑_{b < m-1} ∑_{m-1 ≤ c < Dm} |α1 b c a|`!
      let S_mix : ℝ := ∑ a : Fin n,
          ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
            ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm), |α1 b c a|
      have hSbad_decomp : S_bad ≤ (n : ℝ) ^ 3 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) + 2 * S_mix := by
        have hunion_Dm : Finset.univ.filter (fun r : Fin n => r.val < Dm) =
            Finset.univ.filter (fun r : Fin n => r.val < m - 1) ∪
            Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        have hdisj_Dm : Disjoint (Finset.univ.filter (fun r : Fin n => r.val < m - 1))
            (Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
        have hper_a : ∀ a : Fin n,
            ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => r.val < Dm), |α1 b c a| ≤
            (n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) +
            2 * ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm), |α1 b c a| := by
          intro a
          rw [hunion_Dm, Finset.sum_union hdisj_Dm]
          simp_rw [Finset.sum_union hdisj_Dm, Finset.sum_add_distrib]
          -- Block (0,0) vanishes by Cor 3.3(1):
          have hb00 : ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1), |α1 b c a| = 0 := by
            refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
            have hb' := (Finset.mem_filter.mp hb).2
            have hc' := (Finset.mem_filter.mp hc).2
            have h0 := (hcor33 a).1 hlam0 b c (by rwa [hD1_eq]) (by rwa [hD1_eq])
            change |rotTensor3 Q (α.deriv1 x) b c a| = 0
            rw [h0]
            simp
          -- Block (1,0) equals block (0,1) by symmetry `α1 b c a = α1 c b a`:
          have hb10 : ∑ b ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1), |α1 b c a| =
              ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm), |α1 b c a| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
            rw [hα1_sym12 c b a]
          -- Block (1,1) is bounded by `n^2 * √(∑ gξ^2)` by Cor 3.3(2):
          have hb11 : ∑ b ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm), |α1 b c a| ≤
              (n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
            calc
              _ ≤ ∑ _b ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    ∑ _c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                      Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
                    refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => ?_
                    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
                    obtain ⟨hc1, hc2⟩ := (Finset.mem_filter.mp hc).2
                    have hcor := (hcor33 a).2 hlam_m_pos b c hb1 hb2 hc1 hc2
                    change |rotTensor3 Q (α.deriv1 x) b c a| ≤ _
                    rw [hcor]
                    split_ifs
                    · exact hgξ_le_norm a
                    · simp [Real.sqrt_nonneg]
              _ ≤ (n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) := by
                    simp only [Finset.sum_const, nsmul_eq_mul]
                    have hcard : ((Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)).card : ℝ) ≤ (n : ℝ) := by
                      exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by simp)
                    have hsq : ((Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)).card : ℝ) *
                        ((Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
                      nlinarith
                    have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (∑ r : Fin n, (gξ r) ^ 2))
                    linarith
          rw [hb00, hb10]
          linarith
        calc
          S_bad ≤ ∑ a : Fin n,
              ((n : ℝ) ^ 2 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) +
                2 * ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm), |α1 b c a|) :=
            Finset.sum_le_sum fun a _ => hper_a a
          _ = (n : ℝ) ^ 3 * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) + 2 * S_mix := by
            rw [Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) ?_ ?_
            · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            · simp only [S_mix, ← Finset.mul_sum]
      -- Apply Young's inequality (`young_viscosity`) term by term to `2 * C_diff * S_mix`!
      have hyoung_sum :
          2 * C_diff * S_mix ≤
          2 * lamF * (∑ a : Fin n,
            ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
              ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                (α1 b c a) ^ 2 / ξ x) +
          (n : ℝ) ^ 3 * ((2 * C_diff) ^ 2 / (8 * lamF)) * ξ x := by
        have hterm_y : ∀ a b c : Fin n,
            (2 * C_diff) * |α1 b c a| ≤
            (2 * lamF) * ((α1 b c a) ^ 2 / ξ x) + ((2 * C_diff) ^ 2 / (8 * lamF)) * ξ x := by
          intro a b c
          have hy := young_viscosity (a := 2 * lamF) (ξ := ξ x) (C := 2 * C_diff) (t := α1 b c a)
            (by positivity) hξ_pos
          have h1 : 4 * (2 * lamF) = 8 * lamF := by ring
          have h2 : (2 * lamF) * (α1 b c a) ^ 2 / ξ x = (2 * lamF) * ((α1 b c a) ^ 2 / ξ x) := by ring
          rw [h1, h2] at hy
          exact hy
        calc
          2 * C_diff * S_mix
              = ∑ a : Fin n,
                  ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                    ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                      (2 * C_diff) * |α1 b c a| := by
                simp only [S_mix, Finset.mul_sum]
          _ ≤ ∑ a : Fin n,
                ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    ((2 * lamF) * ((α1 b c a) ^ 2 / ξ x) + ((2 * C_diff) ^ 2 / (8 * lamF)) * ξ x) :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                  Finset.sum_le_sum fun c _ => hterm_y a b c
          _ = 2 * lamF * (∑ a : Fin n,
                ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    (α1 b c a) ^ 2 / ξ x) +
              (∑ _a : Fin n,
                ∑ _b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ _c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    ((2 * C_diff) ^ 2 / (8 * lamF)) * ξ x) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 2 * lamF * (∑ a : Fin n,
                ∑ b ∈ Finset.univ.filter (fun r : Fin n => r.val < m - 1),
                  ∑ c ∈ Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm),
                    (α1 b c a) ^ 2 / ξ x) +
              (n : ℝ) ^ 3 * ((2 * C_diff) ^ 2 / (8 * lamF)) * ξ x := by
                gcongr
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hc1 : ((Finset.univ.filter (fun r : Fin n => r.val < m - 1)).card : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by simp)
                have hc2 : ((Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)).card : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by simp)
                have hprod : ((Finset.univ.filter (fun r : Fin n => r.val < m - 1)).card : ℝ) *
                    ((Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
                  nlinarith
                have hconst_nn : 0 ≤ ((2 * C_diff) ^ 2 / (8 * lamF)) * ξ x := by positivity
                have hmul1 : (n : ℝ) * (((Finset.univ.filter (fun r : Fin n => r.val < m - 1)).card : ℝ) *
                    ((Finset.univ.filter (fun r : Fin n => m - 1 ≤ r.val ∧ r.val < Dm)).card : ℝ)) ≤ (n : ℝ) ^ 3 := by
                  nlinarith
                have hmul2 := mul_le_mul_of_nonneg_right hmul1 hconst_nn
                linarith
      -- Combine `hcombined`, `hSbad_decomp`, and `hyoung_sum`!
      have hmul_decomp : C_diff * S_bad ≤
          C_grad * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) + 2 * C_diff * S_mix := by
        have := mul_le_mul_of_nonneg_left hSbad_decomp hCdiff_nn
        simp only [C_grad]; linarith
      have hfinal_xi : C_xi * ξ x ≤ c * ξ x := mul_le_mul_of_nonneg_right (le_max_left _ _) hξ_nn
      have hfinal_grad : C_grad * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) ≤
          c * Real.sqrt (∑ r : Fin n, (gξ r) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      simp only [C_xi] at hfinal_xi
      linarith

/-- **Bryan–Ivaki–Scheuer Theorem 3.4 (Viscosity Differential Inequality for `σ_m(α)`)**. -/
theorem theorem_3_4_viscosity_inequality {M : Type*} [TopologicalSpace M] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureFn RM Γ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val (α.val x) x = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (α.val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaF F (α.val x) Q x (fun a b => rotTensor3 Q (α.deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) k k a) ^ 2)))
    (hker : ∀ x, m - 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x)))) :
    ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF c : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ c ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, F.dA (α.val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA (α.val x) x i j| ≤ LamF) ∧
          ∀ ξ : M → ℝ, IsManifoldLowerSupportAt RM (fun z => subtrace m (α.val z)) ξ x →
            ∑ i : Fin n, ∑ j : Fin n, F.dA (α.val x) x i j * RM.hess ξ x i j ≤
              c * (ξ x + Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2)) :=
  theorem_3_4_viscosity_inequality_core hm1 hmn F.toPointwiseCurvatureCore α hcod hpsd hadm
    (F.local_bounds α hadm) (F.pde_deriv2 α hpde) homega hker

/-- **Core Bryan–Ivaki–Scheuer Theorem 1.6** taking `PointwiseCurvatureCore` plus
tensor-specific `hlocal_bnds` and `hpde_d2`. -/
theorem theorem_1_5_nonhomogeneous_crt_core {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureCore RM Γ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hlocal_bnds : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, F.dA (α.val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA (α.val x) x i j| ≤ LamF) ∧
          (∀ i j r s, |F.d2A (α.val x) x i j r s| ≤ Mbound) ∧
          (∀ i j r s, |F.Phi (α.val x) x i j r s| ≤ Mbound) ∧
          (∀ k i j, |F.dxdA (α.val x) x k i j| ≤ Mbound) ∧
          (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
          (∀ a b c, |α.deriv1 x a b c| ≤ Mbound))
    (hpde_d2 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
      (∑ i, ∑ j, ∑ r, ∑ s,
          rotTensor4 Q (F.d2A (α.val x) x) i j r s *
            rotTensor3 Q (α.deriv1 x) i j k * rotTensor3 Q (α.deriv1 x) r s k) +
      2 * (∑ i, ∑ j, rotTensor3 Q (F.dxdA (α.val x) x) k i j * rotTensor3 Q (α.deriv1 x) i j k) +
      (∑ i, ∑ j, rotMat Q (F.dA (α.val x) x) i j * rotTensor4 Q (α.deriv2 x) i j k k) +
      rotMat Q (Matrix.of (F.d2x (α.val x) x)) k k = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (α.val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaFCore F (α.val x) Q x (fun a b => rotTensor3 Q (α.deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) k k a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) := by
  have hind : ∀ m : ℕ, m ≤ n →
      (∃ x₀ : M, m ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x₀)))) →
      ∀ x : M, m ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) := by
    intro m
    induction m with
    | zero => intro _ _ x; exact Nat.zero_le _
    | succ m ih =>
      intro hmn ⟨x₀, hx₀⟩
      have hprev : ∀ x : M, m ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) :=
        ih (by omega) ⟨x₀, le_trans (Nat.le_succ m) hx₀⟩
      let u : M → ℝ := fun x => subtrace (m + 1) (α.val x)
      have hu_cont : Continuous u := α.continuous_subtrace hmn
      have hu_nn : ∀ x, 0 ≤ u x := fun x => posSemidef_subtrace_nonneg (hpsd x) (m + 1)
      have hvisc := theorem_3_4_viscosity_inequality_core (Nat.succ_le_succ (Nat.zero_le m)) hmn
        F α hcod hpsd hadm hlocal_bnds hpde_d2 homega (by simpa using hprev)
      have hdich : (∀ x, u x = 0) ∨ (∀ x, 0 < u x) := by
        refine viscosity_smp_manifold RM hu_cont hu_nn ?_
        intro z₀
        obtain ⟨U, hU_open, hz₀U, lamF, LamF, c, hlamF, hLamF, hc, hU⟩ := hvisc z₀
        refine ⟨U, hU_open, hz₀U, lamF, LamF, c, hlamF, hLamF, hc, fun z hz => ?_⟩
        obtain ⟨hell, hbnd, hsup⟩ := hU z hz
        exact ⟨F.dA (α.val z) z, F.dA_symm (α.val z) z, hell, hbnd, hsup⟩
      have hu_x₀ : u x₀ = 0 :=
        (posSemidef_subtrace_eq_zero_iff_le_finrank_ker (hpsd x₀) hmn).mpr hx₀
      rcases hdich with hzero | hpos
      · intro x
        exact (posSemidef_subtrace_eq_zero_iff_le_finrank_ker (hpsd x) hmn).mp (hzero x)
      · exfalso
        have := hpos x₀
        linarith
  intro x y
  have hle_x : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) ≤ n := by
    rw [finrank_ker_eq_card_zero_eigs (α.val_symm x)]
    calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hle_y : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) ≤ n := by
    rw [finrank_ker_eq_card_zero_eigs (α.val_symm y)]
    calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  exact le_antisymm
    (hind _ hle_x ⟨x, le_refl _⟩ y)
    (hind _ hle_y ⟨y, le_refl _⟩ x)

/-- **Bryan–Ivaki–Scheuer Theorem 1.6 (Non-homogeneous Constant Rank Theorem)**:
Let `(M, g, ∇)` be a connected Riemannian manifold and `F` a `Φ`-inverse concave, strictly elliptic
pointwise curvature function on `Γ × M`. Suppose `α` is a Codazzi, non-negative, `Γ`-admissible
symmetric `2`-tensor satisfying `F(α, x) = 0` on `M` and the local lower bound on `ω_F(α)(∇_v α, v)`.
Then `α` has **constant rank** on `M` (equivalently `dim ker α(x)` is constant on `M`). -/
theorem theorem_1_5_nonhomogeneous_crt {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureFn RM Γ)
    (α : SmoothSymTensor RM)
    (hcod : IsCodazzi α)
    (hpsd : ∀ x, (α.val x).PosSemidef)
    (hadm : ∀ x, sortedEig (α.val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val (α.val x) x = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q (α.val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaF F (α.val x) Q x (fun a b => rotTensor3 Q (α.deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n, (rotTensor3 Q (α.deriv1 x) k k a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val x))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (α.val y))) :=
  theorem_1_5_nonhomogeneous_crt_core F.toPointwiseCurvatureCore α hcod hpsd hadm
    (F.local_bounds α hadm) (F.pde_deriv2 α hpde) homega

end CrtViscosity
