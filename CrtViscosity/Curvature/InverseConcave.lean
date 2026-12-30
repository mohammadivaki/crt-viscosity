import CrtViscosity.CRT.NonHomogeneousCRT

open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace CrtViscosity

/-- **Assumption 2.1 (`assumption p-CM`)** from Bryan–Ivaki–Scheuer (2023):
A curvature function `Ψ` on an open convex symmetric cone `Γ ⊇ Γ_+` which is:
(i) positive, strictly elliptic, one-homogeneous (`∑_i Ψ^{ii} λ_i = Ψ`), normalized `Ψ(1,...,1) = n`,
(ii) inverse concave (`(B, H) ↦ Ψ(B⁻¹)` is convex on `Γ_+`), and satisfies Andrews' inequality Eq. (2.1). -/
structure HomogeneousCurvatureFn (n : ℕ) (Γ : CurvatureCone n) where
  val : Matrix (Fin n) (Fin n) ℝ → ℝ
  dA : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  d2A : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → Fin n → Fin n → ℝ
  dA_symm : ∀ A, (dA A).IsHermitian
  pos : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → 0 < val A
  strictly_elliptic : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → (dA A).PosDef
  dA_diag_in_eigenframe : ∀ (A Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q A = Matrix.diagonal lam →
    ∀ i j : Fin n, i ≠ j → rotMat Q (dA A) i j = 0
  /-- Euler's identity for one-homogeneity: `∑_i Ψ^{ii} λ_i = Ψ(A)` in any eigenframe of a `Γ`-admissible `A`. -/
  euler_one_homog : ∀ (A Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q A = Matrix.diagonal lam →
    (hA : A.IsHermitian) → sortedEig hA ∈ Γ.carrier →
    ∑ i : Fin n, rotMat Q (dA A) i i * lam i = val A
  /-- Normalization `Ψ(I) = n`. -/
  normalized : val 1 = (n : ℝ)
  /-- Continuity along positive perturbations `A + ε I` at `Γ`-admissible `A`. -/
  dA_cont_eps : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ i j,
    ContinuousAt (fun ε : ℝ => dA (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) 0
  d2A_cont_eps : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier → ∀ i j r s,
    ContinuousAt (fun ε : ℝ => d2A (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) i j r s) 0
  val_cont_eps : ∀ A (hA : A.IsHermitian), sortedEig hA ∈ Γ.carrier →
    ContinuousAt (fun ε : ℝ => val (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ))) 0
  /-- Inverse concavity (convexity of `B ↦ Ψ(B⁻¹)` along every 2D ray `(1 + r t) B + t H` at `B > 0`):
  this immediately yields Andrews' inequality Eq. (2.1) by `andrews_inverse_concavity`. -/
  inv_convex_ray : ∀ (B Q : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ),
    Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q B = Matrix.diagonal μ → (∀ j, 0 < μ j) →
    ∀ (η : Fin n → Fin n → ℝ), (∀ a b, η a b = η b a) →
    ∀ r : ℝ,
      0 ≤ 2 * r ^ 2 * val B -
        4 * r * (∑ i, ∑ j, rotMat Q (dA B) i j * η i j) +
        (∑ i, ∑ j, ∑ p, ∑ q, rotTensor4 Q (d2A B) i j p q * η i j * η p q) +
        2 * (∑ i, ∑ j, rotMat Q (dA B) i i * (η i j) ^ 2 / μ j)

/-- **Andrews' Inverse Concavity Inequality (Bryan–Ivaki–Scheuer Eq. (2.1))**:
For any one-homogeneous, positive, inverse-concave curvature function `Ψ`,
at any positive definite `B` diagonalized in orthonormal frame `Q` as `diag(μ)` (`μ_j > 0`)
and any symmetric `η`:
`Ψ^{ij,kl} η_{ij} η_{kl} + 2 Ψ^{ik} μ_j⁻¹ η_{ij}^2 ≥ (2 / Ψ) (Ψ^{ij} η_{ij})^2`.

Proof: evaluate the 2D convexity ray inequality at the optimal scaling `r = (Ψ^{ij} η_{ij}) / Ψ`. -/
theorem andrews_inverse_concavity {n : ℕ} {Γ : CurvatureCone n}
    (Ψ : HomogeneousCurvatureFn n Γ)
    (B Q : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) (μ : Fin n → ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (hdiag : rotMat Q B = Matrix.diagonal μ)
    (hμ : ∀ j, 0 < μ j)
    (η : Fin n → Fin n → ℝ) (hη : ∀ a b, η a b = η b a) :
    (∑ i, ∑ j, ∑ p, ∑ q, rotTensor4 Q (Ψ.d2A B) i j p q * η i j * η p q) +
      2 * (∑ i, ∑ j, rotMat Q (Ψ.dA B) i i * (η i j) ^ 2 / μ j) ≥
    (2 / Ψ.val B) * (∑ i, ∑ j, rotMat Q (Ψ.dA B) i j * η i j) ^ 2 := by
  -- Since `rotMat Q B = diagonal μ` with `μ > 0`, all eigenvalues of `B` are positive, hence in `Γ`, so `Ψ.val B > 0`.
  have hB_pos_eigs : sortedEig hB ∈ Γ.carrier := by
    apply Γ.contains_pos
    intro i
    have hpos_B : B.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hB, fun v hv => ?_⟩
      -- Express `vᵀ B v = (Qᵀ v)ᵀ (diag μ) (Qᵀ v) > 0`.
      let w : Fin n → ℝ := Qᵀ *ᵥ v
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hv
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
    have := hpos_B.eigenvalues_pos (sortedPerm hB i)
    simpa [sortedEig] using this
  have hΨpos : 0 < Ψ.val B := Ψ.pos B hB hB_pos_eigs
  let S := ∑ i, ∑ j, rotMat Q (Ψ.dA B) i j * η i j
  have hray := Ψ.inv_convex_ray B Q μ hQ hQ' hdiag hμ η hη (S / Ψ.val B)
  have halg : 2 * (S / Ψ.val B) ^ 2 * Ψ.val B - 4 * (S / Ψ.val B) * S = -(2 / Ψ.val B) * S ^ 2 := by
    field_simp [ne_of_gt hΨpos]
    ring
  linarith

set_option linter.unusedVariables.analyzeTactics true in
/-- **Power-`k` Inverse Concavity Inequality (used in Bryan–Ivaki–Scheuer Theorem 2.4, Eq. (2.14))**:
If `Ψ` satisfies Andrews' inequality Eq. (2.1) and `k ≥ 1`, then `σ = Ψ^k` satisfies:
`σ^{ij,rs} η_{ij} η_{rs} + 2 σ^{ir} μ_j⁻¹ η_{ij}^2 ≥ ((k + 1) / k) * (σ^{ij} η_{ij})^2 / σ`. -/
theorem power_inverse_concavity {n : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {Ψval S Ψ2 : ℝ} (hΨ : 0 < Ψval)
    (handrews : Ψ2 ≥ (2 / Ψval) * S ^ 2) :
    let σ := Ψval ^ k
    let σ1 := (k : ℝ) * Ψval ^ (k - 1) * S
    let σ2 := (k : ℝ) * Ψval ^ (k - 1) * Ψ2 + (k : ℝ) * ((k : ℝ) - 1) * Ψval ^ (k - 2) * S ^ 2
    σ2 ≥ (((k : ℝ) + 1) / (k : ℝ)) * (σ1 ^ 2 / σ) := by
  clear n
  intro σ σ1 σ2
  by_cases hk1 : k = 1
  · subst hk1
    simp only [σ, σ1, σ2, Nat.cast_one, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
      sub_self, zero_mul, add_zero]
    have hΨ_ne : Ψval ≠ 0 := ne_of_gt hΨ
    have heq : ((1 : ℝ) + 1) / 1 * (S ^ 2 / Ψval) = (2 / Ψval) * S ^ 2 := by
      field_simp [hΨ_ne]; ring
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow2 : (Ψval ^ (k - 1)) ^ 2 = Ψval ^ (k - 2) * Ψval ^ k := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    have hdiv : Ψval ^ (k - 1) / Ψval = Ψval ^ (k - 2) := by
      rw [div_eq_iff (ne_of_gt hΨ), ← pow_succ]
      congr 1; omega
    have hstep1 : (k : ℝ) * Ψval ^ (k - 1) * Ψ2 ≥ (k : ℝ) * Ψval ^ (k - 1) * ((2 / Ψval) * S ^ 2) :=
      mul_le_mul_of_nonneg_left handrews (by positivity)
    have halg1 : (k : ℝ) * Ψval ^ (k - 1) * ((2 / Ψval) * S ^ 2) +
        (k : ℝ) * ((k : ℝ) - 1) * Ψval ^ (k - 2) * S ^ 2 =
        (k : ℝ) * ((k : ℝ) + 1) * Ψval ^ (k - 2) * S ^ 2 := by
      have hmul : Ψval ^ (k - 1) * (2 / Ψval) = 2 * Ψval ^ (k - 2) := by
        rw [← hdiv]; ring
      linear_combination (k : ℝ) * S ^ 2 * hmul
    have halg2 : (((k : ℝ) + 1) / (k : ℝ)) * (σ1 ^ 2 / σ) =
        (k : ℝ) * ((k : ℝ) + 1) * Ψval ^ (k - 2) * S ^ 2 := by
      simp only [σ1, σ]
      have hσ_ne : Ψval ^ k ≠ 0 := ne_of_gt (pow_pos hΨ k)
      have hsq : ((k : ℝ) * Ψval ^ (k - 1) * S) ^ 2 = (k : ℝ) ^ 2 * (Ψval ^ (k - 2) * Ψval ^ k) * S ^ 2 := by
        rw [← hpow2]; ring
      rw [hsq]
      field_simp [ne_of_gt hk_pos, hσ_ne]
    simp only [σ2]
    linarith

/-- Completing-the-square algebraic lemma used in **Bryan–Ivaki–Scheuer Theorem 2.4** (lines 498–499):
For `k ≥ 1`, `ψ > 0`, `σ > 0`, and any `dψ, dσ : ℝ`:
`2 * dψ * dσ + ((k + 1) / k) * (ψ / σ) * dσ^2 ≥ -(k / (k + 1)) * (dψ^2 / ψ) * σ`. -/
theorem nonhomog_complete_square {k : ℕ} (hk : 1 ≤ k) {ψ σ dψ dσ : ℝ}
    (hψ : 0 < ψ) (hσ : 0 < σ) :
    2 * dψ * dσ + (((k : ℝ) + 1) / (k : ℝ)) * (ψ / σ) * dσ ^ 2 ≥
      -((k : ℝ) / ((k : ℝ) + 1)) * (dψ ^ 2 / ψ) * σ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsq : 0 ≤ (((k : ℝ) + 1) * ψ * dσ + (k : ℝ) * σ * dψ) ^ 2 := sq_nonneg _
  have hden : 0 < (k : ℝ) * ((k : ℝ) + 1) * ψ * σ := by positivity
  have hdiff :
      (2 * dψ * dσ + (((k : ℝ) + 1) / (k : ℝ)) * (ψ / σ) * dσ ^ 2) -
        (-((k : ℝ) / ((k : ℝ) + 1)) * (dψ ^ 2 / ψ) * σ) =
      (((k : ℝ) + 1) * ψ * dσ + (k : ℝ) * σ * dψ) ^ 2 /
        ((k : ℝ) * ((k : ℝ) + 1) * ψ * σ) := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos, ne_of_gt hψ, ne_of_gt hσ]
    ring
  have hnn : 0 ≤ (((k : ℝ) + 1) * ψ * dσ + (k : ℝ) * σ * dψ) ^ 2 /
      ((k : ℝ) * ((k : ℝ) + 1) * ψ * σ) := div_nonneg hsq (le_of_lt hden)
  linarith

/-- Key algebraic identity in **Bryan–Ivaki–Scheuer Theorem 2.2** ($L_p$-Christoffel–Minkowski,
Eq. (2.7), lines 458–460):
For `f = u * s^(q - 1)` (`u > 0, s > 0, q ≠ 0`) with first/second derivatives along `e_m`:
`f_{;mm} - 2 f⁻¹ f_{;m}^2 - τ f =
  -(τ q u + ((q + 1) / q) (u_{;m}^2 / u) - u_{;mm}) s^(q - 1)
  - ((q - 1) / q) (u_{;m} / u + q s_{;m} / s)^2 f
  + τ (q - 1) f s⁻¹ (τ s_{;mm} + s)`
when `τ ∈ {-1, 1}` (so `τ^2 = 1`). -/
theorem lp_cm_identity {τ q u s u1 u2 s1 s2 : ℝ}
    (hτ : τ ^ 2 = 1) (hq : q ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0)
    (sq1 : ℝ) (hsq1 : sq1 ≠ 0) :
    let f := u * sq1
    let f1 := u1 * sq1 + (q - 1) * u * sq1 * (s1 / s)
    let f2 := u2 * sq1 + 2 * (q - 1) * u1 * sq1 * (s1 / s) +
      (q - 1) * u * sq1 * (s2 / s) + (q - 1) * (q - 2) * u * sq1 * (s1 / s) ^ 2
    f2 - 2 * f⁻¹ * f1 ^ 2 - τ * f =
      -(τ * q * u + ((q + 1) / q) * (u1 ^ 2 / u) - u2) * sq1 -
      ((q - 1) / q) * (u1 / u + q * s1 / s) ^ 2 * f +
      τ * (q - 1) * f * s⁻¹ * (τ * s2 + s) := by
  intro f f1 f2
  simp only [f, f1, f2]
  field_simp [hq, hu, hs, hsq1]
  -- Expand with `τ^2 = 1`:
  linear_combination -(q - 1) * q * u ^ 2 * s * s2 * hτ

/-- Convexity of `u^(-1/q)` relation used in **Bryan–Ivaki–Scheuer Theorem 2.2** (line 462):
For `v = u^(-1/q)` (`u > 0, q ≠ 0`),
`τ v_{;mm} + v = (v / (q u)) * (q u - τ (u_{;mm} - ((q + 1)/q) u_{;m}^2 / u))`,
so when `τ = 1, q > 0` or `τ = -1, q < 0`, `τ v_{;mm} + v ≥ 0` implies
`τ q u + ((q + 1) / q) (u_{;m}^2 / u) - u_{;mm} ≥ 0`! -/
theorem lp_cm_convexity_sign {τ q u u1 u2 v : ℝ}
    (hτ : τ = 1 ∧ 0 < q ∨ τ = -1 ∧ q < 0) (hu : 0 < u) (hv : 0 < v)
    (hv2_nonneg : 0 ≤ τ * (-(1 / q) * v * (u2 / u) + (1 / q) * (1 / q + 1) * v * (u1 / u) ^ 2) + v) :
    0 ≤ τ * q * u + ((q + 1) / q) * (u1 ^ 2 / u) - u2 := by
  rcases hτ with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
  · have hq_ne : q ≠ 0 := ne_of_gt hq
    have hfactor :
        1 * (-(1 / q) * v * (u2 / u) + (1 / q) * (1 / q + 1) * v * (u1 / u) ^ 2) + v =
        (v / (q * u)) * (1 * q * u + ((q + 1) / q) * (u1 ^ 2 / u) - u2) := by
      field_simp [hq_ne, ne_of_gt hu]
      ring
    rw [hfactor] at hv2_nonneg
    have hpos : 0 < v / (q * u) := by positivity
    exact nonneg_of_mul_nonneg_right hv2_nonneg hpos
  · have hq_ne : q ≠ 0 := ne_of_lt hq
    have hfactor :
        (-1) * (-(1 / q) * v * (u2 / u) + (1 / q) * (1 / q + 1) * v * (u1 / u) ^ 2) + v =
        (v / ((-q) * u)) * ((-1) * q * u + ((q + 1) / q) * (u1 ^ 2 / u) - u2) := by
      field_simp [hq_ne, ne_of_gt hu]
      ring
    rw [hfactor] at hv2_nonneg
    have hpos : 0 < v / ((-q) * u) := div_pos hv (mul_pos (neg_pos.mpr hq) hu)
    exact nonneg_of_mul_nonneg_right hv2_nonneg hpos

/-- Reciprocal Hessian identity used in **Theorem 1.2 & Theorem 2.5**:
For `f > 0` with `(f⁻¹)_{;mm} = -f⁻² f_{;mm} + 2 f⁻³ f_{;m}^2`,
`f^2 * ((f⁻¹)_{;mm} + τ f⁻¹) = 2 f⁻¹ f_{;m}^2 - f_{;mm} + τ f`. -/
theorem inv_hess_identity {f f1 f2 τ : ℝ} (hf : f ≠ 0) :
    f ^ 2 * (-f⁻¹ ^ 2 * f2 + 2 * f⁻¹ ^ 3 * f1 ^ 2 + τ * f⁻¹) =
      2 * f⁻¹ * f1 ^ 2 - f2 + τ * f := by
  field_simp [hf]
  ring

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

/-- Andrews’ inequality in the orthonormal frame for the equation Ψ(A) = f(x). -/
noncomputable def mkHomogeneousCore {M : Type*} [TopologicalSpace M] {n : ℕ}
    (RM : RiemannianManifold M n) (Γ : CurvatureCone n)
    (Ψ : HomogeneousCurvatureFn n Γ)
    (f : M → ℝ) (df : M → Fin n → ℝ) (d2f : M → Fin n → Fin n → ℝ)
    : PointwiseCurvatureCore RM Γ where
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

end CrtViscosity
