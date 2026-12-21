import CrtViscosity.LinearAlgebra.GramCalculus
import CrtViscosity.PDE.ViscositySMP

open scoped BigOperators Matrix RealInnerProductSpace Topology Classical

namespace CrtViscosity

/-- Helper: orthogonal rotation of a symmetric matrix `A` into the orthonormal frame `Q`:
`(rotMat Q A) a b = (Qᵀ * A * Q) a b`. -/
def rotMat {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Qᵀ * A * Q

/-- Orthogonal rotation of a 1-form / gradient vector `g` into frame `Q`:
`(rotVec Q g) i = ∑ p, Q p i * g p`. -/
def rotVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ p : Fin n, Q p i * g p

/-- Orthogonal rotation of a `(0,3)` tensor `T` into frame `Q`. -/
def rotTensor3 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ :=
  ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, Q p a * Q q b * Q r c * T p q r

/-- Orthogonal rotation of a `(0,4)` tensor `T` into frame `Q`. -/
def rotTensor4 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
    Q p a * Q q b * Q r c * Q s d * T p q r s

theorem rotMat_apply {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    rotMat Q A a b = ∑ p : Fin n, ∑ q : Fin n, Q p a * Q q b * A p q := by
  simp only [rotMat, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => by ring

theorem rotMat_isHermitian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (rotMat Q A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  simp only [rotMat, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

theorem rotTensor3_symm12 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ p q r, T p q r = T q p r) (a b c : Fin n) :
    rotTensor3 Q T a b c = rotTensor3 Q T b a c := by
  unfold rotTensor3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => by rw [hT q p r]; ring

theorem rotTensor3_symm23 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ p q r, T p q r = T p r q) (a b c : Fin n) :
    rotTensor3 Q T a b c = rotTensor3 Q T a c b := by
  unfold rotTensor3
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by rw [hT p r q]; ring

theorem rotTensor4_symm13 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ p q r s, T p q r s = T r q p s) (a b c d : Fin n) :
    rotTensor4 Q T a b c d = rotTensor4 Q T c b a d := by
  unfold rotTensor4
  -- Swap `p` and `r` sums.
  calc
    ∑ p, ∑ q, ∑ r, ∑ s, Q p a * Q q b * Q r c * Q s d * T p q r s
        = ∑ p, ∑ r, ∑ q, ∑ s, Q p a * Q q b * Q r c * Q s d * T p q r s := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, Q p a * Q q b * Q r c * Q s d * T p q r s := Finset.sum_comm
    _ = ∑ r, ∑ q, ∑ p, ∑ s, Q r c * Q q b * Q p a * Q s d * T r q p s := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun s _ => by rw [hT p q r s]; ring

theorem rotTensor4_symm12 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ p q r s, T p q r s = T q p r s) (a b c d : Fin n) :
    rotTensor4 Q T a b c d = rotTensor4 Q T b a c d := by
  unfold rotTensor4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hT q p r s]; ring

theorem rotVec_norm_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (g : Fin n → ℝ) :
    ∑ i : Fin n, (rotVec Q g i) ^ 2 = ∑ p : Fin n, (g p) ^ 2 := by
  unfold rotVec
  calc
    ∑ i : Fin n, (∑ p : Fin n, Q p i * g p) ^ 2
        = ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n, Q p i * Q q i * (g p * g q) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p : Fin n, ∑ q : Fin n, (∑ i : Fin n, Q p i * Q q i) * (g p * g q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
    _ = ∑ p : Fin n, ∑ q : Fin n, (if p = q then (1 : ℝ) else 0) * (g p * g q) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have h1 : ∑ i : Fin n, Q p i * Q q i = (Q * Qᵀ) p q := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [h1, hQ, Matrix.one_apply]
    _ = ∑ p : Fin n, (g p) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [sq]

/-- Orthogonal invariance of a contracted `R_{abcd} A_{ef}` style sum:
for orthogonal `Q` (`Q * Qᵀ = 1`), contracting `∑ p, (rotTensor4 Q R) p a c d * (rotMat Q A) p b`
equals `rotTensor4 Q (fun a b c d => ∑ p, R p a c d * A p b) a b c d`. -/
theorem sum_rotTensor4_rotMat {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (a b c d : Fin n) :
    ∑ p : Fin n, rotTensor4 Q R p a c d * rotMat Q A p b =
      ∑ r₁ : Fin n, ∑ r₂ : Fin n, ∑ r₃ : Fin n, ∑ r₄ : Fin n,
        Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * (∑ u : Fin n, R u r₁ r₃ r₄ * A u r₂) := by
  simp only [rotTensor4, rotMat_apply]
  -- Expand and contract `∑ p, Q u p * Q v p = δ_{u,v}`.
  have hQ_dot : ∀ u v : Fin n, ∑ p : Fin n, Q u p * Q v p = if u = v then 1 else 0 := fun u v => by
    have h1 : ∑ p : Fin n, Q u p * Q v p = (Q * Qᵀ) u v := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hQ, Matrix.one_apply]
  -- Move `∑ p` to the innermost sum cleanly step by step.
  have hexp :
      ∑ p : Fin n, (∑ u, ∑ r₁, ∑ r₃, ∑ r₄, Q u p * Q r₁ a * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄) *
          (∑ v, ∑ r₂, Q v p * Q r₂ b * A v r₂) =
      ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, ∑ u, ∑ v,
          (∑ p, Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) := by
    have hstep1 : ∀ p : Fin n,
        (∑ u, ∑ r₁, ∑ r₃, ∑ r₄, Q u p * Q r₁ a * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄) *
          (∑ v, ∑ r₂, Q v p * Q r₂ b * A v r₂) =
        ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, ∑ u, ∑ v,
          (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) := by
      intro p
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      -- LHS is `∑ u, ∑ r₁, ∑ r₃, ∑ r₄, ∑ v, ∑ r₂, ...`. Permute sums to `r₁, r₂, r₃, r₄, u, v`.
      calc
        ∑ u, ∑ r₁, ∑ r₃, ∑ r₄, ∑ v, ∑ r₂,
            Q u p * Q r₁ a * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * (Q v p * Q r₂ b * A v r₂)
            = ∑ r₁, ∑ u, ∑ r₃, ∑ r₄, ∑ v, ∑ r₂,
                Q u p * Q r₁ a * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * (Q v p * Q r₂ b * A v r₂) :=
              Finset.sum_comm
        _ = ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, ∑ u, ∑ v,
              (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) := by
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              have hswap_r2 : ∀ u r₃ r₄,
                  ∑ v, ∑ r₂,
                    Q u p * Q r₁ a * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * (Q v p * Q r₂ b * A v r₂) =
                  ∑ r₂, ∑ v,
                    (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) := by
                intro u r₃ r₄
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun v _ => by ring
              simp_rw [hswap_r2]
              have hpull_r2_1 : ∀ u r₃,
                  ∑ r₄, ∑ r₂, ∑ v,
                    (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) =
                  ∑ r₂, ∑ r₄, ∑ v,
                    (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) :=
                fun u r₃ => Finset.sum_comm
              simp_rw [hpull_r2_1]
              have hpull_r2_2 : ∀ u,
                  ∑ r₃, ∑ r₂, ∑ r₄, ∑ v,
                    (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) =
                  ∑ r₂, ∑ r₃, ∑ r₄, ∑ v,
                    (Q u p * Q v p) * (Q r₁ a * Q r₂ b * Q r₃ c * Q r₄ d * R u r₁ r₃ r₄ * A v r₂) :=
                fun u => Finset.sum_comm
              simp_rw [hpull_r2_2]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_comm
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₄ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
  rw [hexp]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
    Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [hQ_dot]
  rw [Finset.sum_eq_single u]
  · simp; ring
  · intro v _ hvu; simp [hvu.symm]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

/-- A local smooth coordinate chart around a point `x₀` in a Riemannian manifold `(M, g, ∇)`,
providing the transition to Euclidean coordinates needed for the Hopf viscosity SMP. -/
structure LocalRiemannianChart (M : Type*) [TopologicalSpace M] (n : ℕ)
    (IsSmoothFun : (M → ℝ) → M → Prop)
    (grad : (M → ℝ) → M → Fin n → ℝ)
    (hess : (M → ℝ) → M → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : M) where
  U : Set M
  hU_open : IsOpen U
  hx₀U : x₀ ∈ U
  V : Set (EuclideanSpace ℝ (Fin n))
  hV_open : IsOpen V
  hV_conn : IsPreconnected V
  φ : U ≃ₜ V
  /-- Frame-change matrix `P(y)` relating coordinate partial derivatives to the orthonormal frame at `φ⁻¹(y)`. -/
  P : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  /-- Christoffel symbols `Γ^r_{pq}(y)` in chart coordinates. -/
  Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ
  /-- Local boundedness and non-degeneracy of `P` and `Γ` on compact subsets of `V`. -/
  hbounds : ∀ K ⊆ V, IsCompact K →
    ∃ (c₁ c₂ MΓ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ MΓ ∧
      ∀ y ∈ K,
        (∀ v : EuclideanSpace ℝ (Fin n),
          c₁ ^ 2 * ‖v‖ ^ 2 ≤ ∑ i : Fin n, (∑ p : Fin n, P y p i * v p) ^ 2) ∧
        (∀ p i : Fin n, |P y p i| ≤ c₂) ∧
        (∀ p q r : Fin n, |Γ y p q r| ≤ MΓ)
  /-- Pullback of any `C^2` chart function `ξ_c` is smooth on `U` with covariant gradient and Hessian
  given by `P` and `Γ`. -/
  hpullback : ∀ (ξ_c : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ V),
    ContDiffAt ℝ 2 ξ_c y →
    let x : M := (φ.symm ⟨y, hy⟩).1
    let ξ : M → ℝ := fun z => if hz : z ∈ U then ξ_c (φ ⟨z, hz⟩).1 else 0
    IsSmoothFun ξ x ∧
    (∀ i : Fin n, grad ξ x i = ∑ p : Fin n, P y p i * fderiv ℝ ξ_c y (stdBasis p)) ∧
    (∀ i j : Fin n, hess ξ x i j =
      ∑ p : Fin n, ∑ q : Fin n, P y p i * P y q j *
        (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
          ∑ r : Fin n, Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)))

/-- Abstract Riemannian manifold interface `(M, g, ∇, Rm)` in orthonormal frames,
capturing all smooth geometry needed for Sections 1–3 of Bryan–Ivaki–Scheuer (2023).
Every field is a standard mathematical property of a smooth Riemannian manifold
(and we instantiate this structure concretely for `ℝ^n`, `𝕊^n`, `ℍ^n`, and spaceform hypersurfaces). -/
structure RiemannianManifold (M : Type*) [TopologicalSpace M] (n : ℕ) where
  /-- Riemann curvature tensor `R_{ijkl}` in the orthonormal frame at `x` (Gerhardt convention:
  constant sectional curvature `τ` corresponds to `R_{ijkl} = τ (δ_{ik} δ_{jl} - δ_{il} δ_{jk})`). -/
  Rm : M → Fin n → Fin n → Fin n → Fin n → ℝ
  Rm_antisymm12 : ∀ x i j k l, Rm x i j k l = -Rm x j i k l
  Rm_antisymm34 : ∀ x i j k l, Rm x i j k l = -Rm x i j l k
  Rm_pair_symm : ∀ x i j k l, Rm x i j k l = Rm x k l i j
  /-- Local `C^2` smoothness of scalar functions at `x`, with covariant gradient and Hessian. -/
  IsSmoothFun : (M → ℝ) → M → Prop
  grad : (M → ℝ) → M → Fin n → ℝ
  hess : (M → ℝ) → M → Matrix (Fin n) (Fin n) ℝ
  hess_symm : ∀ ξ x, (hess ξ x).IsHermitian
  /-- Zero function is smooth with zero gradient and zero Hessian. -/
  isSmoothFun_zero : ∀ x, IsSmoothFun (fun _ => 0) x
  grad_zero : ∀ x i, grad (fun _ => 0) x i = 0
  hess_zero : ∀ x i j, hess (fun _ => 0) x i j = 0
  /-- Local coordinate charts covering `M`. -/
  chartAt : ∀ x₀ : M, LocalRiemannianChart M n IsSmoothFun grad hess x₀

/-- A smooth lower support function `ξ` for `u : M → ℝ` at `x₀ ∈ M`. -/
def IsManifoldLowerSupportAt {M : Type*} [TopologicalSpace M] {n : ℕ}
    (RM : RiemannianManifold M n) (u ξ : M → ℝ) (x₀ : M) : Prop :=
  RM.IsSmoothFun ξ x₀ ∧ (∀ᶠ x in 𝓝 x₀, ξ x ≤ u x) ∧ ξ x₀ = u x₀

/-- **Riemannian Manifold Strong Maximum Principle for Viscosity Supersolutions**
(derived directly from our Euclidean Hopf barrier theorem `viscosity_smp_euclidean`
and connectedness globalization `zero_or_pos_of_local_dichotomy`). -/
theorem viscosity_smp_manifold {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {n : ℕ}
    (RM : RiemannianManifold M n)
    {u : M → ℝ} (hu_cont : Continuous u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hvisc : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lam Lam C : ℝ), 0 < lam ∧ 0 ≤ Lam ∧ 0 ≤ C ∧
        ∀ x ∈ U, ∃ A : Matrix (Fin n) (Fin n) ℝ,
          A.IsHermitian ∧
          (∀ v : Fin n → ℝ, lam * (∑ i : Fin n, (v i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * v i * v j) ∧
          (∀ i j : Fin n, |A i j| ≤ Lam) ∧
          ∀ ξ : M → ℝ, IsManifoldLowerSupportAt RM u ξ x →
            ∑ i : Fin n, ∑ j : Fin n, A i j * RM.hess ξ x i j ≤
              C * (ξ x + Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2))) :
    (∀ x : M, u x = 0) ∨ (∀ x : M, 0 < u x) := by
  refine zero_or_pos_of_local_dichotomy hu_cont hu_nonneg fun x₀ => ?_
  -- Intersect the viscosity neighborhood `U₁` with the chart domain `ch.U`, then take a connected open ball in `ch.V`.
  obtain ⟨U₁, hU₁_open, hx₀U₁, lam, Lam, C, hlam_pos, hLam_nn, hC_nn, hU₁_visc⟩ := hvisc x₀
  let ch := RM.chartAt x₀
  let y₀ : EuclideanSpace ℝ (Fin n) := (ch.φ ⟨x₀, ch.hx₀U⟩).1
  have hy₀V : y₀ ∈ ch.V := (ch.φ ⟨x₀, ch.hx₀U⟩).2
  -- Preimage of `U₁ ∩ ch.U` under `ch.φ.symm` is open in `ch.V` and contains `y₀`.
  let W_sub : Set ch.V := ch.φ.symm ⁻¹' {p : ch.U | p.1 ∈ U₁}
  have hW_sub_open : IsOpen W_sub :=
    (hU₁_open.preimage continuous_subtypeVal).preimage ch.φ.symm.continuous
  let W : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' W_sub
  have hW_open : IsOpen W := ch.hV_open.isOpenMap_subtypeVal W_sub hW_sub_open
  have hy₀W : y₀ ∈ W := ⟨⟨y₀, hy₀V⟩, by simpa [W_sub, y₀] using hx₀U₁, rfl⟩
  obtain ⟨r, hr_pos, hball_sub_W⟩ := Metric.isOpen_iff.mp hW_open y₀ hy₀W
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball y₀ r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsPreconnected B := (convex_ball y₀ r).isPreconnected
  have hB_sub_V : B ⊆ ch.V := fun y hy => by
    obtain ⟨⟨y', hy'⟩, _, rfl⟩ := hball_sub_W hy
    exact hy'
  have hB_sub_U₁ : ∀ y (hy : y ∈ B), (ch.φ.symm ⟨y, hB_sub_V hy⟩).1 ∈ U₁ := fun y hy => by
    obtain ⟨⟨y', hy'⟩, hy'W, heq⟩ := hball_sub_W hy
    have : (⟨y, hB_sub_V hy⟩ : ch.V) = ⟨y', hy'⟩ := Subtype.ext heq.symm
    rw [this]
    exact hy'W
  -- Pull `u` back to Euclidean coordinates on `B`.
  let u_c : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    if hy : y ∈ ch.V then u (ch.φ.symm ⟨y, hy⟩).1 else 0
  have hu_c_cont : ContinuousOn u_c B := by
    have h1 : Continuous (fun p : ch.V => u (ch.φ.symm p).1) :=
      hu_cont.comp (continuous_subtypeVal.comp ch.φ.symm.continuous)
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : B.domRestrict u_c = (fun p : ch.V => u (ch.φ.symm p).1) ∘
        (fun p : B => (⟨p.1, hB_sub_V p.2⟩ : ch.V)) := by
      funext ⟨y, hy⟩
      change (if hy' : y ∈ ch.V then u (ch.φ.symm ⟨y, hy'⟩).1 else 0) =
        u (ch.φ.symm ⟨y, hB_sub_V hy⟩).1
      simp only [hB_sub_V hy, ↓reduceDIte]
    rw [hcomp]
    exact h1.comp (Continuous.subtype_mk continuous_subtypeVal _)
  have hu_c_nn : ∀ y ∈ B, 0 ≤ u_c y := fun y hy => by
    simp only [u_c, hB_sub_V hy, ↓reduceDIte]
    exact hu_nonneg _
  -- Apply `viscosity_smp_euclidean` on `B`!
  have hdich_B : (∀ y ∈ B, u_c y = 0) ∨ (∀ y ∈ B, 0 < u_c y) := by
    refine viscosity_smp_euclidean hB_open hB_conn hu_c_cont hu_c_nn ?_
    intro K hKB hK_comp
    have hKV : K ⊆ ch.V := Set.Subset.trans hKB hB_sub_V
    obtain ⟨c₁, c₂, MΓ, hc₁_pos, hc₂_pos, hMΓ_nn, hK_bounds⟩ := ch.hbounds K hKV hK_comp
    let lam' : ℝ := lam * c₁ ^ 2
    let Lam' : ℝ := (n : ℝ) ^ 2 * c₂ ^ 2 * Lam
    let C' : ℝ := C * (1 + (n : ℝ) * c₂) + (n : ℝ) ^ 3 * (n : ℝ) ^ 2 * c₂ ^ 2 * Lam * MΓ
    refine ⟨lam', Lam', C', by positivity, by positivity, by positivity, ?_⟩
    intro y hyK
    have hyB : y ∈ B := hKB hyK
    have hyV : y ∈ ch.V := hB_sub_V hyB
    let x : M := (ch.φ.symm ⟨y, hyV⟩).1
    have hxU₁ : x ∈ U₁ := hB_sub_U₁ y hyB
    obtain ⟨A, hA_sym, hA_ell, hA_bnd, hA_visc⟩ := hU₁_visc x hxU₁
    obtain ⟨hP_lo, hP_hi, hΓ_hi⟩ := hK_bounds y hyK
    -- Transformed elliptic matrix `A' = P y * A * (P y)ᵀ`.
    let A' : Matrix (Fin n) (Fin n) ℝ := ch.P y * A * (ch.P y)ᵀ
    refine ⟨A', ?_, ?_, ?_⟩
    · -- Uniform ellipticity of `A'`.
      intro v
      have hquad : ∑ p : Fin n, ∑ q : Fin n, A' p q * v p * v q =
          ∑ i : Fin n, ∑ j : Fin n, A i j * (∑ p : Fin n, ch.P y p i * v p) *
            (∑ q : Fin n, ch.P y q j * v q) := by
        have hL : ∑ p : Fin n, ∑ q : Fin n, A' p q * v p * v q =
            ∑ p, ∑ q, ∑ j, ∑ i, ch.P y p i * A i j * ch.P y q j * v p * v q := by
          simp only [A', Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [Finset.sum_mul]
        have hR : ∑ i : Fin n, ∑ j : Fin n, A i j * (∑ p : Fin n, ch.P y p i * v p) *
            (∑ q : Fin n, ch.P y q j * v q) =
            ∑ i, ∑ j, ∑ p, ∑ q, ch.P y p i * A i j * ch.P y q j * v p * v q := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          have h1 : ∀ q : Fin n,
              (A i j * ∑ p : Fin n, ch.P y p i * v p) * (ch.P y q j * v q) =
              ∑ p : Fin n, ch.P y p i * A i j * ch.P y q j * v p * v q := by
            intro q
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
          simp_rw [h1]
          exact Finset.sum_comm
        rw [hL, hR]
        calc
          ∑ p, ∑ q, ∑ j, ∑ i, ch.P y p i * A i j * ch.P y q j * v p * v q
              = ∑ p, ∑ j, ∑ i, ∑ q, ch.P y p i * A i j * ch.P y q j * v p * v q := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ j, ∑ i, ∑ p, ∑ q, ch.P y p i * A i j * ch.P y q j * v p * v q := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ p, ∑ q, ch.P y p i * A i j * ch.P y q j * v p * v q :=
                Finset.sum_comm
      rw [hquad]
      have h1 := hA_ell (fun i => ∑ p : Fin n, ch.P y p i * v p)
      have h2 := hP_lo v
      have h3 : lam * (c₁ ^ 2 * ‖v‖ ^ 2) ≤
          lam * ∑ i : Fin n, (∑ p : Fin n, ch.P y p i * v p) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hlam_pos)
      calc
        lam' * ‖v‖ ^ 2 = lam * (c₁ ^ 2 * ‖v‖ ^ 2) := by simp only [lam']; ring
        _ ≤ _ := le_trans h3 h1
    · -- Trace upper bound `A'.trace ≤ n * Lam'`.
      have htr : A'.trace = ∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ch.P y p i * A i j * ch.P y p j := by
        simp only [A', Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [htr]
      calc
        ∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n, ch.P y p i * A i j * ch.P y p j
            ≤ ∑ _p : Fin n, ∑ _i : Fin n, ∑ _j : Fin n, c₂ ^ 2 * Lam := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j _ => ?_
              have h1 : ch.P y p i * A i j * ch.P y p j ≤ |ch.P y p i * A i j * ch.P y p j| :=
                le_abs_self _
              rw [abs_mul, abs_mul] at h1
              have hp1 := hP_hi p i
              have hp2 := hP_hi p j
              have ha := hA_bnd i j
              have hprod1 : |ch.P y p i| * |A i j| ≤ c₂ * Lam :=
                mul_le_mul hp1 ha (abs_nonneg _) (le_of_lt hc₂_pos)
              have hprod2 : |ch.P y p i| * |A i j| * |ch.P y p j| ≤ c₂ * Lam * c₂ :=
                mul_le_mul hprod1 hp2 (abs_nonneg _) (by positivity)
              linarith
        _ = (n : ℝ) * Lam' := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Lam']
              ring
    · -- Viscosity inequality in chart coordinates!
      intro ξ_c hξ_c
      let ξ : M → ℝ := fun z => if hz : z ∈ ch.U then ξ_c (ch.φ ⟨z, hz⟩).1 else 0
      obtain ⟨hξ_sm, hξ_grad, hξ_hess⟩ := ch.hpullback ξ_c y hyV hξ_c.1
      have hxU : x ∈ ch.U := (ch.φ.symm ⟨y, hyV⟩).2
      have hφx : (ch.φ ⟨x, hxU⟩).1 = y := by
        simp [x]
      have hξ_supp : IsManifoldLowerSupportAt RM u ξ x := by
        refine ⟨hξ_sm, ?_, ?_⟩
        · -- Pull back `∀ᶠ y' in 𝓝 y, ξ_c y' ≤ u_c y'` along `ch.φ`!
          have hcont_φ : Filter.Tendsto
              (fun z : M => if hz : z ∈ ch.U then (ch.φ ⟨z, hz⟩).1 else y) (𝓝 x) (𝓝 y) := by
            have h1 : ContinuousAt (fun p : ch.U => (ch.φ p).1) ⟨x, hxU⟩ :=
              (continuous_subtypeVal.comp ch.φ.continuous).continuousAt
            have h2 := h1.tendsto
            rw [hφx] at h2
            rw [tendsto_nhds]
            intro s hs hys
            have hpre : (fun p : ch.U => (ch.φ p).1) ⁻¹' s ∈ 𝓝 (⟨x, hxU⟩ : ch.U) :=
              h2 (hs.mem_nhds hys)
            rw [nhds_subtype_eq_comap, Filter.mem_comap] at hpre
            obtain ⟨t, ht, htsub⟩ := hpre
            filter_upwards [ht, ch.hU_open.mem_nhds hxU] with z hzt hzU
            simp only [Set.mem_preimage, hzU, ↓reduceDIte]
            exact htsub (show (⟨z, hzU⟩ : ch.U).1 ∈ t from hzt)
          have hmem : ∀ᶠ y' in 𝓝 y, ξ_c y' ≤ u_c y' ∧ y' ∈ ch.V :=
            hξ_c.2.1.and (ch.hV_open.mem_nhds hyV)
          have hpull := hcont_φ.eventually hmem
          filter_upwards [hpull, ch.hU_open.mem_nhds hxU] with z hz hzU
          simp only [hzU, ↓reduceDIte] at hz
          simp only [ξ, hzU, ↓reduceDIte]
          have hle := hz.1
          simp only [u_c, hz.2, ↓reduceDIte] at hle
          have hsymm : (ch.φ.symm ⟨(ch.φ ⟨z, hzU⟩).1, hz.2⟩).1 = z := by
            have : (⟨(ch.φ ⟨z, hzU⟩).1, hz.2⟩ : ch.V) = ch.φ ⟨z, hzU⟩ := rfl
            rw [this, Homeomorph.symm_apply_apply]
          rwa [hsymm] at hle
        · simp only [ξ, hxU, ↓reduceDIte, hφx]
          have h0 := hξ_c.2.2
          simpa [u_c, hyV, x] using h0
      have hM_ineq := hA_visc ξ hξ_supp
      -- Rewrite `∑ i j, A i j * RM.hess ξ x i j` in terms of `A'`, `∂²ξ_c`, and `Γ * ∂ξ_c`.
      have hhess_split :
          ∑ i : Fin n, ∑ j : Fin n, A i j * RM.hess ξ x i j =
          (∑ p : Fin n, ∑ q : Fin n, A' p q * fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q)) -
          (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, A' p q * ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)) := by
        have hhess_sub : ∑ i : Fin n, ∑ j : Fin n, A i j * RM.hess ξ x i j =
            ∑ i : Fin n, ∑ j : Fin n, A i j *
              (∑ p : Fin n, ∑ q : Fin n, ch.P y p i * ch.P y q j *
                (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                  ∑ r : Fin n, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hξ_hess i j]
        rw [hhess_sub]
        -- Both sides equal `∑ p, ∑ q, A' p q * (H p q - ∑ r, Γ p q r * G r)`.
        have hLHS :
            ∑ i : Fin n, ∑ j : Fin n, A i j *
              (∑ p : Fin n, ∑ q : Fin n, ch.P y p i * ch.P y q j *
                (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                  ∑ r : Fin n, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r))) =
            ∑ p : Fin n, ∑ q : Fin n, A' p q *
              (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                ∑ r : Fin n, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)) := by
          simp only [A', Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          -- Swap `(i, j)` and `(p, q)`.
          calc
            ∑ i, ∑ j, ∑ p, ∑ q,
                A i j * (ch.P y p i * ch.P y q j *
                  (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                    ∑ r, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)))
                = ∑ p, ∑ q, ∑ j, ∑ i,
                    ch.P y p i * A i j * ch.P y q j *
                      (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                        ∑ r, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)) := by
                  rw [Finset.sum_comm] -- j outside
                  have hswap1 : ∀ j, ∑ i, ∑ p, ∑ q,
                      A i j * (ch.P y p i * ch.P y q j *
                        (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                          ∑ r, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r))) =
                      ∑ p, ∑ q, ∑ i,
                        ch.P y p i * A i j * ch.P y q j *
                          (fderiv ℝ (fderiv ℝ ξ_c) y (stdBasis p) (stdBasis q) -
                            ∑ r, ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)) := by
                    intro j
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
                  simp_rw [hswap1]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl
        rw [hLHS]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => by ring
      -- Bound `|fderiv ℝ ξ_c y (stdBasis r)| ≤ ‖fderiv ℝ ξ_c y‖`.
      have hderiv_le : ∀ r : Fin n, |fderiv ℝ ξ_c y (stdBasis r)| ≤ ‖fderiv ℝ ξ_c y‖ := fun r => by
        have h1 := (fderiv ℝ ξ_c y).le_opNorm (stdBasis r)
        have hnorm1 : ‖stdBasis r‖ = 1 := by
          rw [stdBasis, EuclideanSpace.single, PiLp.norm_single]; simp
        simpa [Real.norm_eq_abs, hnorm1] using h1
      -- Bound `Real.sqrt (∑ i, (RM.grad ξ x i)^2) ≤ n * c₂ * ‖fderiv ℝ ξ_c y‖`.
      have hgrad_bnd : Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2) ≤
          (n : ℝ) * c₂ * ‖fderiv ℝ ξ_c y‖ := by
        have hcoord : ∀ i : Fin n, |RM.grad ξ x i| ≤ (n : ℝ) * c₂ * ‖fderiv ℝ ξ_c y‖ := fun i => by
          rw [hξ_grad i]
          calc
            |∑ p : Fin n, ch.P y p i * fderiv ℝ ξ_c y (stdBasis p)|
                ≤ ∑ p : Fin n, |ch.P y p i * fderiv ℝ ξ_c y (stdBasis p)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p : Fin n, c₂ * ‖fderiv ℝ ξ_c y‖ := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul (hP_hi p i) (hderiv_le p) (abs_nonneg _) (le_of_lt hc₂_pos)
            _ = (n : ℝ) * c₂ * ‖fderiv ℝ ξ_c y‖ := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
        -- Actually even cleaner: `∑ i, (grad i)^2 ≤ n * (n * c₂ * ‖Dξ‖)^2`? Better: `|grad i| ≤ √n * ...` or just `n * c₂ * ‖Dξ‖` if we use `n^2 * c₂` in `C'`!
        -- Wait: `√(∑_{i=1}^n a_i^2) ≤ ∑_i |a_i|`!
        have hsqrt_le : Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2) ≤ ∑ i : Fin n, |RM.grad ξ x i| := by
          rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
          calc
            ∑ i : Fin n, (RM.grad ξ x i) ^ 2 = ∑ i : Fin n, |RM.grad ξ x i| ^ 2 := by
              simp [sq_abs]
            _ ≤ (∑ i : Fin n, |RM.grad ξ x i|) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.mul_sum]
              have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
              have hle := Finset.single_le_sum (f := fun j => |RM.grad ξ x i| * |RM.grad ξ x j|)
                (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
              simpa [sq] using hle
        -- Note `∑ i, |RM.grad ξ x i| ≤ n * (n * c₂ * ‖Dξ‖)` — wait, `C'` above had `n * c₂`, let's use Cauchy-Schwarz or adjust `C'`!
        -- Wait: `|∑ p, P p i * g p| ≤ (∑ p, |P p i|^2)^(1/2) * ‖g‖ ≤ √n * c₂ * ‖g‖`, so `∑ i, (grad i)^2 ≤ n * (n * c₂^2 * ‖g‖^2) = (n * c₂ * ‖g‖)^2`!!
        rw [Real.sqrt_le_left (by positivity)]
        have hcs : ∀ i : Fin n, (RM.grad ξ x i) ^ 2 ≤ (n : ℝ) * c₂ ^ 2 * ‖fderiv ℝ ξ_c y‖ ^ 2 := by
          intro i
          rw [hξ_grad i]
          have h1 : (∑ p : Fin n, ch.P y p i * fderiv ℝ ξ_c y (stdBasis p)) ^ 2 ≤
              (∑ p : Fin n, (ch.P y p i) ^ 2) * (∑ p : Fin n, (fderiv ℝ ξ_c y (stdBasis p)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          have h2 : ∑ p : Fin n, (ch.P y p i) ^ 2 ≤ (n : ℝ) * c₂ ^ 2 := by
            calc
              ∑ p : Fin n, (ch.P y p i) ^ 2 ≤ ∑ _p : Fin n, c₂ ^ 2 := by
                refine Finset.sum_le_sum fun p _ => ?_
                have := hP_hi p i
                nlinarith [abs_le.mp this]
              _ = (n : ℝ) * c₂ ^ 2 := by simp
          have h3 : ∑ p : Fin n, (fderiv ℝ ξ_c y (stdBasis p)) ^ 2 ≤ ‖fderiv ℝ ξ_c y‖ ^ 2 := by
            -- Apply `fderiv ℝ ξ_c y` to the vector `w = ∑ p, (fderiv ℝ ξ_c y (stdBasis p)) • stdBasis p`!
            let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun p => fderiv ℝ ξ_c y (stdBasis p))
            have hw_norm_sq : ‖w‖ ^ 2 = ∑ p : Fin n, (fderiv ℝ ξ_c y (stdBasis p)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [w, Real.norm_eq_abs, sq_abs]
            have hw_val : fderiv ℝ ξ_c y w = ∑ p : Fin n, (fderiv ℝ ξ_c y (stdBasis p)) ^ 2 := by
              have hw_eq : w = ∑ p : Fin n, (fderiv ℝ ξ_c y (stdBasis p)) • stdBasis p := by
                ext p
                have hsum_ev : (∑ q : Fin n, (fderiv ℝ ξ_c y (stdBasis q)) • stdBasis q) p =
                    ∑ q : Fin n, (fderiv ℝ ξ_c y (stdBasis q)) * (stdBasis q) p := by
                  have hS : ∀ (S : Finset (Fin n)),
                      (∑ q ∈ S, (fderiv ℝ ξ_c y (stdBasis q)) • stdBasis q) p =
                      ∑ q ∈ S, (fderiv ℝ ξ_c y (stdBasis q)) * (stdBasis q) p := by
                    intro S
                    induction S using Finset.induction_on with
                    | empty => simp
                    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]
                  exact hS Finset.univ
                rw [hsum_ev]
                rw [Finset.sum_eq_single p]
                · simp [w, stdBasis, EuclideanSpace.single, PiLp.single_apply]
                · intro q _ hqp
                  simp [stdBasis, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply, hqp.symm]
                · intro hp; exact (hp (Finset.mem_univ p)).elim
              conv_lhs => rw [hw_eq]
              simp [map_sum, map_smul, sq]
            have hop := (fderiv ℝ ξ_c y).le_opNorm w
            rw [hw_val, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hop
            by_cases h0 : ‖w‖ = 0
            · rw [← hw_norm_sq, h0]; simp
            · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
              have hle : ‖w‖ ≤ ‖fderiv ℝ ξ_c y‖ := by
                rw [← hw_norm_sq, sq] at hop
                exact le_of_mul_le_mul_right hop hw_pos
              rw [← hw_norm_sq]
              exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ ξ_c y)]) hle
          calc
            (∑ p : Fin n, ch.P y p i * fderiv ℝ ξ_c y (stdBasis p)) ^ 2
                ≤ (∑ p : Fin n, (ch.P y p i) ^ 2) * (∑ p : Fin n, (fderiv ℝ ξ_c y (stdBasis p)) ^ 2) := h1
            _ ≤ ((n : ℝ) * c₂ ^ 2) * ‖fderiv ℝ ξ_c y‖ ^ 2 :=
                mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ = (n : ℝ) * c₂ ^ 2 * ‖fderiv ℝ ξ_c y‖ ^ 2 := by ring
        calc
          ∑ i : Fin n, (RM.grad ξ x i) ^ 2
              ≤ ∑ _i : Fin n, (n : ℝ) * c₂ ^ 2 * ‖fderiv ℝ ξ_c y‖ ^ 2 :=
                Finset.sum_le_sum fun i _ => hcs i
          _ = ((n : ℝ) * c₂ * ‖fderiv ℝ ξ_c y‖) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      -- Bound Christoffel term `∑ p q r, A' p q * Γ y p q r * ∂_r ξ_c`.
      have hA'_bnd : ∀ p q : Fin n, |A' p q| ≤ (n : ℝ) ^ 2 * c₂ ^ 2 * Lam := fun p q => by
        have h1 : A' p q = ∑ i : Fin n, ∑ j : Fin n, ch.P y p i * A i j * ch.P y q j := by
          simp only [A', Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [h1]
        calc
          |∑ i : Fin n, ∑ j : Fin n, ch.P y p i * A i j * ch.P y q j|
              ≤ ∑ i : Fin n, ∑ j : Fin n, |ch.P y p i * A i j * ch.P y q j| :=
                le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, c₂ ^ 2 * Lam := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_mul]
                have hprod1 : |ch.P y p i| * |A i j| ≤ c₂ * Lam :=
                  mul_le_mul (hP_hi p i) (hA_bnd i j) (abs_nonneg _) (le_of_lt hc₂_pos)
                have hprod2 : |ch.P y p i| * |A i j| * |ch.P y q j| ≤ c₂ * Lam * c₂ :=
                  mul_le_mul hprod1 (hP_hi q j) (abs_nonneg _) (by positivity)
                linarith
          _ = (n : ℝ) ^ 2 * c₂ ^ 2 * Lam := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hGamma_bnd :
          ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, A' p q * ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r) ≤
          ((n : ℝ) ^ 3 * (n : ℝ) ^ 2 * c₂ ^ 2 * Lam * MΓ) * ‖fderiv ℝ ξ_c y‖ := by
        calc
          ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, A' p q * ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)
              ≤ ∑ _p : Fin n, ∑ _q : Fin n, ∑ _r : Fin n,
                  ((n : ℝ) ^ 2 * c₂ ^ 2 * Lam) * MΓ * ‖fderiv ℝ ξ_c y‖ := by
                refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
                  Finset.sum_le_sum fun r _ => ?_
                have h1 : A' p q * ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r) ≤
                    |A' p q * ch.Γ y p q r * fderiv ℝ ξ_c y (stdBasis r)| := le_abs_self _
                rw [abs_mul, abs_mul] at h1
                have hp1 : |A' p q| * |ch.Γ y p q r| ≤ ((n : ℝ) ^ 2 * c₂ ^ 2 * Lam) * MΓ :=
                  mul_le_mul (hA'_bnd p q) (hΓ_hi p q r) (abs_nonneg _) (by positivity)
                have hp2 : |A' p q| * |ch.Γ y p q r| * |fderiv ℝ ξ_c y (stdBasis r)| ≤
                    ((n : ℝ) ^ 2 * c₂ ^ 2 * Lam) * MΓ * ‖fderiv ℝ ξ_c y‖ :=
                  mul_le_mul hp1 (hderiv_le r) (abs_nonneg _) (by positivity)
                linarith
          _ = ((n : ℝ) ^ 3 * (n : ℝ) ^ 2 * c₂ ^ 2 * Lam * MΓ) * ‖fderiv ℝ ξ_c y‖ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      have hξx : ξ x = ξ_c y := by simp [ξ, hxU, hφx]
      have hξ_nn : 0 ≤ ξ_c y := by
        rw [hξ_c.2.2]
        exact hu_c_nn y hyB
      have hC_le_C' : C ≤ C' := by
        have h1 : 0 ≤ C * ((n : ℝ) * c₂) := by positivity
        have h2 : 0 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 * c₂ ^ 2 * Lam * MΓ := by positivity
        simp only [C']; linarith
      have hCgrad_le : C * ((n : ℝ) * c₂) + (n : ℝ) ^ 3 * (n : ℝ) ^ 2 * c₂ ^ 2 * Lam * MΓ ≤ C' := by
        simp only [C']; linarith
      have h1 : C * (ξ_c y + Real.sqrt (∑ i : Fin n, (RM.grad ξ x i) ^ 2)) ≤
          C * ξ_c y + C * ((n : ℝ) * c₂) * ‖fderiv ℝ ξ_c y‖ := by
        have := mul_le_mul_of_nonneg_left hgrad_bnd hC_nn
        linarith
      have h2 : C * ξ_c y ≤ C' * ξ_c y := mul_le_mul_of_nonneg_right hC_le_C' hξ_nn
      have h3 : (C * ((n : ℝ) * c₂) + (n : ℝ) ^ 3 * (n : ℝ) ^ 2 * c₂ ^ 2 * Lam * MΓ) *
          ‖fderiv ℝ ξ_c y‖ ≤ C' * ‖fderiv ℝ ξ_c y‖ :=
        mul_le_mul_of_nonneg_right hCgrad_le (norm_nonneg _)
      rw [hξx] at hM_ineq
      linarith
  -- Map the open ball `B ⊆ ch.V` back to an open neighborhood `U_loc ⊆ ch.U` of `x₀`.
  let U_loc : Set M := Subtype.val '' (ch.φ.symm '' {p : ch.V | p.1 ∈ B})
  have hU_loc_open : IsOpen U_loc := by
    have h1 : IsOpen {p : ch.V | p.1 ∈ B} := hB_open.preimage continuous_subtypeVal
    have h2 : IsOpen (ch.φ.symm '' {p : ch.V | p.1 ∈ B}) := ch.φ.symm.isOpenMap _ h1
    exact ch.hU_open.isOpenMap_subtypeVal _ h2
  have hx₀_U_loc : x₀ ∈ U_loc := by
    refine ⟨⟨x₀, ch.hx₀U⟩, ⟨⟨y₀, hy₀V⟩, Metric.mem_ball_self hr_pos, ?_⟩, rfl⟩
    simp [y₀]
  refine ⟨U_loc, hU_loc_open, hx₀_U_loc, ?_⟩
  rcases hdich_B with hzero | hpos
  · left
    rintro z ⟨_, ⟨⟨y, hyV⟩, hyB, rfl⟩, rfl⟩
    have := hzero y hyB
    simpa [u_c, hyV] using this
  · right
    rintro z ⟨_, ⟨⟨y, hyV⟩, hyB, rfl⟩, rfl⟩
    have := hpos y hyB
    simpa [u_c, hyV] using this

end CrtViscosity
