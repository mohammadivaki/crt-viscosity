import CrtViscosity.CRT.SmoothPDE
import CrtViscosity.CRT.SmoothLocal

/-!
# Theorems 3.4 and 1.6 for smooth pointwise curvature functions

The lower bound for the curvature-adjusted modulus in Theorem 1.6
is assumed on every relatively compact open set. We use it locally
in unit eigendirections of α.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

private lemma local_bound_of_relativelyCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] {P : ℝ → X → Prop}
    (h : ∀ Ω : Set X, IsOpen Ω → IsCompact (closure Ω) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω, P c x)
    (x₀ : X) : ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ U, P c x := by
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x₀
  have hc : IsCompact (closure (interior K)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed)
  obtain ⟨c, hpos, hb⟩ := h (interior K) isOpen_interior hc
  exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hx, c, hpos.le, hb⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} (hn : Module.finrank ℝ E = n) {Γ : CurvatureCone n}

/-- Local viscosity inequality and ellipticity bounds for Theorem 3.4. -/
theorem theorem_3_4_viscosity_inequality_smooth_local {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (F : SmoothPointwiseCurvatureFn I M n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (homega : ∀ Ω : Set M, IsOpen Ω → IsCompact (closure Ω) →
      ∃ cω : ℝ, 0 < cω ∧ ∀ x ∈ Ω, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaFCore (F.toCore hn) ((α.toSmoothSymTensor I hn).val x) Q x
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
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have h34 := theorem_3_4_viscosity_inequality_core hm1 hmn (F.toCore hn) (α.toSmoothSymTensor I hn)
    (hcod.toIsCodazzi I hn)
    (fun x => (α.posSemidef_val_iff I hn x).mp (hpsd x))
    hadm (smooth_pointwise_local_bounds I hn F α hadm)
    (smooth_pointwise_pde_deriv2 I hn F α hadm hpde) (local_bound_of_relativelyCompact homega)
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
      have h := (F.toCore hn).dA_symm ((α.toSmoothSymTensor I hn).val x) x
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

/-- Theorem 3.4. The viscosity inequality holds with a single constant
on each relatively compact set. -/
theorem theorem_3_4_viscosity_inequality_smooth {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (F : SmoothPointwiseCurvatureFn I M n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (homega : ∀ Ω : Set M, IsOpen Ω → IsCompact (closure Ω) →
      ∃ cω : ℝ, 0 < cω ∧ ∀ x ∈ Ω, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaFCore (F.toCore hn) ((α.toSmoothSymTensor I hn).val x) Q x
            (fun a b => rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) k k a) ^ 2)))
    (hker : ∀ x, m - 1 ≤ Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap)) :
    ∀ Ω : Set M, IsCompact (closure Ω) →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ Ω, ∀ ξ : M → ℝ,
        ContMDiffAt I 𝓘(ℝ) 2 ξ x →
        ξ x = subtrace m ((α.toSmoothSymTensor I hn).val x) →
        (∀ᶠ y in 𝓝 x, ξ y ≤ subtrace m ((α.toSmoothSymTensor I hn).val y)) →
        ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j *
            hessian I ξ x (tangentBasisAt I hn x i) (tangentBasisAt I hn x j) ≤
          c * (ξ x + ‖mgradient I ξ x‖) := by
  intro Ω hΩ
  choose U hU hmem lamF LamF c hlamF hLamF hc hlocal using
    theorem_3_4_viscosity_inequality_smooth_local I hn hm1 hmn F α
      hcod hpsd hadm hpde homega hker
  have hcover : closure Ω ⊆ ⋃ y, U y := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨s, hs⟩ := hΩ.elim_finite_subcover U hU hcover
  refine ⟨∑ y ∈ s, c y, Finset.sum_nonneg (fun y _ => hc y), ?_⟩
  intro x hx ξ hsm heq hle
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
  have hξ : 0 ≤ ξ x := by
    rw [heq]
    exact posSemidef_subtrace_nonneg ((α.posSemidef_val_iff I hn x).mp (hpsd x)) m
  have hcy : c y ≤ ∑ z ∈ s, c z := Finset.single_le_sum (fun z _ => hc z) hy
  exact ((hlocal y x hxy).2.2 ξ hsm heq hle).trans
    (mul_le_mul_of_nonneg_right hcy (add_nonneg hξ (norm_nonneg _)))

/-- The local form of the lower bound suffices for Theorem 1.6. -/
theorem theorem_1_6_nonhomogeneous_crt_riemannian_local [ConnectedSpace M]
    (F : SmoothPointwiseCurvatureFn I M n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (homega : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ cω : ℝ, 0 ≤ cω ∧ ∀ x ∈ U, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaFCore (F.toCore hn) ((α.toSmoothSymTensor I hn).val x) Q x
            (fun a b => rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) k k a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (α.toFun y).toLinearMap) := by
  intro x y
  rw [α.finrank_ker_eq I hn x, α.finrank_ker_eq I hn y]
  exact theorem_1_5_nonhomogeneous_crt_core (F.toCore hn) (α.toSmoothSymTensor I hn)
    (hcod.toIsCodazzi I hn)
    (fun z => (α.posSemidef_val_iff I hn z).mp (hpsd z))
    hadm (smooth_pointwise_local_bounds I hn F α hadm)
    (smooth_pointwise_pde_deriv2 I hn F α hadm hpde) homega x y

/-- Theorem 1.6. The kernel of a nonnegative Codazzi tensor satisfying the
equation and the lower bound on the curvature-adjusted modulus has constant
dimension on a connected Riemannian manifold. -/
theorem theorem_1_6_nonhomogeneous_crt_riemannian [ConnectedSpace M]
    (F : SmoothPointwiseCurvatureFn I M n Γ)
    (α : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I α)
    (hpsd : ∀ x v, 0 ≤ α.toFun x v v)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (homega : ∀ Ω : Set M, IsOpen Ω → IsCompact (closure Ω) →
      ∃ cω : ℝ, 0 < cω ∧ ∀ x ∈ Ω, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → rotMat Q ((α.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam →
        ∀ k : Fin n,
          omegaFCore (F.toCore hn) ((α.toSmoothSymTensor I hn).val x) Q x
            (fun a b => rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) a b k) k ≥
            -cω * (lam k + Real.sqrt (∑ a : Fin n,
              (rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) k k a) ^ 2))) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker (α.toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (α.toFun y).toLinearMap) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  exact theorem_1_6_nonhomogeneous_crt_riemannian_local I hn F α hcod hpsd hadm hpde
    (local_bound_of_relativelyCompact homega)

end CrtViscosity
