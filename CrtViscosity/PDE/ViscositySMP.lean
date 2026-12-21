import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Connected.Basic

open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace CrtViscosity

/-- `ξ` is a `C^2` lower support function for `u` at `x₀`. -/
def IsLowerSupportAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u ξ : E → ℝ) (x₀ : E) : Prop :=
  ContDiffAt ℝ 2 ξ x₀ ∧ (∀ᶠ x in 𝓝 x₀, ξ x ≤ u x) ∧ ξ x₀ = u x₀

/-- Standard orthonormal basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdBasis {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

theorem inner_stdBasis_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, stdBasis i⟫ = v i := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

theorem inner_stdBasis_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪stdBasis i, v⟫ = v i := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

theorem inner_stdBasis_stdBasis {n : ℕ} (i j : Fin n) :
    ⟪stdBasis i, stdBasis j⟫ = if i = j then 1 else 0 := by
  rw [inner_stdBasis_left]
  simp [stdBasis, EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- Continuous bilinear inner product map with exact type `E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def innerBilinCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    ⟨⟨fun v => innerSL ℝ v,
      fun x y => by ext z; simp [inner_add_left]⟩,
      fun c x => by ext z; simp [inner_smul_left]⟩
    (innerSL ℝ).continuous

theorem innerBilinCLM_apply {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    innerBilinCLM n v w = ⟪v, w⟫ := rfl

/-- Explicit Hopf barrier function `w(x) = exp(-β ‖x - y‖^2) - exp(-β R^2)`. -/
noncomputable def hopfBarrier {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-β * ‖x - y‖ ^ 2) - Real.exp (-β * R ^ 2)

/-- First Fréchet derivative of the Hopf barrier `w`. -/
noncomputable def hopfBarrierDeriv {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (-2 * β * Real.exp (-β * ‖x - y‖ ^ 2)) • innerSL ℝ (x - y)

/-- Second Fréchet derivative of the Hopf barrier `w` as a continuous bilinear map. -/
noncomputable def hopfBarrierHess {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let e := Real.exp (-β * ‖x - y‖ ^ 2)
  (4 * β ^ 2 * e) • (innerSL ℝ (x - y)).smulRight (innerSL ℝ (x - y)) +
    (-2 * β * e) • innerBilinCLM n

theorem hasFDerivAt_norm_sq_sub {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - y)) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - y)
      (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const y
  have hinner := hsub.inner ℝ hsub
  have heq : (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2) =
      (fun z => ⟪z - y, z - y⟫) := funext fun z => (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  convert hinner using 1
  ext v
  change 2 * ⟪x - y, v⟫ = ⟪x - y, v⟫ + ⟪v, x - y⟫
  rw [real_inner_comm v (x - y)]
  ring

theorem hasFDerivAt_hopfBarrier {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hopfBarrier y β R) (hopfBarrierDeriv y β x) x := by
  unfold hopfBarrier hopfBarrierDeriv
  have hsq := hasFDerivAt_norm_sq_sub y x
  have hmul : HasFDerivAt (fun z => -β * ‖z - y‖ ^ 2)
      ((-2 * β) • innerSL ℝ (x - y)) x := by
    convert hsq.const_mul (-β) using 1
    ext v
    change (-2 * β) * ⟪x - y, v⟫ = -β * (2 * ⟪x - y, v⟫)
    ring
  have hexp := hmul.exp
  have hfinal := hexp.sub_const (Real.exp (-β * R ^ 2))
  convert hfinal using 1
  ext v
  change (-2 * β * Real.exp (-β * ‖x - y‖ ^ 2)) * ⟪x - y, v⟫ =
    Real.exp (-β * ‖x - y‖ ^ 2) * ((-2 * β) * ⟪x - y, v⟫)
  ring

theorem fderiv_hopfBarrier {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (hopfBarrier y β R) x = hopfBarrierDeriv y β x :=
  (hasFDerivAt_hopfBarrier y β R x).fderiv

theorem hasFDerivAt_hopfBarrierDeriv {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hopfBarrierDeriv y β) (hopfBarrierHess y β x) x := by
  unfold hopfBarrierDeriv hopfBarrierHess
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - y)
      (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const y
  have hsq := hasFDerivAt_norm_sq_sub y x
  have hmul : HasFDerivAt (fun z => -β * ‖z - y‖ ^ 2)
      ((-2 * β) • innerSL ℝ (x - y)) x := by
    convert hsq.const_mul (-β) using 1
    ext v
    change (-2 * β) * ⟪x - y, v⟫ = -β * (2 * ⟪x - y, v⟫)
    ring
  have hexp := hmul.exp
  have hscalar : HasFDerivAt (fun z => -2 * β * Real.exp (-β * ‖z - y‖ ^ 2))
      ((4 * β ^ 2 * Real.exp (-β * ‖x - y‖ ^ 2)) • innerSL ℝ (x - y)) x := by
    convert hexp.const_mul (-2 * β) using 1
    ext v
    change (4 * β ^ 2 * Real.exp (-β * ‖x - y‖ ^ 2)) * ⟪x - y, v⟫ =
      (-2 * β) * (Real.exp (-β * ‖x - y‖ ^ 2) * ((-2 * β) * ⟪x - y, v⟫))
    ring
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ (z - y))
      (innerBilinCLM n) x := by
    have h1 := (innerBilinCLM n).hasFDerivAt.comp x hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  have hprod := hscalar.smul hlin
  convert hprod using 1
  ext v u
  change (4 * β ^ 2 * Real.exp (-β * ‖x - y‖ ^ 2)) * (⟪x - y, v⟫ * ⟪x - y, u⟫) +
      (-2 * β * Real.exp (-β * ‖x - y‖ ^ 2)) * ⟪v, u⟫ =
    (-2 * β * Real.exp (-β * ‖x - y‖ ^ 2)) * ⟪v, u⟫ +
      ((4 * β ^ 2 * Real.exp (-β * ‖x - y‖ ^ 2)) * ⟪x - y, v⟫) * ⟪x - y, u⟫
  ring

theorem contDiff_hopfBarrier {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β R : ℝ) :
    ContDiff ℝ 2 (hopfBarrier y β R) := by
  unfold hopfBarrier
  have h1 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => z - y) :=
    contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using h1.inner ℝ h1
  exact (Real.contDiff_exp.comp (contDiff_const.mul h2)).sub contDiff_const

theorem norm_hopfBarrierDeriv_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖hopfBarrierDeriv y β x‖ ≤ 2 * β * Real.exp (-β * ‖x - y‖ ^ 2) * ‖x - y‖ := by
  unfold hopfBarrierDeriv
  rw [norm_smul, Real.norm_eq_abs]
  have hneg : -2 * β * Real.exp (-β * ‖x - y‖ ^ 2) ≤ 0 := by
    have := Real.exp_pos (-β * ‖x - y‖ ^ 2)
    nlinarith
  rw [abs_of_nonpos hneg]
  have hinner : ‖innerSL ℝ (x - y)‖ ≤ ‖x - y‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
    intro v
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm (x - y) v
  have hexp_pos : 0 ≤ 2 * β * Real.exp (-β * ‖x - y‖ ^ 2) := by positivity
  calc
    -(-2 * β * Real.exp (-β * ‖x - y‖ ^ 2)) * ‖innerSL ℝ (x - y)‖
        = 2 * β * Real.exp (-β * ‖x - y‖ ^ 2) * ‖innerSL ℝ (x - y)‖ := by ring
    _ ≤ 2 * β * Real.exp (-β * ‖x - y‖ ^ 2) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hinner hexp_pos

theorem hopfBarrierHess_apply_stdBasis {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hopfBarrierHess y β x (stdBasis i) (stdBasis j) =
      Real.exp (-β * ‖x - y‖ ^ 2) *
        (4 * β ^ 2 * ((x - y) i * (x - y) j) - 2 * β * (if i = j then 1 else 0)) := by
  change (4 * β ^ 2 * Real.exp (-β * ‖x - y‖ ^ 2)) *
      (⟪x - y, stdBasis i⟫ * ⟪x - y, stdBasis j⟫) +
      (-2 * β * Real.exp (-β * ‖x - y‖ ^ 2)) * ⟪stdBasis i, stdBasis j⟫ = _
  rw [inner_stdBasis_right, inner_stdBasis_right, inner_stdBasis_stdBasis]
  ring

/-- **Euclidean Strong Maximum Principle for Viscosity Supersolutions**
(Hopf barrier proof, Bardi–Da Lio 1999):
If `u ≥ 0` is continuous on an open connected set `Ω ⊆ ℝ^n` and locally satisfies a
uniformly elliptic linear differential inequality
`∑ i j, A_{ij} ∂_i ∂_j ξ ≤ C (ξ + ‖∇ξ‖)` in the viscosity sense,
then either `u ≡ 0` on `Ω` or `u > 0` everywhere on `Ω`. -/
theorem viscosity_smp_euclidean {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hvisc : ∀ K ⊆ Ω, IsCompact K →
      ∃ (lam Lam C : ℝ), 0 < lam ∧ 0 ≤ Lam ∧ 0 ≤ C ∧
        ∀ x₀ ∈ K, ∃ A : Matrix (Fin n) (Fin n) ℝ,
          (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * v i * v j) ∧
          A.trace ≤ (n : ℝ) * Lam ∧
          ∀ ξ : EuclideanSpace ℝ (Fin n) → ℝ, IsLowerSupportAt u ξ x₀ →
            ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ ξ) x₀ (stdBasis i) (stdBasis j) ≤
              C * (ξ x₀ + ‖fderiv ℝ ξ x₀‖)) :
    (∀ x ∈ Ω, u x = 0) ∨ (∀ x ∈ Ω, 0 < u x) := by
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | 0 < u x}
  let Z : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | u x = 0}
  by_contra hneither
  push Not at hneither
  obtain ⟨⟨xP, hxPΩ, hxPne⟩, ⟨xZ, hxZΩ, hxZle⟩⟩ := hneither
  have hxP : xP ∈ P := ⟨hxPΩ, lt_of_le_of_ne (hu_nonneg xP hxPΩ) (Ne.symm hxPne)⟩
  have hxZ : xZ ∈ Z := ⟨hxZΩ, le_antisymm hxZle (hu_nonneg xZ hxZΩ)⟩
  have hP_open : IsOpen P := by
    have h1 := hu_cont.isOpen_inter_preimage hΩ_open (isOpen_Ioi (a := (0 : ℝ)))
    simpa [P, Set.inter_def, Set.mem_preimage, Set.mem_Ioi] using h1
  have hfront : (frontier P ∩ Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Ω ⊆ P ∪ (closure P)ᶜ := by
      intro x hx
      by_cases hxcl : x ∈ closure P
      · left
        by_contra hxnotP
        have hxf : x ∈ frontier P := ⟨hxcl, by rwa [hP_open.interior_eq]⟩
        have : x ∈ frontier P ∩ Ω := ⟨hxf, hx⟩
        rw [hemp] at this
        exact this
      · exact Or.inr hxcl
    have hdisj : (Ω ∩ (P ∩ (closure P)ᶜ)).Nonempty → False := by
      rintro ⟨x, _, hxP', hxnc⟩
      exact hxnc (subset_closure hxP')
    have hsep := hΩ_conn P (closure P)ᶜ hP_open isClosed_closure.isOpen_compl hsub
      ⟨xP, hxPΩ, hxP⟩
      ⟨xZ, hxZΩ, by
        intro hxcl
        by_cases hxZP : xZ ∈ P
        · linarith [hxZP.2, hxZ.2]
        · have hxf : xZ ∈ frontier P := ⟨hxcl, by rwa [hP_open.interior_eq]⟩
          have : xZ ∈ frontier P ∩ Ω := ⟨hxf, hxZΩ⟩
          rw [hemp] at this
          exact this⟩
    exact hdisj hsep
  obtain ⟨z, hz_front, hzΩ⟩ := hfront
  obtain ⟨δ₀, hδ₀pos, hδ₀sub⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
  let r₀ : ℝ := δ₀ / 4
  have hr₀pos : 0 < r₀ := by positivity
  have hball_z : Metric.closedBall z (3 * r₀) ⊆ Ω := by
    intro x hx
    apply hδ₀sub
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hx
    simp only [r₀] at hx
    linarith
  obtain ⟨y, hyP, hzy'⟩ := Metric.mem_closure_iff.mp hz_front.1 r₀ hr₀pos
  have hzy : dist y z < r₀ := by rwa [dist_comm]
  have hzZ : z ∈ Z := by
    refine ⟨hzΩ, ?_⟩
    have hznotP : z ∉ P := by
      intro hmem
      exact hz_front.2 (by rwa [hP_open.interior_eq])
    have hle : u z ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact hznotP ⟨hzΩ, hgt⟩
    exact le_antisymm hle (hu_nonneg z hzΩ)
  have hball_y : Metric.closedBall y (2 * r₀) ⊆ Ω := by
    intro x hx
    apply hball_z
    rw [Metric.mem_closedBall] at hx ⊢
    calc
      dist x z ≤ dist x y + dist y z := dist_triangle x y z
      _ ≤ 2 * r₀ + r₀ := by linarith
      _ = 3 * r₀ := by ring
  let Z₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall y (2 * r₀) ∩ Z
  have hz_mem_Z₀ : z ∈ Z₀ := ⟨by rw [Metric.mem_closedBall, dist_comm]; linarith, hzZ⟩
  have hZ₀_closed : IsClosed Z₀ := by
    have hZ_closed_on : IsClosed {x ∈ Metric.closedBall y (2 * r₀) | u x = 0} := by
      have hcont_ball : ContinuousOn u (Metric.closedBall y (2 * r₀)) := hu_cont.mono hball_y
      have h1 := hcont_ball.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        (isClosed_singleton (x := (0 : ℝ)))
      simpa [Set.inter_def, Set.mem_preimage, Set.mem_singleton_iff] using h1
    convert hZ_closed_on using 1
    ext x
    simp only [Z₀, Z, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, hball_y hx1, hx2⟩
  have hZ₀_compact : IsCompact Z₀ :=
    (isCompact_closedBall y (2 * r₀)).of_isClosed_subset hZ₀_closed Set.inter_subset_left
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hZ₀_compact.exists_isMinOn ⟨z, hz_mem_Z₀⟩
    (continuous_id.dist continuous_const).continuousOn
  let R : ℝ := dist x₀ y
  have hR_lt : R < r₀ := by
    have hle : dist x₀ y ≤ dist z y := hx₀_min hz_mem_Z₀
    rw [dist_comm z y] at hle
    exact lt_of_le_of_lt hle hzy
  have hR_pos : 0 < R := by
    have hne : x₀ ≠ y := by
      intro heq
      subst heq
      linarith [hyP.2, hx₀_mem.2.2]
    exact dist_pos.mpr hne
  have hballR_sub_P : Metric.ball y R ⊆ P := by
    intro x hx
    rw [Metric.mem_ball] at hx
    have hx_ball2 : x ∈ Metric.closedBall y (2 * r₀) := by
      rw [Metric.mem_closedBall]; linarith
    have hxΩ : x ∈ Ω := hball_y hx_ball2
    refine ⟨hxΩ, ?_⟩
    by_contra hle
    push Not at hle
    have hx0 : u x = 0 := le_antisymm hle (hu_nonneg x hxΩ)
    have hxZ₀ : x ∈ Z₀ := ⟨hx_ball2, hxΩ, hx0⟩
    have hle_min : dist x₀ y ≤ dist x y := hx₀_min hxZ₀
    have hlt_R : dist x y < dist x₀ y := hx
    linarith
  let y' : EuclideanSpace ℝ (Fin n) := ((1 / 2 : ℝ) • (y + x₀))
  let R' : ℝ := R / 2
  let ρ : ℝ := R / 4
  have hR'_pos : 0 < R' := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hdist_x₀_y' : ‖x₀ - y'‖ = R' := by
    have hsub : x₀ - y' = (1 / 2 : ℝ) • (x₀ - y) := by
      simp only [y']; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← dist_eq_norm]
    ring
  have hshifted_ball_sub_P : ∀ x, ‖x - y'‖ ≤ R' → x ≠ x₀ → x ∈ P := by
    intro x hx hne
    apply hballR_sub_P
    rw [Metric.mem_ball, dist_eq_norm]
    have hmid : y' - y = (1 / 2 : ℝ) • (x₀ - y) := by
      simp only [y']; module
    have hnorm_mid : ‖y' - y‖ = R' := by
      rw [hmid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← dist_eq_norm]
      ring
    have hpara : ‖x - y‖ ^ 2 + ‖x - x₀‖ ^ 2 = 2 * ‖x - y'‖ ^ 2 + 2 * ‖y' - y‖ ^ 2 := by
      have h1 : x - y = (x - y') + (y' - y) := by abel
      have h2 : x - x₀ = (x - y') - (y' - y) := by
        simp only [y']; module
      rw [h1, h2]
      have ha := norm_add_sq_real (x - y') (y' - y)
      have hb := norm_sub_sq_real (x - y') (y' - y)
      linarith
    have hpos_diff : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hsq : ‖x - y‖ ^ 2 < R ^ 2 := by
      have hle : ‖x - y'‖ ^ 2 ≤ R' ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR'_pos]; exact hx)
      have hR2 : 2 * R' ^ 2 + 2 * R' ^ 2 = R ^ 2 := by simp only [R']; ring
      nlinarith [hnorm_mid]
    nlinarith [norm_nonneg (x - y)]
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ ρ
  have hK_sub_Ω : K ⊆ Ω := by
    intro x hx
    apply hball_y
    rw [Metric.mem_closedBall] at hx ⊢
    calc
      dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ ≤ ρ + R := by linarith
      _ ≤ 2 * r₀ := by simp only [ρ]; linarith
  have hK_compact : IsCompact K := isCompact_closedBall x₀ ρ
  obtain ⟨lam, Lam, C, hlam_pos, hLam_nonneg, hC_nonneg, hK_visc⟩ := hvisc K hK_sub_Ω hK_compact
  let β : ℝ := max 1 ((2 * (n : ℝ) * Lam + 3 * C * R' + C + 1) / (lam * R' ^ 2))
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ_ge1 : 1 ≤ β := le_max_left _ _
  have hβ_ineq : C * (1 + 3 * β * R') < 4 * β ^ 2 * lam * (R' / 2) ^ 2 - 2 * β * (n : ℝ) * Lam := by
    have hden : 0 < lam * R' ^ 2 := by positivity
    have h1 : (2 * (n : ℝ) * Lam + 3 * C * R' + C + 1) / (lam * R' ^ 2) ≤ β := le_max_right _ _
    have h2 : 2 * (n : ℝ) * Lam + 3 * C * R' + C + 1 ≤ β * (lam * R' ^ 2) :=
      (div_le_iff₀ hden).mp h1
    have h3 : β * (2 * (n : ℝ) * Lam + 3 * C * R' + C + 1) ≤ β ^ 2 * (lam * R' ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hβ_pos)
      linarith [show β * (β * (lam * R' ^ 2)) = β ^ 2 * (lam * R' ^ 2) by ring]
    have h4 : C ≤ β * C := by nlinarith
    have h5 : 4 * β ^ 2 * lam * (R' / 2) ^ 2 = β ^ 2 * (lam * R' ^ 2) := by ring
    nlinarith
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere x₀ ρ ∩ Metric.closedBall y' R'
  have hS₁_sub_P : S₁ ⊆ P := by
    intro x hx
    apply hshifted_ball_sub_P x
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
    · intro heq
      have hsp : dist x x₀ = ρ := hx.1
      rw [heq, dist_self] at hsp
      linarith
  have hS₁_compact : IsCompact S₁ :=
    (isCompact_sphere x₀ ρ).inter_right Metric.isClosed_closedBall
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.sphere x₀ ρ, ε * hopfBarrier y' β R' x < u x := by
    by_cases hS₁_ne : S₁.Nonempty
    · have hS₁_sub_Ω : S₁ ⊆ Ω := fun x hx => (hS₁_sub_P hx).1
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS₁_compact.exists_isMinOn hS₁_ne (hu_cont.mono hS₁_sub_Ω)
      have hm_pos : 0 < u x_min := (hS₁_sub_P hx_min_mem).2
      refine ⟨u x_min / 2, by positivity, ?_⟩
      intro x hx_sph
      by_cases hx_in : x ∈ Metric.closedBall y' R'
      · have hxS₁ : x ∈ S₁ := ⟨hx_sph, hx_in⟩
        have hux : u x_min ≤ u x := hx_min hxS₁
        have hw_le : hopfBarrier y' β R' x ≤ 1 := by
          unfold hopfBarrier
          have h1 : Real.exp (-β * ‖x - y'‖ ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - y'‖]
          have h2 : 0 < Real.exp (-β * R' ^ 2) := Real.exp_pos _
          linarith
        nlinarith
      · have hgt : R' < ‖x - y'‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_in; exact hx_in
        have hw_neg : hopfBarrier y' β R' x < 0 := by
          unfold hopfBarrier
          have hsq : R' ^ 2 < ‖x - y'‖ ^ 2 := by nlinarith
          have harg : -β * ‖x - y'‖ ^ 2 < -β * R' ^ 2 := by nlinarith
          linarith [Real.exp_lt_exp.mpr harg]
        have hxΩ : x ∈ Ω := hK_sub_Ω (Metric.sphere_subset_closedBall hx_sph)
        have hux : 0 ≤ u x := hu_nonneg x hxΩ
        nlinarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS₁_ne
      refine ⟨1, zero_lt_one, ?_⟩
      intro x hx_sph
      have hx_out : x ∉ Metric.closedBall y' R' := by
        intro hx_in
        have : x ∈ S₁ := ⟨hx_sph, hx_in⟩
        rw [hS₁_ne] at this; exact this
      have hgt : R' < ‖x - y'‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_out; exact hx_out
      have hw_neg : hopfBarrier y' β R' x < 0 := by
        unfold hopfBarrier
        have hsq : R' ^ 2 < ‖x - y'‖ ^ 2 := by nlinarith
        have harg : -β * ‖x - y'‖ ^ 2 < -β * R' ^ 2 := by nlinarith
        linarith [Real.exp_lt_exp.mpr harg]
      have hxΩ : x ∈ Ω := hK_sub_Ω (Metric.sphere_subset_closedBall hx_sph)
      linarith [hu_nonneg x hxΩ]
  obtain ⟨ε, hε_pos, hε_bdry⟩ := hε_exists
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - ε * hopfBarrier y' β R' x
  have hh_cont : ContinuousOn h K :=
    (hu_cont.mono hK_sub_Ω).sub
      (continuousOn_const.mul (contDiff_hopfBarrier y' β R').continuous.continuousOn)
  have hx₀_K : x₀ ∈ K := Metric.mem_closedBall_self (le_of_lt hρ_pos)
  obtain ⟨x_star, hx_star_K, hx_star_min⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hh_cont
  have hh_x₀ : h x₀ = 0 := by
    simp [h, hx₀_mem.2.2, hopfBarrier, hdist_x₀_y']
  have hh_min_le : h x_star ≤ 0 := by
    simpa [hh_x₀] using hx_star_min hx₀_K
  have hx_star_int : x_star ∈ Metric.ball x₀ ρ := by
    rw [Metric.mem_ball]
    have hle : dist x_star x₀ ≤ ρ := hx_star_K
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hpos : 0 < h x_star := by
      have := hε_bdry x_star heq
      simp only [h]; linarith
    linarith
  let ξ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ε * hopfBarrier y' β R' x + h x_star
  have hξ_supp : IsLowerSupportAt u ξ x_star := by
    refine ⟨?_, ?_, ?_⟩
    · exact ((contDiff_const.mul (contDiff_hopfBarrier y' β R')).add contDiff_const).contDiffAt
    · filter_upwards [Metric.isOpen_ball.mem_nhds hx_star_int] with x hx
      have hxK : x ∈ K := Metric.ball_subset_closedBall hx
      have hle : h x_star ≤ h x := hx_star_min hxK
      simp only [ξ, h] at hle ⊢; linarith
    · simp [ξ, h]
  obtain ⟨A, hA_ell, hA_tr, hA_visc⟩ := hK_visc x_star hx_star_K
  have hineq := hA_visc ξ hξ_supp
  have hfderiv_ξ : ∀ x, fderiv ℝ ξ x = ε • hopfBarrierDeriv y' β x := by
    intro x
    have h1 := ((hasFDerivAt_hopfBarrier y' β R' x).const_mul ε).add_const (h x_star)
    simpa [ξ] using h1.fderiv
  have hfderiv2_ξ : fderiv ℝ (fderiv ℝ ξ) x_star = ε • hopfBarrierHess y' β x_star := by
    have hfun : fderiv ℝ ξ = fun x => ε • hopfBarrierDeriv y' β x := funext hfderiv_ξ
    rw [hfun]
    exact ((hasFDerivAt_hopfBarrierDeriv y' β x_star).const_smul ε).fderiv
  have hnorm_lo : R' / 2 ≤ ‖x_star - y'‖ := by
    have htri : ‖x₀ - y'‖ ≤ ‖x₀ - x_star‖ + ‖x_star - y'‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x_star) (x_star - y')
    have hdist : ‖x₀ - x_star‖ < ρ := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hx_star_int
    rw [hdist_x₀_y'] at htri
    simp only [ρ, R'] at htri hdist ⊢
    linarith
  have hnorm_hi : ‖x_star - y'‖ ≤ 3 * R' / 2 := by
    have htri : ‖x_star - y'‖ ≤ ‖x_star - x₀‖ + ‖x₀ - y'‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x_star - x₀) (x₀ - y')
    have hdist : ‖x_star - x₀‖ < ρ := by
      rw [← dist_eq_norm]; exact hx_star_int
    rw [hdist_x₀_y'] at htri
    simp only [ρ, R'] at htri hdist ⊢
    linarith
  set E := Real.exp (-β * ‖x_star - y'‖ ^ 2) with hE_def
  have hE_pos : 0 < E := Real.exp_pos _
  -- Compute the elliptic operator value explicitly.
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ ξ) x_star (stdBasis i) (stdBasis j) =
      ε * E * (4 * β ^ 2 * (∑ i : Fin n, ∑ j : Fin n, A i j * (x_star - y') i * (x_star - y') j) -
        2 * β * A.trace) := by
    have hterm : ∀ i j : Fin n,
        A i j * fderiv ℝ (fderiv ℝ ξ) x_star (stdBasis i) (stdBasis j) =
        ε * E * (4 * β ^ 2 * (A i j * (x_star - y') i * (x_star - y') j)) -
        ε * E * (2 * β * (A i j * (if i = j then (1 : ℝ) else 0))) := by
      intro i j
      rw [hfderiv2_ξ]
      have h1 : (ε • hopfBarrierHess y' β x_star) (stdBasis i) (stdBasis j) =
          ε * hopfBarrierHess y' β x_star (stdBasis i) (stdBasis j) := rfl
      rw [h1, hopfBarrierHess_apply_stdBasis, ← hE_def]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htr : ∑ i : Fin n, ∑ j : Fin n, A i j * (if i = j then (1 : ℝ) else 0) = A.trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr]
    ring
  have hlhs :
      ε * E * (4 * β ^ 2 * lam * (R' / 2) ^ 2 - 2 * β * (n : ℝ) * Lam) ≤
      ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ ξ) x_star (stdBasis i) (stdBasis j) := by
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (mul_pos hε_pos hE_pos))
    have hq1 : lam * (R' / 2) ^ 2 ≤ lam * ‖x_star - y'‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlam_pos)
      exact sq_le_sq' (by linarith [norm_nonneg (x_star - y')]) hnorm_lo
    have hq2 : lam * (R' / 2) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * (x_star - y') i * (x_star - y') j :=
      le_trans hq1 (hA_ell (x_star - y'))
    have h4 : 4 * β ^ 2 * (lam * (R' / 2) ^ 2) ≤
        4 * β ^ 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * (x_star - y') i * (x_star - y') j :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    have h2 : 2 * β * A.trace ≤ 2 * β * ((n : ℝ) * Lam) :=
      mul_le_mul_of_nonneg_left hA_tr (by positivity)
    linarith
  have hrhs : C * (ξ x_star + ‖fderiv ℝ ξ x_star‖) ≤ ε * E * (C * (1 + 3 * β * R')) := by
    have hξ_le : ξ x_star ≤ ε * E := by
      have hw : hopfBarrier y' β R' x_star ≤ E := by
        unfold hopfBarrier
        linarith [Real.exp_pos (-β * R' ^ 2), hE_def]
      have h1 : ε * hopfBarrier y' β R' x_star ≤ ε * E :=
        mul_le_mul_of_nonneg_left hw (le_of_lt hε_pos)
      simp only [ξ]
      linarith
    have hgrad_le : ‖fderiv ℝ ξ x_star‖ ≤ ε * E * (3 * β * R') := by
      rw [hfderiv_ξ, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have h1 : ‖hopfBarrierDeriv y' β x_star‖ ≤ 2 * β * E * ‖x_star - y'‖ :=
        norm_hopfBarrierDeriv_le y' (le_of_lt hβ_pos) x_star
      have h2 : 2 * β * E * ‖x_star - y'‖ ≤ 2 * β * E * (3 * R' / 2) :=
        mul_le_mul_of_nonneg_left hnorm_hi (by positivity)
      have h3 : ε * ‖hopfBarrierDeriv y' β x_star‖ ≤ ε * (2 * β * E * (3 * R' / 2)) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hε_pos)
      linarith
    have hsum_le : ξ x_star + ‖fderiv ℝ ξ x_star‖ ≤ ε * E * (1 + 3 * β * R') := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hC_nonneg
    linarith
  have hcomb : ε * E * (4 * β ^ 2 * lam * (R' / 2) ^ 2 - 2 * β * (n : ℝ) * Lam) ≤
      ε * E * (C * (1 + 3 * β * R')) :=
    le_trans hlhs (le_trans hineq hrhs)
  have hcancel := le_of_mul_le_mul_left hcomb (mul_pos hε_pos hE_pos)
  linarith

/-- Connectedness globalization: if a non-negative continuous function `u` on a connected
topological space `M` satisfies the zero/positive dichotomy on an open cover of `M`,
then `u ≡ 0` on `M` or `u > 0` everywhere on `M`. -/
theorem zero_or_pos_of_local_dichotomy {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {u : M → ℝ} (hu_cont : Continuous u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hlocal : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ((∀ x ∈ U, u x = 0) ∨ (∀ x ∈ U, 0 < u x))) :
    (∀ x, u x = 0) ∨ (∀ x, 0 < u x) := by
  let Z : Set M := {x | u x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq hu_cont continuous_const
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    obtain ⟨U, hU_open, hx₀U, hU_dich⟩ := hlocal x₀
    rcases hU_dich with hzero | hpos
    · exact Filter.mem_of_superset (hU_open.mem_nhds hx₀U) hzero
    · exfalso
      have : 0 < u x₀ := hpos x₀ hx₀U
      have : u x₀ = 0 := hx₀
      linarith
  have hclopen : IsClopen Z := ⟨hZ_closed, hZ_open⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · right
    intro x
    by_contra hle
    push Not at hle
    have hxZ : x ∈ Z := le_antisymm hle (hu_nonneg x)
    rw [hemp] at hxZ
    exact hxZ
  · left
    intro x
    have hxZ : x ∈ Z := by rw [huniv]; trivial
    exact hxZ

end CrtViscosity
