import CrtViscosity.Applications.NormalEstimate

/-! Local bounds independent of the diagonalizing frame. -/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity.Spaceform

noncomputable section

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]

variable {d n : ℕ}

def size (hn : finrank ℝ EM = n) (h : SmoothBilinSection I M) (x : M) :=
  Real.sqrt (∑ i, ∑ j, ((h.toSmoothSymTensor I hn).val x i j)^2)

lemma principal_le_size (hn : finrank ℝ EM = n) (h : SmoothBilinSection I M) (x : M)
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hdiag : rotMat Q ((h.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam)
    (m : Fin n) : lam m ≤ size I hn h x := by
  unfold size
  rw [← frob_sq_rotMat hQ hQ' ((h.toSmoothSymTensor I hn).val_symm x), hdiag]
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    ∑ j, (Matrix.diagonal lam i j)^2) (fun _ _ => by positivity) (Finset.mem_univ m))
  simpa only [Matrix.diagonal_apply_eq] using
    (Finset.single_le_sum (f := fun j => (Matrix.diagonal lam m j)^2)
      (fun _ _ => by positivity) (Finset.mem_univ m))

theorem uniform_bounds (hn : finrank ℝ EM = n) (h : SmoothBilinSection I M)
    {Y Z P : M → Coord d} (hY : ContMDiff I 𝓘(ℝ, Coord d) ∞ Y)
    (hZ : Continuous Z) (hP : Continuous P) {f : M → ℝ} (hf : Continuous f)
    {G : Coord d × Coord d → ℝ} (x₀ : M) (hG : ContDiffAt ℝ 2 G (Y x₀, Z x₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 x₀,
      f x ≤ B ∧ ‖fderiv ℝ G (Y x, Z x)‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ G) (Y x, Z x)‖ ≤ B ∧
      size I hn h x ≤ B ∧ ‖Z x‖ ≤ B ∧ ‖P x‖ + size I hn h x * ‖Z x‖ ≤ B ∧
      ∀ v : TangentSpace I x, ‖v‖ = 1 → ‖coordD I Y x v‖ ≤ B := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let A := fun y => (Y y, Z y)
  let D := fun y => ∑ i : Fin d, ‖mgradient I (fun t => Y t i) y‖
  let S := size I hn h
  have hS : Continuous S := (h.toSmoothSymTensor I hn).continuous_frob_norm_sq.sqrt
  have hD : Continuous D := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_norm_mgradient (I := I) ((contMDiff_pi_module_iff.mp hY i).of_le (by simp))
  have hA : Continuous A := hY.continuous.prodMk hZ
  let L := fun y => ‖fderiv ℝ G (A y)‖
  let H := fun y => ‖fderiv ℝ (fderiv ℝ G) (A y)‖
  change ContDiffAt ℝ 2 G (A x₀) at hG
  have hL : ContinuousAt L x₀ :=
    ((hG.fderiv_right (m := 1) (by norm_num)).continuousAt.comp hA.continuousAt).norm
  have hH : ContinuousAt H x₀ :=
    (((hG.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.comp hA.continuousAt).norm
  let K := fun y => max (f y) (max (L y) (max (H y) (max (S y) (max ‖Z y‖
    (max (‖P y‖ + S y * ‖Z y‖) (D y))))))
  have hK : ContinuousAt K x₀ := by
    unfold K
    fun_prop
  have hB : 0 ≤ |K x₀| + 1 := by positivity
  refine ⟨|K x₀| + 1, hB, ?_⟩
  filter_upwards [hK.eventually (isOpen_Iio.mem_nhds
    ((le_abs_self _).trans_lt (lt_add_one (|K x₀|))))] with x hx
  have hbound : K x ≤ |K x₀| + 1 := le_of_lt hx
  simp only [K, max_le_iff] at hbound
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hbound
  refine ⟨h1, h2, h3, h4, h5, h6, fun v hv => ?_⟩
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i => ?_
  simp only [coordD, Real.norm_eq_abs, ← inner_mgradient]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, mul_one]
  exact (Finset.single_le_sum (f := fun i => ‖mgradient I (fun t => Y t i) x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans h7

end
end CrtViscosity.Spaceform
