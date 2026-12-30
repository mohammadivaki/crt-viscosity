import CrtViscosity.Curvature.InverseConcave

/-!
# The smallest eigenvalue in the proof of Theorem 1.1

We work in an orthonormal eigenframe. The first index is 0 in Lean.
If the smallest eigenvalue has multiplicity D, the indices outside its
eigenspace start at D. The proof uses the lower support of this eigenvalue
alone, as on page 2 of Bryan–Ivaki–Scheuer.
-/

open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace CrtViscosity

theorem subtrace_one_eq_first {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    subtrace 1 A = sortedEig hA ⟨0, hn⟩ := by
  have he : Finset.univ.filter (fun j : Fin n => j.val < 1) = {⟨0, hn⟩} := by
    ext j
    simp [Fin.ext_iff]
  rw [subtrace_eq_sum hA, he, Finset.sum_singleton]

/-- The contribution of Λ in the calculation on page 2. B agrees with A in the
upper eigenvalue block. Each discarded entry is bounded by the norm G of the
gradient of the lower support. -/
theorem guan_ma_complement {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (A B : Fin n → Fin n → ℝ) {L M G : ℝ} (hL : 0 ≤ L)
    (hT : ∀ i j r s, |T i j r s| ≤ L)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hd : ∀ i j, |A i j - B i j| ≤ G) :
    |(∑ i, ∑ j, ∑ r, ∑ s, T i j r s * A i j * A r s) -
      (∑ i, ∑ j, ∑ r, ∑ s, T i j r s * B i j * B r s)| ≤
        2 * (n : ℝ) ^ 4 * L * M * G := by
  have hterm (i j r s : Fin n) :
      |T i j r s * A i j * A r s - T i j r s * B i j * B r s| ≤ L * (G * M + M * G) := by
    have split : T i j r s * A i j * A r s - T i j r s * B i j * B r s =
        T i j r s * ((A i j - B i j) * A r s + B i j * (A r s - B r s)) := by ring
    rw [split, abs_mul]
    refine mul_le_mul (hT i j r s) ((abs_add_le ..).trans ?_) (abs_nonneg _) hL
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (hd i j) (hA r s) (abs_nonneg _)
      ((abs_nonneg _).trans (hd i j))) (mul_le_mul (hB i j) (hd r s) (abs_nonneg _)
      ((abs_nonneg _).trans (hB i j)))
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _r : Fin n, ∑ _s : Fin n, L * (G * M + M * G) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hterm i j r s)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The diagonal equation for the radii after commuting covariant derivatives.
On the unit sphere the last sum vanishes. -/
theorem guan_ma_commute_eq {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM) (hcod : IsCodazzi α)
    (x : M) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    {lam : Fin n → ℝ} (hdiag : rotMat Q (α.val x) = Matrix.diagonal lam)
    (k : Fin n) (a : Fin n → ℝ)
    (f b : ℝ) (heuler : ∑ i, a i * lam i = f)
    (hdiff : ∑ i, a i * rotTensor4 Q (α.deriv2 x) i i k k = b) :
    ∑ i, a i * rotTensor4 Q (α.deriv2 x) k k i i =
      (∑ i, a i) * lam k - f + b +
      ∑ i, a i * (1 - rotTensor4 Q (RM.Rm x) i k i k) * (lam i - lam k) := by
  rw [← heuler, ← hdiff, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hanti : rotTensor4 Q (RM.Rm x) k i i k = -rotTensor4 Q (RM.Rm x) i k i k := by
    unfold rotTensor4
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RM.Rm_antisymm12 x q p r s]
    ring
  have hc := codazzi_commute_rot hcod x hQ' i i k k
  simp [hdiag, Matrix.diagonal_apply, hanti] at hc
  rw [hc]
  ring

/-- At the smallest radius the sectional curvature correction is nonpositive
when the sectional curvature is bounded below by one. -/
theorem guan_ma_commute {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} (α : SmoothSymTensor RM) (hcod : IsCodazzi α)
    (x : M) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ' : Q * Qᵀ = 1)
    {lam : Fin n → ℝ} (hdiag : rotMat Q (α.val x) = Matrix.diagonal lam)
    (k : Fin n) (hk : ∀ i, lam k ≤ lam i)
    (hsec : ∀ i : Fin n, i ≠ k → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i k i k)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (f b : ℝ) (heuler : ∑ i, a i * lam i = f)
    (hdiff : ∑ i, a i * rotTensor4 Q (α.deriv2 x) i i k k = b) :
    ∑ i, a i * rotTensor4 Q (α.deriv2 x) k k i i ≤
      (∑ i, a i) * lam k - f + b := by
  rw [guan_ma_commute_eq α hcod x hQ' hdiag k a f b heuler hdiff]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => ?_)
  by_cases hi : i = k
  · simp [hi]
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (ha i).le (sub_nonpos.mpr (hsec i hi)))
      (sub_nonneg.mpr (hk i))

/-- Apply inverse concavity to the block above the least eigenvalue.
The two applications of the estimate on Λ concern the Hessian of F
and the square of the first derivative, respectively. -/
theorem guan_ma_inverse_concavity {M : Type*} [TopologicalSpace M] {n : ℕ}
    {RM : RiemannianManifold M n} {Γ : CurvatureCone n}
    (F : PointwiseCurvatureCore RM Γ) (x : M) (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hadm : sortedEig hA ∈ Γ.carrier)
    (lam : Fin n → ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hdiag : rotMat Q A = Matrix.diagonal lam)
    (hlam : ∀ i, 0 ≤ lam i) (D : ℕ) (hpos : ∀ j : Fin n, D ≤ j.val → 0 < lam j)
    (hell : ∀ i, 0 < rotMat Q (F.dA A x) i i)
    (B : Fin n → Fin n → ℝ) (hsymm : ∀ i j, B i j = B j i)
    {L N G : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N) (hG : 0 ≤ G)
    (hT : ∀ i j r s, |rotTensor4 Q (F.d2A A x) i j r s| ≤ L)
    (hP : ∀ i j r s, |rotTensor4 Q (F.Phi A x) i j r s| ≤ L)
    (hB : ∀ i j, |B i j| ≤ N) (hsmall : ∀ i j : Fin n, i.val < D → |B i j| ≤ G) :
    -(∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.d2A A x) i j r s * B i j * B r s) -
      2 * (∑ j ∈ Finset.univ.filter (fun r : Fin n => D ≤ r.val),
            ∑ i, rotMat Q (F.dA A x) i i * (B i j) ^ 2 / lam j) ≤
    -(∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.Phi A x) i j r s * B i j * B r s) +
      4 * (n : ℝ) ^ 4 * L * N * G := by
  let η : Fin n → Fin n → ℝ := fun i j => if D ≤ i.val ∧ D ≤ j.val then B i j else 0
  have hη : ∀ i j, η i j = η j i := by
    intro i j
    simp only [η, and_comm, hsymm i j]
  have hηb : ∀ i j, |η i j| ≤ N := by
    intro i j
    unfold η
    split
    · exact hB i j
    · simpa using hN
  have hd : ∀ i j, |B i j - η i j| ≤ G := by
    intro i j
    unfold η
    split
    · simpa using hG
    · rename_i h
      rw [sub_zero]
      by_cases hi : i.val < D
      · exact hsmall i j hi
      · rw [hsymm]
        exact hsmall j i (by omega)
  have hc := phi_inverse_concave_limit F A Q hA hadm x lam hQ hQ' hdiag hlam D hpos η hη
    (fun i j hj => by simp [η, not_le.mpr hj])
  have hd2 := (abs_le.mp (guan_ma_complement _ B η hL hT hB hηb hd)).1
  have hd1 := (abs_le.mp (guan_ma_complement _ B η hL hP hB hηb hd)).2
  have hdrop :
      (∑ j ∈ Finset.univ.filter (fun r : Fin n => D ≤ r.val),
        ∑ i, rotMat Q (F.dA A x) i i * (η i j) ^ 2 / lam j) ≤
      (∑ j ∈ Finset.univ.filter (fun r : Fin n => D ≤ r.val),
        ∑ i, rotMat Q (F.dA A x) i i * (B i j) ^ 2 / lam j) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    apply div_le_div_of_nonneg_right _ (hlam j)
    apply mul_le_mul_of_nonneg_left _ (hell i).le
    unfold η
    split
    · exact le_rfl
    · simpa using sq_nonneg (B i j)
  linarith only [hc, hd2, hd1, hdrop]

/-- The BCD lower support calculation. The denominators are positive only
outside the entire first eigenspace. Codazzi also controls the terms in Λ. -/
theorem guan_ma_lower_support {M : Type*} [TopologicalSpace M] {n : ℕ}
    (hn : 1 ≤ n) {RM : RiemannianManifold M n}
    (α : SmoothSymTensor RM) (hcod : IsCodazzi α)
    (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (lam : Fin n → ℝ) (hmono : Monotone lam) (hdiag : rotMat Q (α.val x) = Matrix.diagonal lam)
    (hlam : ∀ i, 0 ≤ lam i)
    {ξ : M → ℝ} (hξ : IsManifoldLowerSupportAt RM (fun z => subtrace 1 (α.val z)) ξ x)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    let k : Fin n := ⟨0, hn⟩
    let B := fun i j => rotTensor3 Q (α.deriv1 x) i j k
    ∃ D : ℕ, (∀ j : Fin n, D ≤ j.val → 0 < lam j) ∧
      (∀ i j : Fin n, i.val < D → |B i j| ≤ Real.sqrt (∑ p, (RM.grad ξ x p) ^ 2)) ∧
      (∑ i, a i * rotMat Q (RM.hess ξ x) i i) ≤
        (∑ i, a i * rotTensor4 Q (α.deriv2 x) k k i i) -
          2 * (∑ j ∈ Finset.univ.filter (fun r : Fin n => D ≤ r.val),
            ∑ i, a i * (B i j) ^ 2 / lam j) := by
  intro k B
  let hA := rotMat_isHermitian Q (α.val_symm x)
  let D := multCutoff hA 1 le_rfl hn
  have hk : k.val < D := le_multCutoff hA le_rfl hn
  have heig : sortedEig hA = lam := by
    have hD : (Matrix.diagonal lam).IsHermitian := by rwa [← hdiag]
    exact (sortedEig_congr hA hD hdiag).trans (sortedEig_diagonal hmono hD)
  have hgap (j : Fin n) (hj : D ≤ j.val) : lam k < lam j := by
    have h := sortedEig_lt_of_ge_multCutoff hA le_rfl hn (show k.val < 1 from Nat.zero_lt_one) hj
    rwa [heig] at h
  have hbcd := lemma_3_1_bcd hn α x Q hQ hQ' lam hmono hdiag hξ
  have h12 := rotTensor3_symm12 Q (α.deriv1 x) (α.deriv1_symm12 x)
  have h23 := rotTensor3_symm23 Q (α.deriv1 x) (hcod.deriv1_symm23 x)
  refine ⟨D, fun j hj => lt_of_le_of_lt (hlam k) (hgap j hj), ?_, ?_⟩
  · intro i j hi
    change |rotTensor3 Q (α.deriv1 x) i j k| ≤ _
    rw [h23 i j k, (hbcd j).1 i k hi hk]
    split
    · rw [← Real.sqrt_sq_eq_abs, ← rotVec_norm_sq hQ' (RM.grad ξ x)]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun p => (rotVec Q (RM.grad ξ x) p) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    · rw [abs_zero]
      exact Real.sqrt_nonneg _
  · rw [Finset.sum_comm (s := Finset.univ.filter (fun r : Fin n => D ≤ r.val)),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hbcd i).2 (ha i).le).trans ?_
    rw [mul_sub, mul_left_comm (a i) 2, Finset.mul_sum]
    refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num))
    have hjD : D ≤ j.val := (Finset.mem_filter.mp hj).2
    have hB : B i j = rotTensor3 Q (α.deriv1 x) k j i := by
      unfold B
      rw [h12 i j k, h23 j i k, h12 j k i]
    rw [hB, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (ha i).le (sq_nonneg _))
      (sub_pos.mpr (hgap j hjD)) (sub_le_self _ (hlam k))

set_option maxHeartbeats 600000 in
/-- Theorem 1.1 on page 2. A positive first eigenvalue at one point rules out
the zero alternative in the strong maximum principle. -/
theorem guan_ma_positive_of_minimum {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {n : ℕ}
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
    (hpde_d2 : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ k : Fin n,
        (∑ i, ∑ j, ∑ r, ∑ s,
            rotTensor4 Q (Ψ.d2A (α.val x)) i j r s *
              rotTensor3 Q (α.deriv1 x) i j k * rotTensor3 Q (α.deriv1 x) r s k) +
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * rotTensor4 Q (α.deriv2 x) i j k k) -
        rotMat Q (Matrix.of (d2f x)) k k = 0)
    (hlocal_bnds : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
        ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
          ∀ x ∈ U,
            (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, Ψ.dA (α.val x) i j * v i * v j) ∧
            (∀ i j, |Ψ.dA (α.val x) i j| ≤ LamF) ∧
            (∀ i j r s, |Ψ.d2A (α.val x) i j r s| ≤ Mbound) ∧
            (∀ i j r s, |(2 / Ψ.val (α.val x)) * Ψ.dA (α.val x) i j * Ψ.dA (α.val x) r s| ≤ Mbound) ∧
            (∀ i j k l, |RM.Rm x i j k l| ≤ Mbound) ∧
            (∀ a b c, |α.deriv1 x a b c| ≤ Mbound))
    (hsec_lb : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      ∀ i m : Fin n, i ≠ m → (1 : ℝ) ≤ rotTensor4 Q (RM.Rm x) i m i m)
    (hinv_conv : ∀ (x : M) (Q : Matrix (Fin n) (Fin n) ℝ), Qᵀ * Q = 1 → Q * Qᵀ = 1 → ∀ m : Fin n,
      0 ≤ -(f x)⁻¹ ^ 2 * rotMat Q (Matrix.of (d2f x)) m m +
          2 * (f x)⁻¹ ^ 3 * (rotVec Q (df x) m) ^ 2 + (f x)⁻¹)
    {y₀ : M} (hy₀ : (α.val y₀).PosDef) :
    ∀ x : M, (α.val x).PosDef := by
  by_cases hn : 1 ≤ n
  case neg =>
    intro x
    rw [(α.val_symm x).posDef_iff_eigenvalues_pos]
    intro i
    exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
  let k : Fin n := ⟨0, hn⟩
  let u : M → ℝ := fun x => subtrace 1 (α.val x)
  have hu (x : M) : u x = sortedEig (α.val_symm x) k := subtrace_one_eq_first hn _
  have hnn : ∀ x, 0 ≤ u x := fun x => posSemidef_subtrace_nonneg (hpsd x) 1
  have hdich : (∀ x, u x = 0) ∨ (∀ x, 0 < u x) := by
    refine viscosity_smp_manifold RM (α.continuous_subtrace hn) hnn ?_
    intro z
    obtain ⟨U, hUo, hz, lo, hi, M₀, hlo, hhi, hM, hU⟩ := hlocal_bnds z
    let L := (n : ℝ) ^ 4 * M₀
    let N := (n : ℝ) ^ 3 * M₀
    let R := (n : ℝ) ^ 2 * hi
    let C := 4 * (n : ℝ) ^ 4 * L * N
    have hL : 0 ≤ L := by positivity
    have hN : 0 ≤ N := by positivity
    have hC : 0 ≤ C := by positivity
    refine ⟨U, hUo, hz, lo, hi, max ((n : ℝ) * R) C, hlo, hhi,
      hC.trans (le_max_right _ _), ?_⟩
    intro x hx
    obtain ⟨hell, hbound, hT, hP, _, hB⟩ := hU x hx
    refine ⟨Ψ.dA (α.val x), Ψ.dA_symm _, hell, hbound, ?_⟩
    intro ξ hξ
    let Q := sortedEigenMat (α.val_symm x)
    let lam := sortedEig (α.val_symm x)
    have hQ : Qᵀ * Q = 1 := sortedEigenMat_transpose_mul (α.val_symm x)
    have hQ' : Q * Qᵀ = 1 := sortedEigenMat_mul_transpose (α.val_symm x)
    have hmono : Monotone lam := sortedEig_mono (α.val_symm x)
    have hdiag : rotMat Q (α.val x) = Matrix.diagonal lam := rotMat_sortedEigenMat (α.val_symm x)
    have hlam : ∀ i, 0 ≤ lam i := posSemidef_sortedEig_nonneg (hpsd x)
    have hk : ∀ i, lam k ≤ lam i := fun i => hmono (show k ≤ i from Nat.zero_le _)
    have hξeq : ξ x = lam k := hξ.2.2.trans (hu x)
    let a := fun i => rotMat Q (Ψ.dA (α.val x)) i i
    let B := fun i j => rotTensor3 Q (α.deriv1 x) i j k
    let G := Real.sqrt (∑ p, (RM.grad ξ x p) ^ 2)
    let T := rotTensor4 Q (Ψ.d2A (α.val x))
    let S := ∑ i, ∑ j, ∑ r, ∑ s, T i j r s * B i j * B r s
    let f₁ := rotVec Q (df x) k
    let f₁₁ := rotMat Q (Matrix.of (d2f x)) k k
    have ha (i : Fin n) : lo ≤ a i ∧ a i ≤ R := rotMat_diag_bounds hQ hhi hell hbound i
    have hap : ∀ i, 0 < a i := fun i => hlo.trans_le (ha i).1
    have htrace : (∑ i, a i) ≤ (n : ℝ) * R := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (ha i).2)
    have hcontract (H : Fin n → Fin n → ℝ) :
        (∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * H i j) = ∑ i, a i * H i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        rw [Ψ.dA_diag_in_eigenframe _ Q lam hQ hQ' hdiag i j hji.symm, zero_mul]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    -- Differentiate twice, commute the derivatives and use Euler's identity.
    have hd2 : (∑ i, a i * rotTensor4 Q (α.deriv2 x) i i k k) = f₁₁ - S := by
      have h := hpde_d2 x Q hQ hQ' k
      rw [hcontract (fun i j => rotTensor4 Q (α.deriv2 x) i j k k)] at h
      change S + (∑ i, a i * rotTensor4 Q (α.deriv2 x) i i k k) - f₁₁ = 0 at h
      linarith only [h]
    have heuler : ∑ i, a i * lam i = f x :=
      (Ψ.euler_one_homog _ Q lam hQ hQ' hdiag (α.val_symm x) (hadm x)).trans (hpde x)
    have heq := guan_ma_commute α hcod x hQ' hdiag k hk (fun i => hsec_lb x Q hQ hQ' i k)
      a hap (f x) (f₁₁ - S) heuler hd2
    -- Test the first eigenvalue, allowing arbitrary multiplicity D.
    obtain ⟨D, hpos, hsmall, htest⟩ :=
      guan_ma_lower_support hn α hcod x Q hQ hQ' lam hmono hdiag hlam hξ a hap
    let F := mkHomogeneousCore RM Γ Ψ f df d2f
    have hG : 0 ≤ G := Real.sqrt_nonneg _
    have hs := guan_ma_inverse_concavity F x (α.val x) Q (α.val_symm x) (hadm x) lam hQ hQ'
      hdiag hlam D hpos hap B (fun i j => rotTensor3_symm12 Q _ (α.deriv1_symm12 x) i j k)
      hL hN hG (abs_rotTensor4_le hQ hM hT) (abs_rotTensor4_le hQ hM hP)
      (fun i j => abs_rotTensor3_le hQ hM hB i j k) hsmall
    have hsquare : (∑ i, ∑ j, ∑ r, ∑ s, rotTensor4 Q (F.Phi (α.val x) x) i j r s *
        B i j * B r s) = 2 * (f x)⁻¹ * f₁ ^ 2 := by
      simp only [F, mkHomogeneousCore, rotTensor4_outer_sq]
      rw [sum4_outer_sq (rotMat Q (Ψ.dA (α.val x))) B (2 / Ψ.val (α.val x)),
        hpde x, div_eq_mul_inv]
      have hd1 : (∑ i, ∑ j, rotMat Q (Ψ.dA (α.val x)) i j * B i j) = f₁ :=
        hpde_d1 x Q hQ hQ' k
      rw [hd1]
    rw [hsquare] at hs
    let loss := ∑ j ∈ Finset.univ.filter (fun r : Fin n => D ≤ r.val),
      ∑ i, a i * (B i j) ^ 2 / lam j
    change -S - 2 * loss ≤ -(2 * (f x)⁻¹ * f₁ ^ 2) + C * G at hs
    change (∑ i, a i * rotMat Q (RM.hess ξ x) i i) ≤
      (∑ i, a i * rotTensor4 Q (α.deriv2 x) k k i i) - 2 * loss at htest
    -- Convexity of the reciprocal removes the remaining term.
    have hsign : 0 ≤ 2 * (f x)⁻¹ * f₁ ^ 2 - f₁₁ + f x := by
      have h := inv_hess_identity (f1 := f₁) (f2 := f₁₁) (τ := 1) (hf_pos x).ne'
      rw [one_mul, one_mul] at h
      rw [← h]
      exact mul_nonneg (sq_nonneg _) (hinv_conv x Q hQ hQ' k)
    rw [← sum_mul_rotMat hQ', hcontract (rotMat Q (RM.hess ξ x)), hξeq, mul_add]
    calc
      _ ≤ (∑ i, a i) * lam k + C * G := by linarith only [htest, heq, hs, hsign]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (htrace.trans (le_max_left _ _)) (hlam k))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hG)
  -- At a minimum of the support function the first eigenvalue is positive.
  have hpos : ∀ x, 0 < u x := hdich.resolve_left (by
    intro hzero
    have hy : 0 < u y₀ := by
      rw [hu]
      simpa [sortedEig] using hy₀.eigenvalues_pos (sortedPerm (α.val_symm y₀) k)
    exact hy.ne' (hzero y₀))
  intro x
  rw [(α.val_symm x).posDef_iff_eigenvalues_pos]
  intro i
  let j := (sortedPerm (α.val_symm x)).symm i
  have hj : 0 < sortedEig (α.val_symm x) j :=
    (hpos x).trans_le ((hu x).le.trans (sortedEig_mono _ (show k ≤ j from Nat.zero_le _)))
  simpa [sortedEig, j] using hj

end CrtViscosity
