import CrtViscosity.Curvature.SmoothCurvature
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import PaperLib.Analysis.NonlinearPotentialPDE.GardingConeDuality
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import PaperLib.Analysis.NonlinearPotentialPDE.NewtonMatrixAlgebra
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Genuine Elementary Symmetric Curvature Functions $\sigma_k^{1/k}$ on Gårding Cones $\Gamma_k$

This module constructs genuine, axiom-free instances of `CurvatureCone n` and
`SmoothHomogeneousCurvatureFn n (gardingCone n k hk1 hkn)` for every $1 \le k \le n$:

1. **`gardingCone n k hk1 hkn`**: the open convex symmetric Gårding cone
   $\Gamma_k = \{\lambda \in \mathbb{R}^n : \sigma_1(\lambda) > 0, \dots, \sigma_k(\lambda) > 0\}$,
   built on PaperLib's `elemSymmMatrix` and `IsStrictKAdmPV`.
2. **Smoothness & Fréchet derivative**: `ContDiff ℝ ∞ (elemSymmMatrix k)` via Vandermonde
   inversion and `Matrix.contDiff_det`, and `fderiv ℝ (elemSymmMatrix k) A H = tr(T_{k-1}(A) H)`.
3. **Strict ellipticity on $\Gamma_k$**: `(newtonMatrix (k - 1) A).PosDef` for every $A \in \Gamma_k$,
   proved via the binomial shift identity for $T_{k-1}(A_0 + \varepsilon I)$ and
   `newtonMatrix_posSemidef`.
4. **Inverse concavity on $\{B > 0\}$**: `ConcaveOn ℝ {B | B.PosDef} (fun B => -Ψ B⁻¹)` for ALL
   $1 \le k \le n$, proved from scratch via:
   - the scalar Marcus–Lopes superadditivity inequality for $e_k / e_{k-1}$,
   - weighted AM–GM superadditivity of the geometric mean,
   - exact second-derivative Leibniz expansion of $\det(I + u (D + s \widetilde{H})^{-1})$
     splitting diagonal and off-diagonal perturbations cleanly with nonnegative off-diagonal
     contribution, and `convexOn_of_deriv2_nonneg`.
5. **`elemSymmRootCurvatureFn n k hk1 hkn`**: normalized curvature function
   $\Psi_k(A) = n \binom{n}{k}^{-1/k} \sigma_k(A)^{1/k}$ as a genuine
   `SmoothHomogeneousCurvatureFn n (gardingCone n k hk1 hkn)` (hence also a genuine
   `HomogeneousCurvatureFn n (gardingCone n k hk1 hkn)` satisfying Andrews' Eq. (2.1)).
-/

open Filter Metric Set Topology TauCeti.PDE
open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

/-! ## 1. Elementary Symmetric Functions on `Fin n → ℝ` -/

/-- The `k`-th elementary symmetric sum on a finite index subset `s ⊆ Fin n`. -/
def esymmSet {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

/-- The `k`-th elementary symmetric polynomial `σ_k(x)` on `Fin n → ℝ`. -/
def esymmFin {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  esymmSet Finset.univ k x

lemma esymmSet_zero {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) : esymmSet s 0 x = 1 := by
  simp [esymmSet]

lemma esymmSet_of_gt {n : ℕ} {s : Finset (Fin n)} {k : ℕ} (hk : s.card < k) (x : Fin n → ℝ) :
    esymmSet s k x = 0 := by
  simp [esymmSet, Finset.powersetCard_eq_empty.mpr hk]

lemma esymmSet_one {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    esymmSet s 1 x = ∑ i ∈ s, x i := by
  simp [esymmSet, Finset.powersetCard_one]

lemma esymmSet_card {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    esymmSet s s.card x = ∏ i ∈ s, x i := by
  simp [esymmSet, Finset.powersetCard_self]

lemma esymmSet_pos {n : ℕ} {s : Finset (Fin n)} {k : ℕ} (hk : k ≤ s.card)
    {x : Fin n → ℝ} (hx : ∀ i ∈ s, 0 < x i) : 0 < esymmSet s k x := by
  obtain ⟨t₀, ht₀⟩ := Finset.exists_subset_card_eq hk
  have ht₀_mem : t₀ ∈ s.powersetCard k := Finset.mem_powersetCard.mpr ht₀
  refine Finset.sum_pos' (fun t ht => ?_) ⟨t₀, ht₀_mem, ?_⟩
  · exact Finset.prod_nonneg fun i hi => le_of_lt (hx i ((Finset.mem_powersetCard.mp ht).1 hi))
  · exact Finset.prod_pos fun i hi => hx i (ht₀.1 hi)

lemma esymmFin_pos {n : ℕ} {k : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < esymmFin k x :=
  esymmSet_pos (by simpa using hk) (fun i _ => hx i)

lemma esymmSet_nonneg {n : ℕ} (s : Finset (Fin n)) (k : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ esymmSet s k x :=
  Finset.sum_nonneg fun t ht =>
    Finset.prod_nonneg fun i hi => hx i ((Finset.mem_powersetCard.mp ht).1 hi)

lemma esymmFin_comp_perm {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    esymmFin k (x ∘ σ) = esymmFin k x := by
  unfold esymmFin esymmSet
  refine Finset.sum_bij (fun t _ => t.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩
  · intro a _ b _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩
    · ext i; simp
  · intro t _
    rw [Finset.prod_map]; rfl

private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma cont_finset_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma continuous_esymmFin {n : ℕ} (k : ℕ) : Continuous (esymmFin (n := n) k) := by
  unfold esymmFin esymmSet
  exact cont_finset_sum _ _ fun t _ => cont_finset_prod _ _ fun i _ => continuous_apply i

/-- Generating-function identity for `esymmSet`: `∏ i ∈ s, (1 + u * x i) = ∑ k ≤ s.card, u^k * esymmSet s k x`. -/
lemma prod_one_add_mul_eq_sum_esymmSet {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) (u : ℝ) :
    ∏ i ∈ s, (1 + u * x i) = ∑ k ∈ Finset.range (n + 1), u ^ k * esymmSet s k x := by
  classical
  have h1 : ∏ i ∈ s, (1 + u * x i) = ∑ t ∈ s.powerset, u ^ t.card * ∏ i ∈ t, x i := by
    have hcomm : ∏ i ∈ s, (1 + u * x i) = ∏ i ∈ s, (u * x i + 1) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1]
  have hcard : ∀ t ∈ s.powerset, t.card ∈ Finset.range (n + 1) := fun t _ => by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_trans (Finset.card_le_univ t) (by simp))
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : s.powerset.filter (fun t => t.card = k) = s.powersetCard k := by
    ext t; simp [Finset.mem_powersetCard]
  rw [hfilt, esymmSet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_powersetCard.mp ht).2]

/-- Two real polynomials of degree `< m` that agree everywhere have equal coefficients. -/
private lemma coeff_eq_of_sum_pow_eq {m : ℕ} {a b : ℕ → ℝ}
    (h : ∀ u : ℝ, ∑ k ∈ Finset.range m, u ^ k * a k = ∑ k ∈ Finset.range m, u ^ k * b k)
    {k : ℕ} (hk : k < m) : a k = b k := by
  let p : Polynomial ℝ := ∑ j ∈ Finset.range m, Polynomial.C (a j) * Polynomial.X ^ j
  let q : Polynomial ℝ := ∑ j ∈ Finset.range m, Polynomial.C (b j) * Polynomial.X ^ j
  have hpq : p = q := by
    apply Polynomial.funext
    intro u
    have hev : ∀ (c : ℕ → ℝ), Polynomial.eval u (∑ j ∈ Finset.range m, Polynomial.C (c j) * Polynomial.X ^ j) =
        ∑ j ∈ Finset.range m, u ^ j * c j := fun c => by
      change (Polynomial.evalRingHom u) (∑ j ∈ Finset.range m, Polynomial.C (c j) * Polynomial.X ^ j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hev a, hev b, h u]
  have hcoeff : ∀ (c : ℕ → ℝ), (∑ j ∈ Finset.range m, Polynomial.C (c j) * Polynomial.X ^ j).coeff k = c k := fun c => by
    change (Polynomial.lcoeff ℝ k) (∑ j ∈ Finset.range m, Polynomial.C (c j) * Polynomial.X ^ j) = c k
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
  rw [← hcoeff a, ← hcoeff b]
  exact congrArg (fun r => r.coeff k) hpq

lemma elemSymmMatrix_eq_esymmFin_sortedEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    elemSymmMatrix k A = esymmFin k (sortedEig hA) := by
  rw [elemSymmMatrix_eq_esymm_eigenvalues_pub hA k]
  exact (esymmFin_comp_perm k hA.eigenvalues (sortedPerm hA)).symm

lemma elemSymmMatrix_diagonal {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    elemSymmMatrix k (Matrix.diagonal x) = esymmFin k x := by
  by_cases hkn : k ≤ n
  · have hpoly : ∀ u : ℝ,
        ∑ j ∈ Finset.range (n + 1), u ^ j * elemSymmMatrix j (Matrix.diagonal x) =
        ∑ j ∈ Finset.range (n + 1), u ^ j * esymmFin j x := by
      intro u
      rw [← det_one_add_smul (Matrix.diagonal x) u]
      have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) + u • Matrix.diagonal x =
          Matrix.diagonal fun i => 1 + u * x i := by
        ext i j
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        by_cases hij : i = j <;> simp [hij]
      rw [hmat, Matrix.det_diagonal]
      exact prod_one_add_mul_eq_sum_esymmSet Finset.univ x u
    exact coeff_eq_of_sum_pow_eq hpoly (Nat.lt_succ_of_le hkn)
  · have hgt : n < k := Nat.lt_of_not_ge hkn
    rw [elemSymmMatrix_of_gt hgt, esymmFin, esymmSet_of_gt (by simpa using hgt)]

/-! ## 2. The Open Convex Symmetric Gårding Cone $\Gamma_k$ -/

/-- The open convex symmetric Gårding cone
$\Gamma_k = \{\lambda \in \mathbb{R}^n : \sigma_1(\lambda) > 0, \dots, \sigma_k(\lambda) > 0\}$
for $1 \le k \le n$. -/
def gardingCone (n k : ℕ) (_hk1 : 1 ≤ k) (hkn : k ≤ n) : CurvatureCone n where
  carrier := {lam : Fin n → ℝ | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < esymmFin j lam}
  isOpen := by
    have heq : {lam : Fin n → ℝ | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < esymmFin j lam} =
        ⋂ j ∈ Finset.Icc 1 k, (esymmFin j) ⁻¹' Set.Ioi 0 := by
      ext lam; simp [Finset.mem_Icc]
    rw [heq]
    exact isOpen_biInter_finset fun j _ => isOpen_Ioi.preimage (continuous_esymmFin j)
  convex := by
    intro lam hlam mu hmu a b ha hb hab
    have hDlam : IsStrictKAdmPV k (Matrix.diagonal lam) :=
      ⟨Matrix.isHermitian_diagonal lam, fun j hj1 hjk => by
        rw [elemSymmMatrix_diagonal]; exact hlam j hj1 hjk⟩
    have hDmu : IsStrictKAdmPV k (Matrix.diagonal mu) :=
      ⟨Matrix.isHermitian_diagonal mu, fun j hj1 hjk => by
        rw [elemSymmMatrix_diagonal]; exact hmu j hj1 hjk⟩
    have hcomb : IsStrictKAdmPV k (Matrix.diagonal (a • lam + b • mu)) := by
      have hdiag_eq : Matrix.diagonal (a • lam + b • mu) =
          a • Matrix.diagonal lam + b • Matrix.diagonal mu := by
        ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
      rw [hdiag_eq]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hDmu
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hDlam
        · exact IsStrictKAdmPV.add hkn (hDlam.smul ha') (hDmu.smul hb')
    intro j hj1 hjk
    have hpos := hcomb.2 j hj1 hjk
    rwa [elemSymmMatrix_diagonal] at hpos
  contains_pos := fun lam hlam j _ hjk => esymmFin_pos (le_trans hjk hkn) hlam
  symm := fun lam σ hlam j hj1 hjk => by
    rw [esymmFin_comp_perm]; exact hlam j hj1 hjk

lemma isStrictKAdmissibleMatrix_iff_mem_gardingCone {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    IsStrictKAdmissibleMatrix k A ↔ sortedEig hA ∈ (gardingCone n k hk1 hkn).carrier := by
  constructor
  · intro h j hj1 hjk
    rw [← elemSymmMatrix_eq_esymmFin_sortedEig hA j]
    exact h.2 j hj1 hjk
  · intro h
    refine ⟨hA, fun j hj1 hjk => ?_⟩
    rw [elemSymmMatrix_eq_esymmFin_sortedEig hA j]
    exact h j hj1 hjk

/-! ## 3. Smoothness ($C^\infty$) and Fréchet Derivative of `elemSymmMatrix k` -/

/-- Vandermonde linear combination expressing `elemSymmMatrix k A` in terms of `det (1 + a • A)`. -/
private lemma elemSymmMatrix_eq_sum_det {n : ℕ} (k : ℕ) (hkn : k ≤ n) :
    ∃ w : Fin (n + 1) → ℝ, ∀ A : Matrix (Fin n) (Fin n) ℝ,
      elemSymmMatrix k A = ∑ a : Fin (n + 1), w a * (1 + (a : ℝ) • A).det := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.vandermonde fun a : Fin (n + 1) => (a : ℝ)
  have hdetV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  have hmul : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      V *ᵥ (fun r : Fin (n + 1) => elemSymmMatrix r A) =
        fun a : Fin (n + 1) => (1 + (a : ℝ) • A).det := by
    intro A; ext a
    simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply, det_one_add_smul]
    rw [Fin.sum_univ_eq_sum_range (fun r => (a : ℝ) ^ r * elemSymmMatrix r A)]
  refine ⟨fun a => V⁻¹ ⟨k, Nat.lt_succ_of_le hkn⟩ a, fun A => ?_⟩
  have hinv := congrFun (congrArg (fun M => M *ᵥ fun r : Fin (n + 1) => elemSymmMatrix r A)
    (Matrix.nonsing_inv_mul V hdetV)) ⟨k, Nat.lt_succ_of_le hkn⟩
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hmul A] at hinv
  exact hinv.symm

/-- `elemSymmMatrix k` is globally $C^\infty$ on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem contDiff_elemSymmMatrix {n : ℕ} (k : ℕ) (hkn : k ≤ n) :
    ContDiff ℝ ∞ (elemSymmMatrix (N := n) k) := by
  obtain ⟨w, hw⟩ := elemSymmMatrix_eq_sum_det k hkn
  have heq : (elemSymmMatrix (N := n) k) =
      fun A => ∑ a : Fin (n + 1), w a * (1 + (a : ℝ) • A).det := funext hw
  rw [heq]
  refine ContDiff.sum fun a _ => contDiff_const.mul ?_
  have haff : ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) + (a : ℝ) • A) :=
    contDiff_const.add (contDiff_id.const_smul (a : ℝ))
  exact (Matrix.contDiff_det (n := Fin n) (𝕜 := ℝ)).comp haff

/-- Fréchet derivative of `elemSymmMatrix k`: `D(σ_k)(A)(H) = tr(T_{k-1}(A) H)`. -/
theorem fderiv_elemSymmMatrix_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (elemSymmMatrix k) A H = (newtonMatrix (k - 1) A * H).trace := by
  have hdiff : DifferentiableAt ℝ (elemSymmMatrix k) A :=
    (contDiff_elemSymmMatrix k hkn).differentiable (by simp) A
  have hline : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • H) H 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const H).congr_deriv (one_smul ℝ H)
    exact h1.const_add A
  have hd1 : HasDerivAt (fun t : ℝ => elemSymmMatrix k (A + t • H))
      (fderiv ℝ (elemSymmMatrix k) A H) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hd2 : HasDerivAt (fun t : ℝ => elemSymmMatrix k (A + t • H))
      ((newtonMatrix (k - 1) A * H).trace) 0 := by
    have h := hasDerivAt_elemSymmMatrix_add_smul (k - 1) (by omega) A H
    rwa [Nat.sub_add_cancel hk1] at h
  exact hd1.unique hd2

/-! ## 4. Strict Positive Definiteness of `newtonMatrix (k - 1) A` on $\Gamma_k$ -/

/-- Binomial shift expansion of Newton matrices:
$T_m(A + t I) = \sum_{r=0}^m \binom{n - 1 - r}{m - r} t^{m - r} T_r(A)$ for $m < n$. -/
theorem newtonMatrix_add_smul_one {n m : ℕ} (hm : m < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    newtonMatrix m (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ r ∈ Finset.range (m + 1),
        ((Nat.choose (n - 1 - r) (m - r) : ℝ) * t ^ (m - r)) • newtonMatrix r A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- Compare generating functions `(1 + s • (A + t • 1)).adjugate i j` as polynomials in `s`.
  have hpoly : ∀ s : ℝ,
      ∑ p ∈ Finset.range n, s ^ p * newtonMatrix p (A + t • 1) i j =
      ∑ p ∈ Finset.range n, s ^ p *
        ∑ r ∈ Finset.range (p + 1),
          ((Nat.choose (n - 1 - r) (p - r) : ℝ) * t ^ (p - r)) * newtonMatrix r A i j := by
    -- First prove it for `1 + s * t ≠ 0`, then extend to all `s` by continuity of polynomials!
    have hne : ∀ s : ℝ, 1 + s * t ≠ 0 →
        ∑ p ∈ Finset.range n, s ^ p * newtonMatrix p (A + t • 1) i j =
        ∑ p ∈ Finset.range n, s ^ p *
          ∑ r ∈ Finset.range (p + 1),
            ((Nat.choose (n - 1 - r) (p - r) : ℝ) * t ^ (p - r)) * newtonMatrix r A i j := by
      intro s hst
      let c : ℝ := 1 + s * t
      have hc : c ≠ 0 := hst
      have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) + s • (A + t • 1) =
          c • ((1 : Matrix (Fin n) (Fin n) ℝ) + (s / c) • A) := by
        ext a b
        simp only [c, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; field_simp [hc]; ring
        · simp [hab]; field_simp [hc]
      have hadjL : (1 + s • (A + t • 1)).adjugate i j =
          ∑ p ∈ Finset.range n, s ^ p * newtonMatrix p (A + t • 1) i j := by
        rw [adjugate_one_add_smul]
        simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hadjR : (1 + s • (A + t • 1)).adjugate i j =
          ∑ r ∈ Finset.range n, (s ^ r * c ^ (n - 1 - r)) * newtonMatrix r A i j := by
        rw [hmat, Matrix.adjugate_smul, Fintype.card_fin, adjugate_one_add_smul]
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrn : r ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hr)
        have hpow : c ^ (n - 1) * (s / c) ^ r = s ^ r * c ^ (n - 1 - r) := by
          rw [div_pow]
          have hcr : c ^ r ≠ 0 := pow_ne_zero r hc
          have hsplit : c ^ (n - 1) = c ^ (n - 1 - r) * c ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hrn]
          rw [hsplit]
          field_simp [hcr]
        linear_combination (newtonMatrix r A i j) * hpow
      rw [← hadjL, hadjR]
      -- Expand `c ^ (n - 1 - r) = (1 + s * t) ^ (n - 1 - r)` via binomial theorem and swap sums!
      have hexp : ∀ r ∈ Finset.range n,
          (s ^ r * c ^ (n - 1 - r)) * newtonMatrix r A i j =
          ∑ d ∈ Finset.range (n - r),
            s ^ (r + d) * ((Nat.choose (n - 1 - r) d : ℝ) * t ^ d * newtonMatrix r A i j) := by
        intro r hr
        have hrn : r < n := Finset.mem_range.mp hr
        have hsub : n - 1 - r + 1 = n - r := by omega
        have hbin : c ^ (n - 1 - r) =
            ∑ d ∈ Finset.range (n - r), (Nat.choose (n - 1 - r) d : ℝ) * (s * t) ^ d := by
          rw [← hsub, show c = s * t + 1 by simp only [c]; ring, add_pow]
          refine Finset.sum_congr rfl fun d _ => by simp [one_pow]; ring
        rw [hbin, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by rw [mul_pow, pow_add]; ring
      rw [Finset.sum_congr rfl hexp]
      -- Reindex `(r, d)` with `r < n, d < n - r` to `(p, r)` with `p = r + d < n, r ≤ p`!
      have hswap :
          (∑ r ∈ Finset.range n, ∑ d ∈ Finset.range (n - r),
            s ^ (r + d) * ((Nat.choose (n - 1 - r) d : ℝ) * t ^ d * newtonMatrix r A i j)) =
          ∑ p ∈ Finset.range n, ∑ r ∈ Finset.range (p + 1),
            s ^ p * ((Nat.choose (n - 1 - r) (p - r) : ℝ) * t ^ (p - r) * newtonMatrix r A i j) := by
        -- Write both sides as sums over `Finset.range n ×ˢ Finset.range n` with `if` indicators!
        have hL : (∑ r ∈ Finset.range n, ∑ d ∈ Finset.range (n - r),
              s ^ (r + d) * ((Nat.choose (n - 1 - r) d : ℝ) * t ^ d * newtonMatrix r A i j)) =
            ∑ r ∈ Finset.range n, ∑ p ∈ Finset.range n,
              if r ≤ p then
                s ^ p * ((Nat.choose (n - 1 - r) (p - r) : ℝ) * t ^ (p - r) * newtonMatrix r A i j)
              else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r < n := Finset.mem_range.mp hr
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun d _ => r + d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
            omega
          · intro d₁ _ d₂ _ h; omega
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            exact ⟨p - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro d _
            simp only [Nat.add_sub_cancel_left]
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpn : p < n := Finset.mem_range.mp hp
        rw [← Finset.sum_filter]
        have hf : (Finset.range n).filter (fun r => r ≤ p) = Finset.range (p + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
      rw [hswap]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
    -- Extend from `{s | 1 + s * t ≠ 0}` (dense in `ℝ`!) to all `s : ℝ` by continuity!
    intro s
    by_cases hst : 1 + s * t ≠ 0
    · exact hne s hst
    · push Not at hst
      have ht0 : t ≠ 0 := fun h => by rw [h, mul_zero, add_zero] at hst; norm_num at hst
      have hcontL : Continuous (fun u : ℝ => ∑ p ∈ Finset.range n, u ^ p * newtonMatrix p (A + t • 1) i j) :=
        cont_finset_sum _ _ fun p _ => (continuous_pow p).mul continuous_const
      have hcontR : Continuous (fun u : ℝ => ∑ p ∈ Finset.range n, u ^ p *
          ∑ r ∈ Finset.range (p + 1),
            ((Nat.choose (n - 1 - r) (p - r) : ℝ) * t ^ (p - r)) * newtonMatrix r A i j) :=
        cont_finset_sum _ _ fun p _ => (continuous_pow p).mul continuous_const
      have hev : (fun u : ℝ => ∑ p ∈ Finset.range n, u ^ p * newtonMatrix p (A + t • 1) i j) =ᶠ[𝓝[≠] s]
          (fun u : ℝ => ∑ p ∈ Finset.range n, u ^ p *
            ∑ r ∈ Finset.range (p + 1),
              ((Nat.choose (n - 1 - r) (p - r) : ℝ) * t ^ (p - r)) * newtonMatrix r A i j) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        apply hne u
        intro h0
        apply hu
        have hmul : (u - s) * t = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ht0)
      exact tendsto_nhds_unique
        (hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  exact coeff_eq_of_sum_pow_eq hpoly hm

/-- **Strict ellipticity of $\sigma_k$ on $\Gamma_k$**: for every $1 \le k \le n$ and every
$A \in \Gamma_k$, the Newton matrix $T_{k-1}(A)$ is strictly positive definite. -/
theorem newtonMatrix_posDef_of_strictKAdm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStrictKAdmissibleMatrix k A) :
    (newtonMatrix (k - 1) A).PosDef := by
  -- Since `Γ_k` is open, there exists `ε > 0` with `A₀ := A - ε • 1 ∈ Γ_k`!
  have hopen_set : IsOpen {X : Matrix (Fin n) (Fin n) ℝ |
      ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j X} := by
    have heq : {X : Matrix (Fin n) (Fin n) ℝ | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j X} =
        ⋂ j ∈ Finset.Icc 1 k, (elemSymmMatrix j) ⁻¹' Set.Ioi 0 := by
      ext X; simp [Finset.mem_Icc]
    rw [heq]
    exact isOpen_biInter_finset fun j _ => isOpen_Ioi.preimage (continuous_elemSymmMatrix j)
  have hcont_shift : Continuous (fun ε : ℝ => A - ε • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hopen_ε : IsOpen {ε : ℝ | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j (A - ε • 1)} :=
    hopen_set.preimage hcont_shift
  have h0_mem : (0 : ℝ) ∈ {ε : ℝ | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j (A - ε • 1)} := by
    simp only [Set.mem_ofPred_eq, zero_smul, sub_zero]
    exact hA.2
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen_ε 0 h0_mem
  let ε : ℝ := δ / 2
  have hεpos : 0 < ε := half_pos hδpos
  have hεmem : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hεpos]
    simp only [ε]; linarith
  let A₀ : Matrix (Fin n) (Fin n) ℝ := A - ε • 1
  have hA₀_sym : A₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAs := hA.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hAs
    simp [A₀, Matrix.transpose_sub, Matrix.transpose_smul, hAs]
  have hA₀_adm : IsStrictKAdmissibleMatrix k A₀ := ⟨hA₀_sym, hδball hεmem⟩
  have hA_eq : A = A₀ + ε • 1 := by simp [A₀]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨newtonMatrix_isHermitian (k - 1) hA.1, fun v hv => ?_⟩
  rw [hA_eq, newtonMatrix_add_smul_one (by omega) A₀ ε]
  have hsum_mul :
      star v ⬝ᵥ ((∑ r ∈ Finset.range (k - 1 + 1),
        ((Nat.choose (n - 1 - r) (k - 1 - r) : ℝ) * ε ^ (k - 1 - r)) • newtonMatrix r A₀) *ᵥ v) =
      ∑ r ∈ Finset.range (k - 1 + 1),
        ((Nat.choose (n - 1 - r) (k - 1 - r) : ℝ) * ε ^ (k - 1 - r)) *
          (star v ⬝ᵥ (newtonMatrix r A₀ *ᵥ v)) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hsum_mul]
  refine Finset.sum_pos' (fun r hr => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  · have hrk : r < k := by
      have := Finset.mem_range.mp hr; omega
    have hpsd := newtonMatrix_posSemidef hrk hkn hA₀_adm.isKAdmissible
    have hquad_nn : 0 ≤ star v ⬝ᵥ (newtonMatrix r A₀ *ᵥ v) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hεpos) _)) hquad_nn
  · simp only [Nat.sub_zero, newtonMatrix_zero, Matrix.one_mulVec]
    have hch_pos : (0 : ℝ) < (Nat.choose (n - 1) (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hv_pos : 0 < star v ⬝ᵥ v := by
      simp only [star_trivial, dotProduct]
      have hex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    exact mul_pos (mul_pos hch_pos (pow_pos hεpos _)) hv_pos

/-! ## 5. Scalar Marcus–Lopes Inequality & Convexity of $x \mapsto \sigma_k(x^{-1})^{1/k}$ -/

/-- Pascal deletion identity for `esymmSet`: for `i ∈ s`,
`e_{k+1}(s, x) = x i * e_k(s \ {i}, x) + e_{k+1}(s \ {i}, x)`. -/
lemma esymmSet_pascal {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) (k : ℕ)
    (x : Fin n → ℝ) :
    esymmSet s (k + 1) x =
      x i * esymmSet (s.erase i) k x + esymmSet (s.erase i) (k + 1) x := by
  classical
  unfold esymmSet
  rw [← Finset.sum_filter_add_sum_filter_not (s.powersetCard (k + 1)) (fun t => i ∈ t)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t.erase i) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i ht.1.1, by rw [Finset.card_erase_of_mem ht.2, ht.1.2]; simp⟩
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : i ∈ t₁ := (Finset.mem_filter.mp ht₁).2
      have h2 : i ∈ t₂ := (Finset.mem_filter.mp ht₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      have hiu : i ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
      refine ⟨insert i u, ?_, Finset.erase_insert hiu⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, hu.1.trans (Finset.erase_subset i s)⟩, ?_⟩,
        Finset.mem_insert_self i u⟩
      rw [Finset.card_insert_of_notMem hiu, hu.2]
    · intro t ht
      have hit : i ∈ t := (Finset.mem_filter.mp ht).2
      rw [← Finset.mul_prod_erase t x hit]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto

/-- Degree-sum identity: `k * e_k(s, x) = ∑ i ∈ s, x i * e_{k-1}(s \ {i}, x)` for `k ≥ 1`. -/
lemma esymmSet_degree_sum {n : ℕ} (s : Finset (Fin n)) {k : ℕ} (hk : 1 ≤ k) (x : Fin n → ℝ) :
    (k : ℝ) * esymmSet s k x = ∑ i ∈ s, x i * esymmSet (s.erase i) (k - 1) x := by
  classical
  have hL : (k : ℝ) * esymmSet s k x =
      ∑ t ∈ s.powersetCard k, ∑ i ∈ t, ∏ j ∈ t, x j := by
    rw [esymmSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp ht).2]
  rw [hL]
  -- Swap `t` and `i` via indicator on `s ×ˢ s.powersetCard k`!
  have h1 : (∑ t ∈ s.powersetCard k, ∑ i ∈ t, ∏ j ∈ t, x j) =
      ∑ t ∈ s.powersetCard k, ∑ i ∈ s, if i ∈ t then ∏ j ∈ t, x j else 0 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_filter]
    have hf : s.filter (fun i => i ∈ t) = t := by
      ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hi => (Finset.mem_powersetCard.mp ht).1 hi
    rw [hf]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, esymmSet, Finset.mul_sum]
  refine Finset.sum_bij (fun t _ => t.erase i) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase i ht.1.1, by rw [Finset.card_erase_of_mem ht.2, ht.1.2]⟩
  · intro t₁ ht₁ t₂ ht₂ h
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
  · intro u hu
    rw [Finset.mem_powersetCard] at hu
    have hiu : i ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
    refine ⟨insert i u, ?_, Finset.erase_insert hiu⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, hu.1.trans (Finset.erase_subset i s)⟩, ?_⟩,
      Finset.mem_insert_self i u⟩
    rw [Finset.card_insert_of_notMem hiu, hu.2, Nat.sub_add_cancel hk]
  · intro t ht
    have hit := (Finset.mem_filter.mp ht).2
    rw [← Finset.mul_prod_erase t x hit]

/-- Elementary harmonic-sum monotonicity & superadditivity:
`h(a, b) = a * b / (a + b)` satisfies `h(a, b) ≤ h(a', b')` for `0 < a ≤ a', 0 < b ≤ b'`
and `h(a, b) + h(c, d) ≤ h(a + c, b + d)` for `a, b, c, d > 0`. -/
private lemma harmonic_mono {a a' b b' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haa' : a ≤ a') (hbb' : b ≤ b') :
    a * b / (a + b) ≤ a' * b' / (a' + b') := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa'
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb'
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right haa' (le_of_lt (mul_pos hb hb')),
    mul_le_mul_of_nonneg_right hbb' (le_of_lt (mul_pos ha ha'))]

private lemma harmonic_superadd {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a * b / (a + b) + c * d / (c + d) ≤ (a + c) * (b + d) / ((a + c) + (b + d)) := by
  have h1 : 0 < a + b := by linarith
  have h2 : 0 < c + d := by linarith
  have h3 : 0 < (a + c) + (b + d) := by linarith
  rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2),
    div_le_div_iff₀ (mul_pos h1 h2) h3]
  nlinarith [sq_nonneg (a * d - b * c)]

/-- **Marcus–Lopes Superadditivity Inequality**:
for $1 \le k \le |s|$ and $x, y > 0$ on $s$,
$$ \frac{e_k(s, x)}{e_{k-1}(s, x)} + \frac{e_k(s, y)}{e_{k-1}(s, y)} \le \frac{e_k(s, x + y)}{e_{k-1}(s, x + y)}. $$ -/
theorem marcus_lopes_superadd {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    ∀ (s : Finset (Fin n)), k ≤ s.card →
      ∀ (x y : Fin n → ℝ), (∀ i ∈ s, 0 < x i) → (∀ i ∈ s, 0 < y i) →
        esymmSet s k x / esymmSet s (k - 1) x + esymmSet s k y / esymmSet s (k - 1) y ≤
          esymmSet s k (x + y) / esymmSet s (k - 1) (x + y) := by
  induction k with
  | zero => omega
  | succ m ih =>
    intro s hs x y hx hy
    have hxy : ∀ i ∈ s, 0 < (x + y) i := fun i hi => add_pos (hx i hi) (hy i hi)
    rcases m with _ | m
    · -- Base case `k = 1`: `e_1 / e_0 = ∑ x_i` is additive!
      simp [esymmSet_zero, esymmSet_one, Finset.sum_add_distrib]
    · -- Inductive step `k = m + 2 ≥ 2`!
      have hratio : ∀ (z : Fin n → ℝ), (∀ i ∈ s, 0 < z i) →
          ((m + 2 : ℕ) : ℝ) * (esymmSet s (m + 2) z / esymmSet s (m + 1) z) =
            ∑ i ∈ s,
              (z i * (esymmSet (s.erase i) (m + 1) z / esymmSet (s.erase i) m z)) /
                (z i + esymmSet (s.erase i) (m + 1) z / esymmSet (s.erase i) m z) := by
        intro z hz
        have hden : 0 < esymmSet s (m + 1) z := esymmSet_pos (by omega) hz
        rw [← mul_div_assoc, esymmSet_degree_sum s (by omega) z, Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hcard_er : m + 1 ≤ (s.erase i).card := by
          rw [Finset.card_erase_of_mem hi]; omega
        have hz_er : ∀ j ∈ s.erase i, 0 < z j := fun j hj => hz j (Finset.mem_of_mem_erase hj)
        have hm_pos : 0 < esymmSet (s.erase i) m z := esymmSet_pos (by omega) hz_er
        have hpas := esymmSet_pascal hi m z
        have hsum_pos : 0 < z i + esymmSet (s.erase i) (m + 1) z / esymmSet (s.erase i) m z :=
          add_pos (hz i hi) (div_pos (esymmSet_pos hcard_er hz_er) hm_pos)
        rw [show m + 2 - 1 = m + 1 by omega]
        have hsum_eq : z i + esymmSet (s.erase i) (m + 1) z / esymmSet (s.erase i) m z =
            esymmSet s (m + 1) z / esymmSet (s.erase i) m z := by
          rw [hpas, add_div, mul_div_cancel_right₀ _ (ne_of_gt hm_pos)]
        rw [hsum_eq]
        field_simp [ne_of_gt hden, ne_of_gt hm_pos]
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine le_of_mul_le_mul_left ?_ hm2_pos
      rw [show m + 1 + 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        mul_add, hratio x hx, hratio y hy, hratio (x + y) hxy, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hcard_er : m + 1 ≤ (s.erase i).card := by
        rw [Finset.card_erase_of_mem hi]; omega
      have hx_er : ∀ j ∈ s.erase i, 0 < x j := fun j hj => hx j (Finset.mem_of_mem_erase hj)
      have hy_er : ∀ j ∈ s.erase i, 0 < y j := fun j hj => hy j (Finset.mem_of_mem_erase hj)
      have hq_x : 0 < esymmSet (s.erase i) (m + 1) x / esymmSet (s.erase i) m x :=
        div_pos (esymmSet_pos hcard_er hx_er) (esymmSet_pos (by omega) hx_er)
      have hq_y : 0 < esymmSet (s.erase i) (m + 1) y / esymmSet (s.erase i) m y :=
        div_pos (esymmSet_pos hcard_er hy_er) (esymmSet_pos (by omega) hy_er)
      have hih := ih (by omega) (s.erase i) hcard_er x y hx_er hy_er
      simp only [Nat.add_sub_cancel] at hih
      have h1 := harmonic_superadd (hx i hi) hq_x (hy i hi) hq_y
      have h2 := harmonic_mono (add_pos (hx i hi) (hy i hi)) (add_pos hq_x hq_y) (le_refl _) hih
      simpa only [Pi.add_apply] using le_trans h1 h2

/-- Weighted AM–GM superadditivity of the geometric mean on `Fin k → ℝ_+`:
`(∏ u_j)^(1/k) + (∏ v_j)^(1/k) ≤ (∏ (u_j + v_j))^(1/k)`. -/
private lemma geom_mean_superadd {k : ℕ} (hk : 1 ≤ k) {u v : Fin k → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    (∏ j, u j) ^ ((1 : ℝ) / k) + (∏ j, v j) ^ ((1 : ℝ) / k) ≤
      (∏ j, (u j + v j)) ^ ((1 : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < (∏ j : Fin k, (u j + v j)) ^ ((1 : ℝ) / k) :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun j _ => add_pos (hu j) (hv j)) _
  have ham : ∀ a : Fin k → ℝ, (∀ j, 0 < a j) →
      (∏ j, a j) ^ ((1 : ℝ) / k) / (∏ j, (u j + v j)) ^ ((1 : ℝ) / k) ≤
        ((1 : ℝ) / k) * ∑ j : Fin k, a j / (u j + v j) := by
    intro a ha
    have hprod_pos : 0 < ∏ j : Fin k, (u j + v j) := Finset.prod_pos fun j _ => add_pos (hu j) (hv j)
    have hprod_rpow : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ) (q : ℝ),
        (∀ j ∈ s, 0 ≤ f j) → (∏ j ∈ s, f j) ^ q = ∏ j ∈ s, (f j) ^ q := by
      intro s f q hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi,
          Real.mul_rpow (hf i (Finset.mem_insert_self i t))
            (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
          ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
    have hdiv : (∏ j, a j) ^ ((1 : ℝ) / k) / (∏ j, (u j + v j)) ^ ((1 : ℝ) / k) =
        ∏ j : Fin k, (a j / (u j + v j)) ^ ((1 : ℝ) / k) := by
      rw [← Real.div_rpow (Finset.prod_nonneg fun j _ => le_of_lt (ha j)) (le_of_lt hprod_pos),
        ← Finset.prod_div_distrib,
        hprod_rpow _ _ _ (fun j _ => div_nonneg (le_of_lt (ha j)) (le_of_lt (add_pos (hu j) (hv j))))]
    rw [hdiv]
    have hw_sum : ∑ _j : Fin k, ((1 : ℝ) / k) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hk_pos]
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => ((1 : ℝ) / k))
      (fun j => a j / (u j + v j)) (fun _ _ => by positivity) hw_sum
      (fun j _ => div_nonneg (le_of_lt (ha j)) (le_of_lt (add_pos (hu j) (hv j))))
    rwa [← Finset.mul_sum] at hgm
  have hsum : ((∏ j, u j) ^ ((1 : ℝ) / k) + (∏ j, v j) ^ ((1 : ℝ) / k)) /
      (∏ j, (u j + v j)) ^ ((1 : ℝ) / k) ≤ 1 := by
    rw [add_div]
    calc
      _ ≤ ((1 : ℝ) / k) * ∑ j : Fin k, u j / (u j + v j) +
          ((1 : ℝ) / k) * ∑ j : Fin k, v j / (u j + v j) := add_le_add (ham u hu) (ham v hv)
      _ = ((1 : ℝ) / k) * ∑ j : Fin k, (u j + v j) / (u j + v j) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => (add_div _ _ _).symm
      _ = 1 := by
          have h1 : ∀ j : Fin k, (u j + v j) / (u j + v j) = 1 := fun j =>
            div_self (ne_of_gt (add_pos (hu j) (hv j)))
          simp_rw [h1]
          simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hk_pos]
  exact (div_le_one hP_pos).mp hsum

/-- Complement identity: for `x > 0` and `k ≤ n`,
`σ_k(x⁻¹) = σ_{n - k}(x) / σ_n(x)`. -/
lemma esymmFin_inv_eq_div {n k : ℕ} (hkn : k ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    esymmFin k (fun i => (x i)⁻¹) = esymmFin (n - k) x / esymmFin n x := by
  classical
  have hprod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ => hx i
  have hen : esymmFin n x = ∏ i : Fin n, x i := by
    simpa [esymmFin] using esymmSet_card (Finset.univ : Finset (Fin n)) x
  rw [hen, esymmFin, esymmSet, esymmFin, esymmSet, Finset.sum_div]
  refine Finset.sum_bij (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, ht.2]⟩
  · intro t₁ _ t₂ _ h; exact compl_injective h
  · intro u hu
    rw [Finset.mem_powersetCard] at hu
    refine ⟨uᶜ, ?_, compl_compl u⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hu.2]; omega⟩
  · intro t _
    have hsplit : (∏ i ∈ t, x i) * (∏ i ∈ tᶜ, x i) = ∏ i : Fin n, x i := by
      rw [Finset.prod_mul_prod_compl]
    have ht_pos : 0 < ∏ i ∈ t, x i := Finset.prod_pos fun i _ => hx i
    rw [Finset.prod_inv_distrib, eq_div_iff (ne_of_gt hprod_pos), ← hsplit]
    field_simp [ne_of_gt ht_pos]

/-- **Scalar Inverse-Concavity Theorem**: for $1 \le k \le n$, the function
$x \mapsto \sigma_k(x^{-1})^{1/k}$ is **convex** on the positive orthant $\mathbb{R}_+^n$. -/
theorem convexOn_esymmFin_inv_rpow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ConvexOn ℝ {x : Fin n → ℝ | ∀ i, 0 < x i}
      (fun x => (esymmFin k (fun i => (x i)⁻¹)) ^ ((1 : ℝ) / k)) := by
  have hconv_set : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy i
    · nlinarith [hx i, hy i]
  refine ⟨hconv_set, fun x hx y hy a b ha hb hab => ?_⟩
  -- Define `φ z := (esymmFin n z / esymmFin (n - k) z) ^ (1 / k) > 0`; show `φ` is superadditive & 1-homog!
  let φ : (Fin n → ℝ) → ℝ := fun z => (esymmFin n z / esymmFin (n - k) z) ^ ((1 : ℝ) / k)
  have hφ_pos : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → 0 < φ z := fun z hz =>
    Real.rpow_pos_of_pos (div_pos (esymmFin_pos le_rfl hz) (esymmFin_pos (Nat.sub_le n k) hz)) _
  have hφ_inv : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (esymmFin k (fun i => (z i)⁻¹)) ^ ((1 : ℝ) / k) = (φ z)⁻¹ := fun z hz => by
    rw [esymmFin_inv_eq_div hkn hz]
    simp only [φ]
    rw [← Real.inv_rpow (div_nonneg (le_of_lt (esymmFin_pos le_rfl hz))
      (le_of_lt (esymmFin_pos (Nat.sub_le n k) hz))), inv_div]
  -- Telescoping product: `esymmFin n z / esymmFin (n - k) z = ∏ j : Fin k, q(n - k + 1 + j, z)`.
  have htele : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      esymmFin n z / esymmFin (n - k) z =
        ∏ j : Fin k, esymmFin (n - k + 1 + j.val) z / esymmFin (n - k + j.val) z := by
    intro z hz
    have haux : ∀ m : ℕ, m ≤ k →
        esymmFin (n - k + m) z / esymmFin (n - k) z =
          ∏ j ∈ Finset.range m, esymmFin (n - k + 1 + j) z / esymmFin (n - k + j) z := by
      intro m hm
      induction m with
      | zero =>
        simp [div_self (ne_of_gt (esymmFin_pos (Nat.sub_le n k) hz))]
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hm_pos : 0 < esymmFin (n - k + m) z := esymmFin_pos (by omega) hz
        have hnk_pos : 0 < esymmFin (n - k) z := esymmFin_pos (Nat.sub_le n k) hz
        have hidx : n - k + (m + 1) = n - k + 1 + m := by omega
        rw [hidx]
        field_simp [ne_of_gt hm_pos, ne_of_gt hnk_pos]
    have hfull := haux k le_rfl
    rw [Nat.sub_add_cancel hkn] at hfull
    rw [hfull, ← Fin.prod_univ_eq_prod_range]
  have hφ_superadd : ∀ u v : Fin n → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      φ u + φ v ≤ φ (u + v) := by
    intro u v hu hv
    have huv : ∀ i, 0 < (u + v) i := fun i => add_pos (hu i) (hv i)
    simp only [φ, htele u hu, htele v hv, htele (u + v) huv]
    let qu : Fin k → ℝ := fun j => esymmFin (n - k + 1 + j.val) u / esymmFin (n - k + j.val) u
    let qv : Fin k → ℝ := fun j => esymmFin (n - k + 1 + j.val) v / esymmFin (n - k + j.val) v
    let quv : Fin k → ℝ := fun j => esymmFin (n - k + 1 + j.val) (u + v) / esymmFin (n - k + j.val) (u + v)
    have hqu : ∀ j, 0 < qu j := fun j =>
      div_pos (esymmFin_pos (by omega) hu) (esymmFin_pos (by omega) hu)
    have hqv : ∀ j, 0 < qv j := fun j =>
      div_pos (esymmFin_pos (by omega) hv) (esymmFin_pos (by omega) hv)
    have hml : ∀ j : Fin k, qu j + qv j ≤ quv j := fun j => by
      have h := marcus_lopes_superadd (n - k + 1 + j.val) (by omega) Finset.univ (by simp; omega)
        u v (fun i _ => hu i) (fun i _ => hv i)
      rw [show n - k + 1 + j.val - 1 = n - k + j.val by omega] at h
      exact h
    calc
      (∏ j, qu j) ^ ((1 : ℝ) / k) + (∏ j, qv j) ^ ((1 : ℝ) / k)
          ≤ (∏ j, (qu j + qv j)) ^ ((1 : ℝ) / k) := geom_mean_superadd hk1 hqu hqv
      _ ≤ (∏ j, quv j) ^ ((1 : ℝ) / k) := by
          have hprod_le : ∏ j : Fin k, (qu j + qv j) ≤ ∏ j : Fin k, quv j := by
            have haux : ∀ (s : Finset (Fin k)), ∏ j ∈ s, (qu j + qv j) ≤ ∏ j ∈ s, quv j := by
              intro s; classical
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a t ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hml a) ih
                  (Finset.prod_nonneg fun j _ => le_of_lt (add_pos (hqu j) (hqv j)))
                  (le_trans (le_of_lt (add_pos (hqu a) (hqv a))) (hml a))
            exact haux Finset.univ
          exact Real.rpow_le_rpow (Finset.prod_nonneg fun j _ => le_of_lt (add_pos (hqu j) (hqv j)))
            hprod_le (by positivity)
  have hφ_smul : ∀ (c : ℝ), 0 < c → ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      φ (c • z) = c * φ z := by
    intro c hc z hz
    have hsc : ∀ m : ℕ, esymmFin m (c • z) = c ^ m * esymmFin m z := fun m => by
      simp only [esymmFin, esymmSet, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
    simp only [φ, hsc n, hsc (n - k)]
    have hpow : c ^ n * esymmFin n z / (c ^ (n - k) * esymmFin (n - k) z) =
        c ^ k * (esymmFin n z / esymmFin (n - k) z) := by
      have hsplit : c ^ n = c ^ (n - k) * c ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [hsplit]
      have hc0 : c ^ (n - k) ≠ 0 := pow_ne_zero _ (ne_of_gt hc)
      have he0 : esymmFin (n - k) z ≠ 0 := ne_of_gt (esymmFin_pos (Nat.sub_le n k) hz)
      field_simp [hc0, he0]
    rw [hpow, Real.mul_rpow (pow_nonneg (le_of_lt hc) k)
      (div_nonneg (le_of_lt (esymmFin_pos le_rfl hz)) (le_of_lt (esymmFin_pos (Nat.sub_le n k) hz)))]
    congr 1
    rw [← Real.rpow_natCast c k, ← Real.rpow_mul (le_of_lt hc)]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hk0, Real.rpow_one]
  -- Concavity of `φ`: `a * φ x + b * φ y ≤ φ (a • x + b • y)`.
  have hxy_pos : ∀ i, 0 < (a • x + b • y) i := hconv_set hx hy ha hb hab
  have hφ_conc : a * φ x + b * φ y ≤ φ (a • x + b • y) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · calc
          a * φ x + b * φ y = φ (a • x) + φ (b • y) := by rw [hφ_smul a ha' x hx, hφ_smul b hb' y hy]
          _ ≤ φ (a • x + b • y) := hφ_superadd (a • x) (b • y)
              (fun i => mul_pos ha' (hx i)) (fun i => mul_pos hb' (hy i))
  -- Reciprocal of a positive concave function is convex!
  simp only [smul_eq_mul]
  rw [hφ_inv (a • x + b • y) hxy_pos, hφ_inv x hx, hφ_inv y hy]
  have hfx : 0 < φ x := hφ_pos x hx
  have hfy : 0 < φ y := hφ_pos y hy
  have hfxy : 0 < φ (a • x + b • y) := hφ_pos (a • x + b • y) hxy_pos
  have hden : 0 < a * φ x + b * φ y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have hstep1 : (φ (a • x + b • y))⁻¹ ≤ (a * φ x + b * φ y)⁻¹ :=
    inv_anti₀ hden hφ_conc
  have hstep2 : (a * φ x + b * φ y)⁻¹ ≤ a * (φ x)⁻¹ + b * (φ y)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hden]
    have hident : (a * φ x + b * φ y) * (a * (φ x)⁻¹ + b * (φ y)⁻¹) - 1 =
        a * b * (φ x - φ y) ^ 2 / (φ x * φ y) := by
      field_simp [ne_of_gt hfx, ne_of_gt hfy]
      linear_combination (φ x * φ y * (a + b + 1)) * hab
    have hnn : 0 ≤ a * b * (φ x - φ y) ^ 2 / (φ x * φ y) :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hfx hfy).le
    linarith
  exact le_trans hstep1 hstep2

/-! ## 6. Matrix Convexity of $B \mapsto \sigma_k(B^{-1})^{1/k}$ on $\{B > 0\}$ -/

/-- Exact 1st and 2nd derivative of a finite product `s ↦ ∏ i ∈ S, g i s`. -/
private lemma hasDerivAt_finset_prod_of_deriv {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g g' : ι → ℝ → ℝ) (t : ℝ) (hg : ∀ i ∈ S, HasDerivAt (g i) (g' i t) t) :
    HasDerivAt (fun s => ∏ i ∈ S, g i s)
      (∑ i ∈ S, g' i t * ∏ r ∈ S.erase i, g r t) t := by
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a S ha ih =>
    have hga : HasDerivAt (g a) (g' a t) t := hg a (Finset.mem_insert_self a S)
    have hgS : HasDerivAt (fun s => ∏ i ∈ S, g i s)
        (∑ i ∈ S, g' i t * ∏ r ∈ S.erase i, g r t) t :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hprod := hga.mul hgS
    have hfun : (fun s => ∏ i ∈ insert a S, g i s) = fun s => g a s * ∏ i ∈ S, g i s := by
      funext s; exact Finset.prod_insert ha
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : a ∉ S.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    have her : (insert a S).erase i = insert a (S.erase i) := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_insert]
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      by_cases hra : r = a
      · subst hra; simp [hne]
      · simp [hra]
    rw [her, Finset.prod_insert hia]
    ring

private lemma hasDeriv2At_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g g' g'' : ι → ℝ → ℝ)
    (hg : ∀ i ∈ S, ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (g i) (g' i s) s)
    (hg' : ∀ i ∈ S, HasDerivAt (g' i) (g'' i 0) 0) :
    HasDerivAt (fun s => ∑ i ∈ S, g' i s * ∏ r ∈ S.erase i, g r s)
      ((∑ i ∈ S, g'' i 0 * ∏ r ∈ S.erase i, g r 0) +
       ∑ i ∈ S, ∑ j ∈ S.erase i, g' i 0 * g' j 0 * ∏ r ∈ (S.erase i).erase j, g r 0) 0 := by
  have hterm : ∀ i ∈ S,
      HasDerivAt (fun s => g' i s * ∏ r ∈ S.erase i, g r s)
        (g'' i 0 * ∏ r ∈ S.erase i, g r 0 +
         ∑ j ∈ S.erase i, g' i 0 * g' j 0 * ∏ r ∈ (S.erase i).erase j, g r 0) 0 := by
    intro i hi
    have hprod := hasDerivAt_finset_prod_of_deriv (S.erase i) g g' 0
      (fun r hr => (hg r (Finset.mem_of_mem_erase hr)).self_of_nhds)
    have hmul := (hg' i hi).mul hprod
    refine hmul.congr_deriv ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]

/-- Exact 1st and 2nd derivatives of `s ↦ elemSymmMatrix k (A s)` at `0` when `A 0 = diag λ`,
`A'(0) = X`, `A''(0) = Y` (with `X` symmetric). -/
private lemma hasDeriv_and_deriv2_elemSymmMatrix_diag {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A A' : ℝ → Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : A 0 = Matrix.diagonal lam)
    (hA'_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt A (A' s) s)
    (hA'0 : A' 0 = X)
    (hXsym : X.IsHermitian)
    (hA''0 : HasDerivAt A' Y 0) :
    HasDerivAt (fun s => elemSymmMatrix k (A s))
      (∑ i : Fin n, X i i * esymmSet (Finset.univ.erase i) (k - 1) lam) 0 ∧
    HasDerivAt (fun s => deriv (fun t => elemSymmMatrix k (A t)) s)
      ((∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
       ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
         (X i i * X j j - (X i j) ^ 2) *
           (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) 0 := by
  classical
  -- First show `elemSymmMatrix m ∘ A` has exact 1st and 2nd derivatives for EVERY `m ≤ n` via Vandermonde!
  have hdiff_m : ∀ m ≤ n,
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => elemSymmMatrix m (A t))
        (fderiv ℝ (elemSymmMatrix m) (A s) (A' s)) s) ∧
      DifferentiableAt ℝ (fun s => fderiv ℝ (elemSymmMatrix m) (A s) (A' s)) 0 := by
    intro m hm
    have hsm : ContDiff ℝ ∞ (elemSymmMatrix (N := n) m) := contDiff_elemSymmMatrix m hm
    refine ⟨?_, ?_⟩
    · filter_upwards [hA'_ev] with s hs
      exact ((hsm.differentiable (by simp) (A s)).hasFDerivAt).comp_hasDerivAt s hs
    · have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (elemSymmMatrix (N := n) m)) (A 0) :=
        ((hsm.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
      have hfd_comp : DifferentiableAt ℝ (fun s => fderiv ℝ (elemSymmMatrix (N := n) m) (A s)) 0 :=
        hfd_diff.comp 0 hA'_ev.self_of_nhds.differentiableAt
      exact hfd_comp.clm_apply hA''0.differentiableAt
  let d1 : ℕ → ℝ := fun m => deriv (fun t => elemSymmMatrix m (A t)) 0
  let d2 : ℕ → ℝ := fun m => deriv (fun s => deriv (fun t => elemSymmMatrix m (A t)) s) 0
  have hd1_at : ∀ m ≤ n, HasDerivAt (fun t => elemSymmMatrix m (A t)) (d1 m) 0 := fun m hm =>
    ((hdiff_m m hm).1.self_of_nhds).differentiableAt.hasDerivAt
  have hd2_at : ∀ m ≤ n, HasDerivAt (fun s => deriv (fun t => elemSymmMatrix m (A t)) s) (d2 m) 0 := by
    intro m hm
    have hev : (fun s => deriv (fun t => elemSymmMatrix m (A t)) s) =ᶠ[𝓝 (0 : ℝ)]
        fun s => fderiv ℝ (elemSymmMatrix m) (A s) (A' s) :=
      (hdiff_m m hm).1.mono fun s hs => hs.deriv
    have hdiff_d : DifferentiableAt ℝ (fun s => deriv (fun t => elemSymmMatrix m (A t)) s) 0 :=
      (hdiff_m m hm).2.congr_of_eventuallyEq hev
    exact hdiff_d.hasDerivAt
  -- For any `u : ℝ`, compute 1st and 2nd derivatives of `P_u(s) = (1 + u • A s).det` TWO ways!
  have hgen : ∀ u : ℝ,
      (∑ m ∈ Finset.range (n + 1), u ^ m * d1 m =
        ∑ i : Fin n, u * X i i * ∏ r ∈ Finset.univ.erase i, (1 + u * lam r)) ∧
      (∑ m ∈ Finset.range (n + 1), u ^ m * d2 m =
        (∑ i : Fin n, u * Y i i * ∏ r ∈ Finset.univ.erase i, (1 + u * lam r)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          u ^ 2 * (X i i * X j j - (X i j) ^ 2) *
            ∏ r ∈ (Finset.univ.erase i).erase j, (1 + u * lam r)) := by
    intro u
    -- Way 1: from `det_one_add_smul`, `(1 + u • A s).det = ∑ m ≤ n, u^m * elemSymmMatrix m (A s)`.
    have hdet_eq : (fun s => (1 + u • A s).det) =
        fun s => ∑ m ∈ Finset.range (n + 1), u ^ m * elemSymmMatrix m (A s) :=
      funext fun s => det_one_add_smul (A s) u
    have hway1_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => (1 + u • A t).det)
          (∑ m ∈ Finset.range (n + 1), u ^ m * deriv (fun t => elemSymmMatrix m (A t)) s) s := by
      have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ m ∈ Finset.range (n + 1),
          HasDerivAt (fun t => elemSymmMatrix m (A t))
            (deriv (fun t => elemSymmMatrix m (A t)) s) s := by
        rw [Filter.eventually_all_finset]
        intro m hm
        exact (hdiff_m m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).1.mono fun s hs =>
          hs.differentiableAt.hasDerivAt
      filter_upwards [hall] with s hs
      rw [hdet_eq]
      exact HasDerivAt.fun_sum fun m hm => (hs m hm).const_mul (u ^ m)
    have hway1_d1 : HasDerivAt (fun t => (1 + u • A t).det)
        (∑ m ∈ Finset.range (n + 1), u ^ m * d1 m) 0 := hway1_ev.self_of_nhds
    have hway1_d2 : HasDerivAt (fun s => deriv (fun t => (1 + u • A t).det) s)
        (∑ m ∈ Finset.range (n + 1), u ^ m * d2 m) 0 := by
      have hev : (fun s => deriv (fun t => (1 + u • A t).det) s) =ᶠ[𝓝 (0 : ℝ)]
          fun s => ∑ m ∈ Finset.range (n + 1), u ^ m * deriv (fun t => elemSymmMatrix m (A t)) s :=
        hway1_ev.mono fun s hs => hs.deriv
      have hd : HasDerivAt (fun s => ∑ m ∈ Finset.range (n + 1),
            u ^ m * deriv (fun t => elemSymmMatrix m (A t)) s)
          (∑ m ∈ Finset.range (n + 1), u ^ m * d2 m) 0 :=
        HasDerivAt.fun_sum fun m hm =>
          (hd2_at m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).const_mul (u ^ m)
      exact hd.congr_of_eventuallyEq hev
    -- Way 2: Leibniz determinant expansion `∑ π, sign π * ∏ i, (1 + u • A s) (π i) i`!
    let Mentry : Fin n → Fin n → ℝ → ℝ := fun i j s =>
      (if i = j then (1 : ℝ) else 0) + u * A s i j
    let Mentry' : Fin n → Fin n → ℝ → ℝ := fun i j s => u * A' s i j
    let Mentry'' : Fin n → Fin n → ℝ → ℝ := fun i j _ => u * Y i j
    have hEntry_d1 : ∀ i j : Fin n, ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (Mentry i j) (Mentry' i j s) s := by
      intro i j
      filter_upwards [hA'_ev] with s hs
      have hproj : HasDerivAt (fun t => A t i j) (A' s i j) s := by
        let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
            (Matrix.ofContinuousLinearEquiv ℝ).symm.toContinuousLinearMap)
        exact L.hasFDerivAt.comp_hasDerivAt s hs
      exact (hproj.const_mul u).const_add (if i = j then (1 : ℝ) else 0)
    have hEntry_d2 : ∀ i j : Fin n, HasDerivAt (Mentry' i j) (Mentry'' i j 0) 0 := by
      intro i j
      let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
          (Matrix.ofContinuousLinearEquiv ℝ).symm.toContinuousLinearMap)
      exact (L.hasFDerivAt.comp_hasDerivAt 0 hA''0).const_mul u
    have hM0 : ∀ i j : Fin n, Mentry i j 0 = if i = j then 1 + u * lam i else 0 := by
      intro i j
      simp only [Mentry, hA0, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij]
    have hM'0 : ∀ i j : Fin n, Mentry' i j 0 = u * X i j := fun i j => by
      simp [Mentry', hA'0]
    have hdet_leib : (fun s => (1 + u • A s).det) =
        fun s => ∑ π : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin n, Mentry (π i) i s := by
      funext s
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Mentry, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
    have hway2_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => (1 + u • A t).det)
          (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∑ i : Fin n, Mentry' (π i) i s * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r s) s := by
      have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (i j : Fin n),
          HasDerivAt (Mentry i j) (Mentry' i j s) s := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
        exact hEntry_d1 i j
      filter_upwards [hall] with s hs
      rw [hdet_leib]
      refine HasDerivAt.fun_sum fun π _ => ?_
      exact (hasDerivAt_finset_prod_of_deriv Finset.univ (fun i => Mentry (π i) i)
        (fun i => Mentry' (π i) i) s (fun i _ => hs (π i) i)).const_mul _
    have hway2_d1 : HasDerivAt (fun t => (1 + u • A t).det)
        (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∑ i : Fin n, Mentry' (π i) i 0 * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r 0) 0 :=
      hway2_ev.self_of_nhds
    have hway2_d2 : HasDerivAt (fun s => deriv (fun t => (1 + u • A t).det) s)
        (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ((∑ i : Fin n, Mentry'' (π i) i 0 * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r 0) +
           ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
             Mentry' (π i) i 0 * Mentry' (π j) j 0 *
               ∏ r ∈ (Finset.univ.erase i).erase j, Mentry (π r) r 0)) 0 := by
      have hev : (fun s => deriv (fun t => (1 + u • A t).det) s) =ᶠ[𝓝 (0 : ℝ)]
          fun s => ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∑ i : Fin n, Mentry' (π i) i s * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r s :=
        hway2_ev.mono fun s hs => hs.deriv
      have hd : HasDerivAt
          (fun s => ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ∑ i : Fin n, Mentry' (π i) i s * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r s)
          (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
            ((∑ i : Fin n, Mentry'' (π i) i 0 * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r 0) +
             ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
               Mentry' (π i) i 0 * Mentry' (π j) j 0 *
                 ∏ r ∈ (Finset.univ.erase i).erase j, Mentry (π r) r 0)) 0 := by
        refine HasDerivAt.fun_sum fun π _ => ?_
        exact (hasDeriv2At_finset_prod Finset.univ (fun i => Mentry (π i) i)
          (fun i => Mentry' (π i) i) (fun i => Mentry'' (π i) i)
          (fun i _ => hEntry_d1 (π i) i) (fun i _ => hEntry_d2 (π i) i)).const_mul _
      exact hd.congr_of_eventuallyEq hev
    -- Helper: if `π r = r` for all `r ≠ i`, then `π = 1`.
    have hperm_fix1 : ∀ (π : Equiv.Perm (Fin n)) (i : Fin n),
        (∀ r ∈ Finset.univ.erase i, π r = r) → π = 1 := by
      intro π i hfix
      refine Equiv.ext fun r => ?_
      change π r = r
      by_cases hr : r = i
      · subst hr
        by_contra hne
        have hmem : π r ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        have := hfix (π r) hmem
        exact hne (π.injective this)
      · exact hfix r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩)
    -- Helper: if `π r = r` for all `r ∉ {i, j}` (`j ≠ i`), then `π = 1` or `π = Equiv.swap i j`.
    have hperm_fix2 : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), j ≠ i →
        (∀ r ∈ (Finset.univ.erase i).erase j, π r = r) → π = 1 ∨ π = Equiv.swap i j := by
      intro π i j hji hfix
      by_cases hpi : π i = i
      · left
        refine hperm_fix1 π j fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        by_cases hri : r = i
        · rw [hri, hpi]
        · exact hfix r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩⟩)
      · right
        have hpi_j : π i = j := by
          by_contra hne
          have hmem : π i ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ _⟩⟩
          exact hpi (π.injective (hfix (π i) hmem))
        have hpj_i : π j = i := by
          by_contra hne
          have hne_j : π j ≠ j := fun h => hji (π.injective (h.trans hpi_j.symm))
          have hmem : π j ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨hne_j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
          exact hne_j (π.injective (hfix (π j) hmem))
        refine Equiv.ext fun r => ?_
        by_cases hri : r = i
        · subst hri; simp [hpi_j]
        · by_cases hrj : r = j
          · subst hrj; simp [hpj_i]
          · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
            exact hfix r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩⟩)
    -- Collapse the 1st-order sum to `π = 1`.
    have hcollapse1 : ∀ (c : Fin n → Fin n → ℝ),
        (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∑ i : Fin n, c (π i) i * ∏ r ∈ Finset.univ.erase i, Mentry (π r) r 0) =
        ∑ i : Fin n, c i i * ∏ r ∈ Finset.univ.erase i, (1 + u * lam r) := by
      intro c
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
          id_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; refine Finset.prod_congr rfl fun r _ => by rw [hM0]; simp
      · intro π _ hπ1
        have hzero : ∀ i : Fin n, ∏ r ∈ Finset.univ.erase i, Mentry (π r) r 0 = 0 := fun i => by
          have hex : ∃ r ∈ Finset.univ.erase i, π r ≠ r := by
            by_contra hall; push Not at hall; exact hπ1 (hperm_fix1 π i hall)
          obtain ⟨r₀, hr₀, hne⟩ := hex
          exact Finset.prod_eq_zero hr₀ (by rw [hM0]; simp [hne])
        simp_rw [hzero, mul_zero, Finset.sum_const_zero, mul_zero]
      · intro h1; exact (h1 (Finset.mem_univ _)).elim
    -- Collapse the 2nd-order cross sum to `π = 1` and `π = Equiv.swap i j`.
    have hcollapse2 :
        (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            Mentry' (π i) i 0 * Mentry' (π j) j 0 *
              ∏ r ∈ (Finset.univ.erase i).erase j, Mentry (π r) r 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          u ^ 2 * (X i i * X j j - (X i j) ^ 2) *
            ∏ r ∈ (Finset.univ.erase i).erase j, (1 + u * lam r) := by
      -- Swap `π` inside `(i, j)`!
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hne_sw : Equiv.swap i j ≠ (1 : Equiv.Perm (Fin n)) := by
        intro h
        have := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) h
        simp [Equiv.swap_apply_left] at this
        exact hji this
      have hsupp : ∀ π : Equiv.Perm (Fin n), π ∉ ({1, Equiv.swap i j} : Finset (Equiv.Perm (Fin n))) →
          ((Equiv.Perm.sign π : ℤ) : ℝ) *
            (Mentry' (π i) i 0 * Mentry' (π j) j 0 *
              ∏ r ∈ (Finset.univ.erase i).erase j, Mentry (π r) r 0) = 0 := by
        intro π hπ
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hπ
        have hex : ∃ r ∈ (Finset.univ.erase i).erase j, π r ≠ r := by
          by_contra hall; push Not at hall
          rcases hperm_fix2 π i j hji hall with h1 | h2
          · exact hπ.1 h1
          · exact hπ.2 h2
        obtain ⟨r₀, hr₀, hne⟩ := hex
        rw [Finset.prod_eq_zero hr₀ (by rw [hM0]; simp [hne]), mul_zero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap i j} : Finset _))
        (fun π _ hπ => hsupp π hπ),
        Finset.sum_pair hne_sw.symm]
      have hprod_id : ∏ r ∈ (Finset.univ.erase i).erase j, Mentry r r 0 =
          ∏ r ∈ (Finset.univ.erase i).erase j, (1 + u * lam r) :=
        Finset.prod_congr rfl fun r _ => by rw [hM0]; simp
      have hprod_sw : ∏ r ∈ (Finset.univ.erase i).erase j, Mentry (Equiv.swap i j r) r 0 =
          ∏ r ∈ (Finset.univ.erase i).erase j, (1 + u * lam r) :=
        Finset.prod_congr rfl fun r hr => by
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
          rw [Equiv.swap_apply_of_ne_of_ne hri hrj, hM0]; simp
      have hXji : X j i = X i j := by
        have h := congrFun (congrFun hXsym i) j
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using h
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
        Equiv.Perm.sign_swap hji.symm, Units.val_neg, Int.cast_neg, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hM'0, hprod_id, hprod_sw, hXji]
      ring
    refine ⟨?_, ?_⟩
    · rw [hway1_d1.unique hway2_d1]
      simpa [hM'0] using hcollapse1 (fun a b => Mentry' a b 0)
    · rw [hway1_d2.unique hway2_d2]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hcollapse1 (fun a b => Mentry'' a b 0), hcollapse2]
  -- Extract coefficient of `u ^ k` in both generating-function identities!
  have hd1_eq : d1 k = ∑ i : Fin n, X i i * esymmSet (Finset.univ.erase i) (k - 1) lam := by
    have hpoly : ∀ u : ℝ,
        ∑ m ∈ Finset.range (n + 1), u ^ m * d1 m =
        ∑ m ∈ Finset.range (n + 1), u ^ m *
          (if 1 ≤ m then ∑ i : Fin n, X i i * esymmSet (Finset.univ.erase i) (m - 1) lam else 0) := by
      intro u
      rw [(hgen u).1]
      simp_rw [prod_one_add_mul_eq_sum_esymmSet, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_range_succ' (f := fun m => u ^ m *
        (if 1 ≤ m then ∑ i : Fin n, X i i * esymmSet (Finset.univ.erase i) (m - 1) lam else 0)) n]
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero, Nat.le_add_left,
        Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]
      have hlast : ∑ i : Fin n, u * X i i * (u ^ n * esymmSet (Finset.univ.erase i) n lam) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hlt : (Finset.univ.erase i).card < n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        rw [esymmSet_of_gt hlt, mul_zero, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    have heq := coeff_eq_of_sum_pow_eq hpoly (Nat.lt_succ_of_le hkn)
    simpa [hk1] using heq
  have hd2_eq : d2 k =
      (∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (X i i * X j j - (X i j) ^ 2) *
          (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0) := by
    have hpoly : ∀ u : ℝ,
        ∑ m ∈ Finset.range (n + 1), u ^ m * d2 m =
        ∑ m ∈ Finset.range (n + 1), u ^ m *
          ((if 1 ≤ m then ∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (m - 1) lam else 0) +
           (if 2 ≤ m then ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (X i i * X j j - (X i j) ^ 2) * esymmSet ((Finset.univ.erase i).erase j) (m - 2) lam
            else 0)) := by
      intro u
      rw [(hgen u).2]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · -- Term 1 (identical to `d1`!).
        simp_rw [prod_one_add_mul_eq_sum_esymmSet, Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_range_succ' (f := fun m => u ^ m *
          (if 1 ≤ m then ∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (m - 1) lam else 0)) n]
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero, Nat.le_add_left,
          Nat.add_sub_cancel]
        rw [Finset.sum_range_succ]
        have hlast : ∑ i : Fin n, u * Y i i * (u ^ n * esymmSet (Finset.univ.erase i) n lam) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hlt : (Finset.univ.erase i).card < n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          rw [esymmSet_of_gt hlt, mul_zero, mul_zero]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      · -- Term 2 (`u^2 * ... * esymmSet (univ \ {i, j}) r lam`).
        simp_rw [prod_one_add_mul_eq_sum_esymmSet, Finset.mul_sum]
        -- Swap sums: move `r ∈ range (n + 1)` outermost.
        have hswap2 :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ r ∈ Finset.range (n + 1),
              u ^ 2 * (X i i * X j j - (X i j) ^ 2) *
                (u ^ r * esymmSet ((Finset.univ.erase i).erase j) r lam)) =
            ∑ r ∈ Finset.range (n + 1), u ^ (r + 2) *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (X i i * X j j - (X i j) ^ 2) * esymmSet ((Finset.univ.erase i).erase j) r lam := by
          calc
            _ = ∑ i : Fin n, ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.univ.erase i,
                  u ^ 2 * (X i i * X j j - (X i j) ^ 2) *
                    (u ^ r * esymmSet ((Finset.univ.erase i).erase j) r lam) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ r ∈ Finset.range (n + 1), ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                  u ^ 2 * (X i i * X j j - (X i j) ^ 2) *
                    (u ^ r * esymmSet ((Finset.univ.erase i).erase j) r lam) := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
        rw [hswap2]
        -- Terms with `r ≥ n - 1` vanish because `((univ.erase i).erase j).card = n - 2 < r`!
        have hvan : ∀ r : ℕ, n - 1 ≤ r →
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (X i i * X j j - (X i j) ^ 2) * esymmSet ((Finset.univ.erase i).erase j) r lam) = 0 := by
          intro r hr
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
          have hlt : ((Finset.univ.erase i).erase j).card < r := by
            rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            have h2n : 2 ≤ n := by
              have hcard := Finset.card_pos.mpr ⟨j, hj⟩
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
              omega
            omega
          rw [esymmSet_of_gt hlt, mul_zero]
        -- Compare both sides by reindexing `m = r + 2` for `r ≤ n - 2`.
        rcases n with _ | _ | n'
        · simp
        · -- `n = 1`: `univ.erase i` is empty!
          simp only [Nat.reduceAdd]
          have hempty : ∀ (r : ℕ), (∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i,
              (X i i * X j j - (X i j) ^ 2) * esymmSet ((Finset.univ.erase i).erase j) r lam) = 0 := by
            intro r
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
            exact ((Finset.mem_erase.mp hj).1 (Subsingleton.elim j i)).elim
          simp [hempty]
        · -- `n = n' + 2`: drop `r = n' + 1` and `r = n' + 2` on LHS, and `m = 0, 1` on RHS!
          rw [Finset.sum_range_succ, hvan (n' + 2) (by omega), mul_zero, add_zero,
            Finset.sum_range_succ, hvan (n' + 1) (by omega), mul_zero, add_zero]
          rw [Finset.sum_range_succ' (f := fun m => u ^ m * (if 2 ≤ m then _ else 0)) (n' + 2),
            Finset.sum_range_succ' (f := fun m => u ^ (m + 1) * (if 2 ≤ m + 1 then _ else 0)) (n' + 1)]
          simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [show 2 ≤ r + 1 + 1 by omega, ↓reduceIte,
            show r + 1 + 1 = r + 2 by omega, Nat.add_sub_cancel]
    have heq := coeff_eq_of_sum_pow_eq hpoly (Nat.lt_succ_of_le hkn)
    simp only [hk1, ↓reduceIte] at heq
    rw [heq]
    congr 1
    by_cases h2 : 2 ≤ k
    · simp [h2]
    · simp [h2]
  exact ⟨hd1_eq ▸ hd1_at k hkn, hd2_eq ▸ hd2_at k hkn⟩

/-- **Matrix Inverse-Concavity of $\sigma_k^{1/k}$**:
for every $1 \le k \le n$, the function $B \mapsto \sigma_k(B^{-1})^{1/k}$ is **convex** on
the cone of symmetric positive definite matrices $\{B : B > 0\}$. -/
theorem convexOn_elemSymmMatrix_inv_rpow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ConvexOn ℝ {B : Matrix (Fin n) (Fin n) ℝ | B.PosDef}
      (fun B => (elemSymmMatrix k B⁻¹) ^ ((1 : ℝ) / k)) := by
  have hconv_pd : Convex ℝ {B : Matrix (Fin n) (Fin n) ℝ | B.PosDef} := by
    intro B₁ hB₁ B₂ hB₂ a b ha hb hab
    change (a • B₁ + b • B₂).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hsym : (a • B₁ + b • B₂).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have h1 := hB₁.isHermitian
      have h2 := hB₂.isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
      simp [Matrix.transpose_add, Matrix.transpose_smul, h1, h2]
    refine ⟨hsym, fun v hv => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hB₁).2 hv
    have h2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hB₂).2 hv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  refine ⟨hconv_pd, fun B₁ hB₁ B₂ hB₂ a b ha hb hab => ?_⟩
  -- Reduce to 1D convexity of `g(t) = (elemSymmMatrix k (B₁ + t • (B₂ - B₁))⁻¹)^(1/k)` on `[0, 1]`!
  let H : Matrix (Fin n) (Fin n) ℝ := B₂ - B₁
  have hH_sym : H.IsHermitian := hB₂.isHermitian.sub hB₁.isHermitian
  let L : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => B₁ + t • H
  let g : ℝ → ℝ := fun t => (elemSymmMatrix k (L t)⁻¹) ^ ((1 : ℝ) / k)
  have hL_pd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (L t).PosDef := fun t ht => by
    have heq : L t = (1 - t) • B₁ + t • B₂ := by
      simp only [L, H, smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact hconv_pd hB₁ hB₂ (by linarith [ht.2]) ht.1 (by ring)
  -- At EVERY `t₀ ∈ [0, 1]`, prove `g` is `C^2` in a neighborhood of `t₀` AND `0 ≤ (deriv^[2] g) t₀`!
  have hpoint : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      ContinuousAt g t₀ ∧ DifferentiableAt ℝ g t₀ ∧
      DifferentiableAt ℝ (deriv g) t₀ ∧ 0 ≤ deriv (deriv g) t₀ := by
    intro t₀ ht₀
    let B : Matrix (Fin n) (Fin n) ℝ := L t₀
    have hB_pd : B.PosDef := hL_pd t₀ ht₀
    -- Diagonalize `B` by `Q = sortedEigenMat hB_pd.isHermitian`: `Qᵀ B Q = diag μ` (`μ > 0`)!
    let Q := sortedEigenMat hB_pd.isHermitian
    have hQ : Qᵀ * Q = 1 := sortedEigenMat_transpose_mul hB_pd.isHermitian
    have hQ' : Q * Qᵀ = 1 := sortedEigenMat_mul_transpose hB_pd.isHermitian
    let μ : Fin n → ℝ := sortedEig hB_pd.isHermitian
    have hμ : ∀ i, 0 < μ i := fun i => by
      simpa [μ, sortedEig] using hB_pd.eigenvalues_pos (sortedPerm hB_pd.isHermitian i)
    have hdiagB : Qᵀ * B * Q = Matrix.diagonal μ := rotMat_sortedEigenMat hB_pd.isHermitian
    let Htilde : Matrix (Fin n) (Fin n) ℝ := Qᵀ * H * Q
    have hHt_sym : Htilde.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hHs := hH_sym
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hHs
      simp [Htilde, Matrix.transpose_mul, hHs, Matrix.mul_assoc]
    -- Shift to `s = t - t₀`: `g (t₀ + s) = h s` where `h s = (elemSymmMatrix k (A s)) ^ (1/k)`,
    -- `A s = (diag μ + s • Htilde)⁻¹`.
    let lam : Fin n → ℝ := fun i => (μ i)⁻¹
    have hlam : ∀ i, 0 < lam i := fun i => inv_pos.mpr (hμ i)
    let D0 : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal μ
    have hD0_pd : D0.PosDef := Matrix.PosDef.diagonal hμ
    have hD0_unit : IsUnit D0.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun i _ => hμ i))
    have hD0_inv : D0⁻¹ = Matrix.diagonal lam := by
      have hmul : D0 * Matrix.diagonal lam = 1 := by
        ext i j; simp only [D0, lam, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hμ i))]
        · simp [hij]
      exact Matrix.inv_eq_right_inv hmul
    let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (D0 + s • Htilde)⁻¹
    let h : ℝ → ℝ := fun s => (elemSymmMatrix k (A s)) ^ ((1 : ℝ) / k)
    have hgh : ∀ s : ℝ, g (t₀ + s) = h s := fun s => by
      have hLs : L (t₀ + s) = B + s • H := by simp only [L, B, add_smul]; abel
      have hrot : Qᵀ * (B + s • H) * Q = D0 + s • Htilde := by
        simp only [D0, Htilde, ← hdiagB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hinv_rot : Qᵀ * (B + s • H)⁻¹ * Q = (D0 + s • Htilde)⁻¹ := by
        by_cases hu : IsUnit (B + s • H).det
        · have h1 : (D0 + s • Htilde) * (Qᵀ * (B + s • H)⁻¹ * Q) = 1 := by
            rw [← hrot]
            calc
              (Qᵀ * (B + s • H) * Q) * (Qᵀ * (B + s • H)⁻¹ * Q)
                  = Qᵀ * ((B + s • H) * ((Q * Qᵀ) * (B + s • H)⁻¹)) * Q := by simp [Matrix.mul_assoc]
              _ = Qᵀ * ((B + s • H) * (B + s • H)⁻¹) * Q := by rw [hQ', Matrix.one_mul]
              _ = Qᵀ * 1 * Q := by rw [Matrix.mul_nonsing_inv _ hu]
              _ = 1 := by rw [Matrix.mul_one, hQ]
          exact (Matrix.inv_eq_right_inv h1).symm
        · have hdet_eq : (D0 + s • Htilde).det = (B + s • H).det := by
            rw [← hrot, Matrix.det_mul, Matrix.det_mul, mul_comm (Qᵀ.det), mul_assoc,
              ← Matrix.det_mul, hQ, Matrix.det_one, mul_one]
          have hnu : ¬ IsUnit (D0 + s • Htilde).det := by rwa [hdet_eq]
          rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_non_unit _ hu,
            Ring.inverse_non_unit _ hnu, zero_smul, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
      simp only [g, h, A, hLs, ← hinv_rot, elemSymmMatrix_conj_orth k hQ]
    -- Show `A` has 1st and 2nd derivatives near `0`!
    have hD0_inv_unit : IsUnit (D0⁻¹).det := by
      rw [hD0_inv, Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun i _ => hlam i))
    have hA_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt A (-A s * Htilde * A s) s := by
      have h := hasDerivAt_inv_add_smul (B := D0⁻¹) (W := Htilde) hD0_inv_unit
      have hinv_inv : (D0⁻¹)⁻¹ = D0 := Matrix.nonsing_inv_nonsing_inv D0 hD0_unit
      simpa only [A, hinv_inv] using h
    have hA0 : A 0 = Matrix.diagonal lam := by simp [A, hD0_inv]
    let X : Matrix (Fin n) (Fin n) ℝ := -Matrix.diagonal lam * Htilde * Matrix.diagonal lam
    let Y : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (Matrix.diagonal lam * Htilde * Matrix.diagonal lam * Htilde * Matrix.diagonal lam)
    have hXsym : X.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hHs := hHt_sym
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hHs
      have hneg : X = -(Matrix.diagonal lam * Htilde * Matrix.diagonal lam) := by
        simp only [X, Matrix.neg_mul]
      rw [hneg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.diagonal_transpose, hHs]
      simp only [Htilde, Matrix.mul_assoc]
    have hA''0 : HasDerivAt (fun s => -A s * Htilde * A s) Y 0 := by
      have hA0_d : HasDerivAt A X 0 := by
        simpa only [hA0, X] using hA_ev.self_of_nhds
      have h1 : HasDerivAt (fun s => -A s * Htilde) (-X * Htilde) 0 := by
        simpa [Matrix.neg_mul] using (hA0_d.neg).mul_const Htilde
      have hprod := h1.mul hA0_d
      refine hprod.congr_deriv ?_
      simp only [hA0, X, Y, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, two_smul]
    -- Show `elemSymmMatrix k (A s) > 0` near `0` (since `(D0 + s • Htilde).PosDef` near `0`)!
    have hpd_ev : ∀ᶠ s in 𝓝 (0 : ℝ), (D0 + s • Htilde).PosDef :=
      eventually_posDef_add_smul hD0_pd hHt_sym
    have hσ_pos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < elemSymmMatrix k (A s) := by
      filter_upwards [hpd_ev] with s hs
      obtain ⟨_, hAs_pd, _⟩ := posDef_inv_and_admissible (gardingCone n k hk1 hkn) hs
      rw [elemSymmMatrix_eq_esymmFin_sortedEig hAs_pd.isHermitian k]
      exact esymmFin_pos hkn fun i => by
        simpa [sortedEig] using hAs_pd.eigenvalues_pos (sortedPerm hAs_pd.isHermitian i)
    -- Apply our exact diagonal 1st and 2nd derivative lemma to `A`!
    obtain ⟨hσ_d1, hσ_d2⟩ := hasDeriv_and_deriv2_elemSymmMatrix_diag hk1 hkn hA0 hA_ev
      (by simp [hA0, X]) hXsym hA''0
    -- Also apply it to the DIAGONAL ray `A_diag s = (D0 + s • diag (fun i => Htilde i i))⁻¹`!
    let hd : Fin n → ℝ := fun i => Htilde i i
    let Hdiag : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hd
    have hHdiag_sym : Hdiag.IsHermitian := Matrix.isHermitian_diagonal hd
    let Adiag : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (D0 + s • Hdiag)⁻¹
    let hdiag : ℝ → ℝ := fun s => (elemSymmMatrix k (Adiag s)) ^ ((1 : ℝ) / k)
    have hAdiag_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt Adiag (-Adiag s * Hdiag * Adiag s) s := by
      have h := hasDerivAt_inv_add_smul (B := D0⁻¹) (W := Hdiag) hD0_inv_unit
      have hinv_inv : (D0⁻¹)⁻¹ = D0 := Matrix.nonsing_inv_nonsing_inv D0 hD0_unit
      simpa only [Adiag, hinv_inv] using h
    have hAdiag0 : Adiag 0 = Matrix.diagonal lam := by simp [Adiag, hD0_inv]
    let Xd : Matrix (Fin n) (Fin n) ℝ := -Matrix.diagonal lam * Hdiag * Matrix.diagonal lam
    let Yd : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (Matrix.diagonal lam * Hdiag * Matrix.diagonal lam * Hdiag * Matrix.diagonal lam)
    have hXdsym : Xd.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hneg : Xd = -(Matrix.diagonal lam * Hdiag * Matrix.diagonal lam) := by
        simp only [Xd, Matrix.neg_mul]
      rw [hneg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.diagonal_transpose, show Hdiagᵀ = Hdiag from Matrix.diagonal_transpose hd,
        Matrix.mul_assoc]
    have hAdiag''0 : HasDerivAt (fun s => -Adiag s * Hdiag * Adiag s) Yd 0 := by
      have h0 : HasDerivAt Adiag Xd 0 := by simpa only [hAdiag0, Xd] using hAdiag_ev.self_of_nhds
      have h1 : HasDerivAt (fun s => -Adiag s * Hdiag) (-Xd * Hdiag) 0 := by
        simpa [Matrix.neg_mul] using (h0.neg).mul_const Hdiag
      refine (h1.mul h0).congr_deriv ?_
      simp only [hAdiag0, Xd, Yd, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, two_smul]
    obtain ⟨hσd_d1, hσd_d2⟩ := hasDeriv_and_deriv2_elemSymmMatrix_diag hk1 hkn hAdiag0 hAdiag_ev
      (by simp [hAdiag0, Xd]) hXdsym hAdiag''0
    -- Compute `h'` and `h''` at `0` from chain rule for `rpow (1 / k)`!
    let p : ℝ := (1 : ℝ) / k
    have hrpow_chain : ∀ (F : ℝ → ℝ) (F1 F2 : ℝ),
        (∀ᶠ s in 𝓝 (0 : ℝ), 0 < F s) →
        (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ F s) →
        HasDerivAt F F1 0 →
        HasDerivAt (deriv F) F2 0 →
        (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => (F t) ^ p) (p * (F s) ^ (p - 1) * deriv F s) s) ∧
        HasDerivAt (fun s => deriv (fun t => (F t) ^ p) s)
          (p * (p - 1) * (F 0) ^ (p - 2) * F1 ^ 2 + p * (F 0) ^ (p - 1) * F2) 0 := by
      intro F F1 F2 hFpos hFdiff hFd1 hFd2
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => (F t) ^ p)
          (p * (F s) ^ (p - 1) * deriv F s) s := by
        filter_upwards [hFpos, hFdiff] with s hs_pos hs_diff
        have hr := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs_pos)) (p := p)).comp s
          hs_diff.hasDerivAt
        exact hr
      refine ⟨hev, ?_⟩
      have hderiv_ev : (fun s => deriv (fun t => (F t) ^ p) s) =ᶠ[𝓝 (0 : ℝ)]
          fun s => p * (F s) ^ (p - 1) * deriv F s := hev.mono fun s hs => hs.deriv
      have hF0pos : 0 < F 0 := hFpos.self_of_nhds
      have h1 : HasDerivAt (fun s => p * (F s) ^ (p - 1))
          (p * ((p - 1) * (F 0) ^ (p - 1 - 1) * F1)) 0 :=
        ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hF0pos)) (p := p - 1)).comp 0 hFd1).const_mul p
      have hmul := h1.mul hFd2
      refine (hmul.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
      rw [hFd1.deriv]
      have hp2 : p - 1 - 1 = p - 2 := by ring
      rw [hp2]; ring
    have hσ_diff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => elemSymmMatrix k (A t)) s := by
      filter_upwards [hA_ev] with s hs
      exact ((contDiff_elemSymmMatrix k hkn).differentiable (by simp) (A s)).comp s hs.differentiableAt
    have hσd_pos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < elemSymmMatrix k (Adiag s) := by
      filter_upwards [eventually_posDef_add_smul hD0_pd hHdiag_sym] with s hs
      obtain ⟨_, hAs_pd, _⟩ := posDef_inv_and_admissible (gardingCone n k hk1 hkn) hs
      rw [elemSymmMatrix_eq_esymmFin_sortedEig hAs_pd.isHermitian k]
      exact esymmFin_pos hkn fun i => by
        simpa [sortedEig] using hAs_pd.eigenvalues_pos (sortedPerm hAs_pd.isHermitian i)
    have hσd_diff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => elemSymmMatrix k (Adiag t)) s := by
      filter_upwards [hAdiag_ev] with s hs
      exact ((contDiff_elemSymmMatrix k hkn).differentiable (by simp) (Adiag s)).comp s hs.differentiableAt
    obtain ⟨hh_ev, hh_d2⟩ := hrpow_chain _ _ _ hσ_pos_ev hσ_diff_ev hσ_d1 hσ_d2
    obtain ⟨hhd_ev, hhd_d2⟩ := hrpow_chain _ _ _ hσd_pos_ev hσd_diff_ev hσd_d1 hσd_d2
    -- Step A: `0 ≤ deriv (deriv hdiag) 0` by scalar Marcus–Lopes convexity + `nonneg_peano2_of_convex`!
    have hhd_nn : 0 ≤ deriv (deriv hdiag) 0 := by
      let Ud : Set ℝ := {s : ℝ | ∀ i : Fin n, 0 < μ i + s * hd i}
      have hUd_nhds : Ud ∈ 𝓝 (0 : ℝ) := by
        have hopen : IsOpen Ud := by
          have heq : Ud = ⋂ i : Fin n, (fun s : ℝ => μ i + s * hd i) ⁻¹' Set.Ioi 0 := by
            ext s; simp [Ud]
          rw [heq]
          exact isOpen_iInter_of_finite fun i =>
            isOpen_Ioi.preimage (continuous_const.add (continuous_id.mul continuous_const))
        exact hopen.mem_nhds (by intro i; simpa using hμ i)
      have hhd_eq_on : ∀ s ∈ Ud, hdiag s = (esymmFin k (fun i => (μ i + s * hd i)⁻¹)) ^ p := by
        intro s hs
        have hmat : D0 + s • Hdiag = Matrix.diagonal (fun i => μ i + s * hd i) := by
          ext i j; simp only [D0, Hdiag, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
            smul_eq_mul]
          by_cases hij : i = j <;> simp [hij]
        have hinv_diag : Adiag s = Matrix.diagonal (fun i => (μ i + s * hd i)⁻¹) := by
          simp only [Adiag, hmat]
          refine Matrix.inv_eq_right_inv ?_
          ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hs i))]
          · simp [hij]
        simp only [hdiag, hinv_diag, elemSymmMatrix_diagonal, p]
      have hhd_conv : ConvexOn ℝ Ud hdiag := by
        have hUd_conv : Convex ℝ Ud := by
          intro s₁ hs₁ s₂ hs₂ α β hα hβ hαβ i
          simp only [smul_eq_mul]
          have heq : μ i + (α * s₁ + β * s₂) * hd i = α * (μ i + s₁ * hd i) + β * (μ i + s₂ * hd i) := by
            linear_combination (μ i) * hαβ.symm
          rw [heq]
          rcases eq_or_lt_of_le hα with rfl | hα'
          · have hβ1 : β = 1 := by linarith
            subst hβ1; simpa using hs₂ i
          · nlinarith [hs₁ i, hs₂ i]
        refine ⟨hUd_conv, fun s₁ hs₁ s₂ hs₂ α β hα hβ hαβ => ?_⟩
        have hs_mem : α • s₁ + β • s₂ ∈ Ud := hUd_conv hs₁ hs₂ hα hβ hαβ
        rw [hhd_eq_on _ hs_mem, hhd_eq_on _ hs₁, hhd_eq_on _ hs₂]
        have haff : (fun i => μ i + (α • s₁ + β • s₂) * hd i) =
            α • (fun i => μ i + s₁ * hd i) + β • (fun i => μ i + s₂ * hd i) := by
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination (μ i) * hαβ.symm
        have haff' : (fun i => (μ i + (α • s₁ + β • s₂) * hd i)⁻¹) =
            fun i => ((α • (fun j => μ j + s₁ * hd j) + β • (fun j => μ j + s₂ * hd j)) i)⁻¹ := by
          rw [← haff]
        rw [haff']
        exact (convexOn_esymmFin_inv_rpow hk1 hkn).2 hs₁ hs₂ hα hβ hαβ
      have hpeano := HasPeano2At.of_hasDerivAt_eq
        (hhd_ev.mono fun s hs => hs.differentiableAt.hasDerivAt) rfl hhd_d2
      rw [hhd_d2.deriv]
      exact nonneg_peano2_of_convex hUd_nhds hhd_conv hpeano
    -- Step B: Compare `deriv (deriv h) 0 - deriv (deriv hdiag) 0 ≥ 0`!
    have hdiff_nn : 0 ≤ deriv (deriv h) 0 - deriv (deriv hdiag) 0 := by
      rw [hh_d2.deriv, hhd_d2.deriv]
      -- Observe `A 0 = Adiag 0 = diag lam` and `X i i = Xd i i = -lam i^2 * hd i`!
      have hXdiag : ∀ i : Fin n, X i i = Xd i i := fun i => by
        simp [X, Xd, Hdiag, hd, Matrix.mul_apply, Matrix.diagonal_apply]
      have hX_entry : ∀ i j : Fin n, X i j = -(lam i * lam j * Htilde i j) := fun i j => by
        simp only [X, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro r _ hri; simp [hri.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro r _ hrj; simp [hrj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hXd_off : ∀ i j : Fin n, j ≠ i → Xd i j = 0 := fun i j hji => by
        simp only [Xd, Hdiag, Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, hji.symm, ↓reduceIte, neg_zero]
      have hY_entry : ∀ i : Fin n, Y i i = 2 * lam i ^ 2 * ∑ j : Fin n, lam j * (Htilde i j) ^ 2 := by
        intro i
        have hHsym : ∀ j, Htilde j i = Htilde i j := fun j => by
          have h := congrFun (congrFun hHt_sym i) j
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using h
        simp only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
          Finset.mul_sum]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, hHsym j]; ring
            · intro r _ hri; simp [hri.symm]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro r _ hrj; simp [hrj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro r _ hri; simp [hri]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hYd_entry : ∀ i : Fin n, Yd i i = 2 * lam i ^ 3 * (Htilde i i) ^ 2 := fun i => by
        simp only [Yd, Hdiag, hd, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, ↓reduceIte]
        ring
      have hY_diff : ∀ i : Fin n,
          Y i i - Yd i i = 2 * lam i ^ 2 * ∑ j ∈ Finset.univ.erase i, lam j * (Htilde i j) ^ 2 := by
        intro i
        rw [hY_entry i, hYd_entry i, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        ring
      have hF0_eq : elemSymmMatrix k (A 0) = elemSymmMatrix k (Adiag 0) := by rw [hA0, hAdiag0]
      have hF1_eq : (∑ i : Fin n, X i i * esymmSet (Finset.univ.erase i) (k - 1) lam) =
          ∑ i : Fin n, Xd i i * esymmSet (Finset.univ.erase i) (k - 1) lam :=
        Finset.sum_congr rfl fun i _ => by rw [hXdiag i]
      rw [hF0_eq, hF1_eq]
      -- The `F1^2` terms cancel identically! Only `p * (F 0)^(p - 1) * (F2 - F2_diag)` remains!
      have hfactor :
          (p * (p - 1) * elemSymmMatrix k (Adiag 0) ^ (p - 2) *
            (∑ i : Fin n, Xd i i * esymmSet (Finset.univ.erase i) (k - 1) lam) ^ 2 +
            p * elemSymmMatrix k (Adiag 0) ^ (p - 1) *
              ((∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
               ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                 (X i i * X j j - (X i j) ^ 2) *
                   (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0))) -
          (p * (p - 1) * elemSymmMatrix k (Adiag 0) ^ (p - 2) *
            (∑ i : Fin n, Xd i i * esymmSet (Finset.univ.erase i) (k - 1) lam) ^ 2 +
            p * elemSymmMatrix k (Adiag 0) ^ (p - 1) *
              ((∑ i : Fin n, Yd i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
               ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                 (Xd i i * Xd j j - (Xd i j) ^ 2) *
                   (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0))) =
          p * elemSymmMatrix k (Adiag 0) ^ (p - 1) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (2 * lam i ^ 2 * lam j * esymmSet (Finset.univ.erase i) (k - 1) lam -
               lam i ^ 2 * lam j ^ 2 *
                 (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) *
                (Htilde i j) ^ 2 := by
        have hinner :
            ((∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
             ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
               (X i i * X j j - (X i j) ^ 2) *
                 (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) -
            ((∑ i : Fin n, Yd i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
             ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
               (Xd i i * Xd j j - (Xd i j) ^ 2) *
                 (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (2 * lam i ^ 2 * lam j * esymmSet (Finset.univ.erase i) (k - 1) lam -
               lam i ^ 2 * lam j ^ 2 *
                 (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) *
                (Htilde i j) ^ 2 := by
          have h1 : (∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (k - 1) lam) -
              (∑ i : Fin n, Yd i i * esymmSet (Finset.univ.erase i) (k - 1) lam) =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (2 * lam i ^ 2 * lam j * esymmSet (Finset.univ.erase i) (k - 1) lam) *
                  (Htilde i j) ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sub_mul, hY_diff i, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (X i i * X j j - (X i j) ^ 2) *
                  (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) -
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (Xd i i * Xd j j - (Xd i j) ^ 2) *
                  (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (-(lam i ^ 2 * lam j ^ 2 *
                  (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0))) *
                  (Htilde i j) ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            rw [hXdiag i, hXdiag j, hXd_off i j hji, hX_entry i j]
            ring
          calc
            _ = ((∑ i : Fin n, Y i i * esymmSet (Finset.univ.erase i) (k - 1) lam) -
                 ∑ i : Fin n, Yd i i * esymmSet (Finset.univ.erase i) (k - 1) lam) +
                ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                   (X i i * X j j - (X i j) ^ 2) *
                     (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) -
                 ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                   (Xd i i * Xd j j - (Xd i j) ^ 2) *
                     (if 2 ≤ k then esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam else 0)) := by ring
            _ = _ := by
                rw [h1, h2, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
        linear_combination (p * elemSymmMatrix k (Adiag 0) ^ (p - 1)) * hinner
      rw [hfactor]
      have hp_pos : 0 < p := by simp only [p]; positivity
      have hF0_pos : 0 < elemSymmMatrix k (Adiag 0) := by
        rw [hAdiag0, elemSymmMatrix_diagonal]; exact esymmFin_pos hkn hlam
      refine mul_nonneg (mul_nonneg (le_of_lt hp_pos) (Real.rpow_nonneg (le_of_lt hF0_pos) _)) ?_
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
      refine mul_nonneg ?_ (sq_nonneg _)
      -- Pascal identity: `esymmSet (univ.erase i) (k - 1) lam ≥ lam j * esymmSet ((univ.erase i).erase j) (k - 2) lam`!
      by_cases h2 : 2 ≤ k
      · simp only [h2, ↓reduceIte]
        have hpas := esymmSet_pascal hj (k - 2) lam
        have hidx : k - 2 + 1 = k - 1 := by omega
        rw [hidx] at hpas
        have hrem_nn : 0 ≤ esymmSet ((Finset.univ.erase i).erase j) (k - 1) lam :=
          esymmSet_nonneg _ _ (fun r _ => le_of_lt (hlam r))
        have hterm_nn : 0 ≤ esymmSet ((Finset.univ.erase i).erase j) (k - 2) lam :=
          esymmSet_nonneg _ _ (fun r _ => le_of_lt (hlam r))
        rw [hpas]
        have hli : 0 < lam i := hlam i
        have hlj : 0 < lam j := hlam j
        nlinarith [sq_pos_of_pos hli, sq_pos_of_pos hlj, mul_nonneg (sq_nonneg (lam i)) (mul_nonneg (sq_nonneg (lam j)) hterm_nn),
          mul_nonneg (sq_nonneg (lam i)) (mul_nonneg (le_of_lt hlj) hrem_nn)]
      · simp only [h2, ↓reduceIte, mul_zero, sub_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt (hlam j)))
          (esymmSet_nonneg _ _ (fun r _ => le_of_lt (hlam r)))
    -- Translate derivatives from `h` at `0` back to `g` at `t₀` via `g t = h (t - t₀)`!
    have hcomp_eq : g = fun t => h (t - t₀) := funext fun t => by
      have := hgh (t - t₀); simpa using this
    have hg_d1 : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (deriv h (t - t₀)) t := by
      have hsub_t : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => t - t₀) t₀ := continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto
      filter_upwards [hsub_t.eventually hh_ev] with t ht
      rw [hcomp_eq]
      have hsub : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hc := ht.differentiableAt.hasDerivAt.comp t hsub
      exact hc.congr_deriv (mul_one _)
    have hg_d2 : HasDerivAt (deriv g) (deriv (deriv h) 0) t₀ := by
      have hev : deriv g =ᶠ[𝓝 t₀] fun t => deriv h (t - t₀) := hg_d1.mono fun t ht => ht.deriv
      have hsub : HasDerivAt (fun s : ℝ => s - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have hc := (hh_d2.differentiableAt.hasDerivAt).comp_of_eq t₀ hsub (sub_self t₀).symm
      exact (hc.congr_of_eventuallyEq hev).congr_deriv (mul_one _)
    refine ⟨hg_d1.self_of_nhds.continuousAt, hg_d1.self_of_nhds.differentiableAt,
      hg_d2.differentiableAt, ?_⟩
    rw [hg_d2.deriv]
    linarith
  -- Apply `convexOn_of_deriv2_nonneg` on `Icc 0 1`!
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
      (fun t ht => (hpoint t ht).1.continuousWithinAt)
      (fun t ht => (hpoint t (interior_subset ht)).2.1.differentiableWithinAt)
      (fun t ht => (hpoint t (interior_subset ht)).2.2.1.differentiableWithinAt)
      (fun t ht => (hpoint t (interior_subset ht)).2.2.2)
  have h01 := hg_conv.2 (⟨le_refl 0, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc 0 1) ha hb hab
  have hL0 : L 0 = B₁ := by simp [L]
  have hL1 : L 1 = B₂ := by simp [L, H]
  have hLb : L (a • (0 : ℝ) + b • (1 : ℝ)) = a • B₁ + b • B₂ := by
    simp only [L, H, smul_eq_mul, mul_zero, zero_add, mul_one, smul_sub]
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul]; abel
  simpa only [g, hL0, hL1, hLb] using h01

/-! ## 7. Normalized $\sigma_k^{1/k}$ as a Genuine `SmoothHomogeneousCurvatureFn` -/

/-- The normalization constant $c_{n, k} = n \binom{n}{k}^{-1/k}$ so that
$\Psi_{n, k}(I_n) = n$. -/
def elemSymmNormConst (n k : ℕ) : ℝ :=
  (n : ℝ) * ((Nat.choose n k : ℝ) ^ ((1 : ℝ) / k))⁻¹

lemma elemSymmNormConst_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < elemSymmNormConst n k := by
  unfold elemSymmNormConst
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  exact mul_pos hn (inv_pos.mpr (Real.rpow_pos_of_pos hch _))

/-- **Genuine Smooth Curvature Function $\Psi_{n, k}(A) = n \binom{n}{k}^{-1/k} \sigma_k(A)^{1/k}$**
on the Gårding cone $\Gamma_k$ for every $1 \le k \le n$, with **all** properties (smoothness,
$O(n)$-invariance, positivity, 1-homogeneity, normalization, strict ellipticity, and Andrews
inverse concavity) **proved from scratch with zero axioms**. -/
def elemSymmRootCurvatureFn (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    SmoothHomogeneousCurvatureFn n (gardingCone n k hk1 hkn) where
  val A := elemSymmNormConst n k * (elemSymmMatrix k A) ^ ((1 : ℝ) / k)
  smooth A hA hadm := by
    have hAdm := (isStrictKAdmissibleMatrix_iff_mem_gardingCone hk1 hkn hA).mpr hadm
    have hpos : 0 < elemSymmMatrix k A := hAdm.2 k hk1 le_rfl
    have hsm_sk : ContDiffAt ℝ 2 (elemSymmMatrix (N := n) k) A :=
      (contDiff_elemSymmMatrix k hkn).contDiffAt.of_le (by simp)
    have hsm_pow : ContDiffAt ℝ 2 (fun t : ℝ => t ^ ((1 : ℝ) / k)) (elemSymmMatrix k A) :=
      Real.contDiffAt_rpow_const (Or.inl (ne_of_gt hpos))
    exact contDiffAt_const.mul (hsm_pow.comp A hsm_sk)
  orth_inv A Q hQ _ := by
    simp only [rotMat, elemSymmMatrix_conj_orth k hQ]
  pos A hA hadm := by
    have hAdm := (isStrictKAdmissibleMatrix_iff_mem_gardingCone hk1 hkn hA).mpr hadm
    exact mul_pos (elemSymmNormConst_pos hk1 hkn)
      (Real.rpow_pos_of_pos (hAdm.2 k hk1 le_rfl) _)
  one_homog_nhds A hA hadm := by
    have hAdm := (isStrictKAdmissibleMatrix_iff_mem_gardingCone hk1 hkn hA).mpr hadm
    have hpos : 0 < elemSymmMatrix k A := hAdm.2 k hk1 le_rfl
    have hopen : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | 0 < elemSymmMatrix k X} :=
      (isOpen_Ioi (a := (0 : ℝ))).preimage (contDiff_elemSymmMatrix k hkn).continuous
    filter_upwards [hopen.mem_nhds hpos] with X hX t ht
    rw [elemSymmMatrix_smul, Real.mul_rpow (pow_nonneg (le_of_lt ht) k) (le_of_lt hX),
      ← Real.rpow_natCast t k, ← Real.rpow_mul (le_of_lt ht)]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hk0, Real.rpow_one]
    ring
  normalized := by
    rw [elemSymmMatrix_one_matrix]
    have hch : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hr : (Nat.choose n k : ℝ) ^ ((1 : ℝ) / k) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hch _)
    simp only [elemSymmNormConst]
    field_simp [hr]
  strictly_elliptic A hA hadm := by
    have hAdm := (isStrictKAdmissibleMatrix_iff_mem_gardingCone hk1 hkn hA).mpr hadm
    have hpos : 0 < elemSymmMatrix k A := hAdm.2 k hk1 le_rfl
    have hT_pd : (newtonMatrix (k - 1) A).PosDef :=
      newtonMatrix_posDef_of_strictKAdm hk1 hkn hAdm
    -- Compute `matGrad Ψ A = (c * (1/k) * σ_k(A)^(1/k - 1)) • newtonMatrix (k - 1) A`!
    let α : ℝ := elemSymmNormConst n k * ((1 : ℝ) / k) * (elemSymmMatrix k A) ^ (((1 : ℝ) / k) - 1)
    have hα_pos : 0 < α := by
      refine mul_pos (mul_pos (elemSymmNormConst_pos hk1 hkn) (by positivity))
        (Real.rpow_pos_of_pos hpos _)
    have hgrad_eq : matGrad (fun X => elemSymmNormConst n k * (elemSymmMatrix k X) ^ ((1 : ℝ) / k)) A =
        α • newtonMatrix (k - 1) A := by
      have hfd_sk : HasFDerivAt (elemSymmMatrix (N := n) k) (fderiv ℝ (elemSymmMatrix k) A) A :=
        ((contDiff_elemSymmMatrix k hkn).differentiable (by simp) A).hasFDerivAt
      have hfd_rpow : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / k))
          (((1 : ℝ) / k) * (elemSymmMatrix k A) ^ (((1 : ℝ) / k) - 1)) (elemSymmMatrix k A) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
      have hfd : HasFDerivAt (fun X => elemSymmNormConst n k * (elemSymmMatrix k X) ^ ((1 : ℝ) / k))
          (α • fderiv ℝ (elemSymmMatrix k) A) A := by
        have h1 := (hfd_rpow.comp_hasFDerivAt A hfd_sk).const_mul (elemSymmNormConst n k)
        have hderiv_eq : α • fderiv ℝ (elemSymmMatrix k) A =
            elemSymmNormConst n k •
              ((((1 : ℝ) / k) * (elemSymmMatrix k A) ^ (((1 : ℝ) / k) - 1)) •
                fderiv ℝ (elemSymmMatrix k) A) := by
          ext H
          change α * fderiv ℝ (elemSymmMatrix k) A H =
            elemSymmNormConst n k * ((((1 : ℝ) / k) * (elemSymmMatrix k A) ^ (((1 : ℝ) / k) - 1)) *
              fderiv ℝ (elemSymmMatrix k) A H)
          simp only [α]; ring
        rw [hderiv_eq]
        exact h1
      ext i j
      simp only [matGrad, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfd.fderiv]
      change α * fderiv ℝ (elemSymmMatrix k) A (symUnit i j) = α * newtonMatrix (k - 1) A i j
      rw [fderiv_elemSymmMatrix_apply hk1 hkn A (symUnit i j)]
      congr 1
      -- Show `(T * symUnit i j).trace = T i j` for symmetric `T = newtonMatrix (k - 1) A`!
      have hTsym := newtonMatrix_isHermitian (k - 1) hA
      have hTji : newtonMatrix (k - 1) A j i = newtonMatrix (k - 1) A i j := by
        have h := congrFun (congrFun hTsym i) j
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using h
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symUnit, Matrix.of_apply]
      have hterm : ∀ a b : Fin n,
          newtonMatrix (k - 1) A a b *
            (((if b = i ∧ a = j then (1 : ℝ) else 0) + (if b = j ∧ a = i then 1 else 0)) / 2) =
          (if a = j ∧ b = i then newtonMatrix (k - 1) A j i / 2 else 0) +
          (if a = i ∧ b = j then newtonMatrix (k - 1) A i j / 2 else 0) := by
        intro a b
        by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j <;>
          simp_all <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ a : Fin n, ∑ b : Fin n,
          (if a = j ∧ b = i then newtonMatrix (k - 1) A j i / 2 else 0) =
          newtonMatrix (k - 1) A j i / 2 := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [hbi]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro a _ haj; refine Finset.sum_eq_zero fun b _ => ?_; simp [haj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hs2 : ∑ a : Fin n, ∑ b : Fin n,
          (if a = i ∧ b = j then newtonMatrix (k - 1) A i j / 2 else 0) =
          newtonMatrix (k - 1) A i j / 2 := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro a _ hai; refine Finset.sum_eq_zero fun b _ => ?_; simp [hai]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hs1, hs2, hTji]; ring
    rw [hgrad_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hTs := hT_pd.isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hTs
      simp [Matrix.transpose_smul, hTs]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hα_pos ((Matrix.posDef_iff_dotProduct_mulVec.mp hT_pd).2 hv)
  inverse_concave := by
    have hconv := convexOn_elemSymmMatrix_inv_rpow (n := n) hk1 hkn
    refine ⟨hconv.1, fun B₁ hB₁ B₂ hB₂ a b ha hb hab => ?_⟩
    have hc := elemSymmNormConst_pos hk1 hkn
    have h1 := hconv.2 hB₁ hB₂ ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith

/-- Convenient alias: `elemSymmRootCurvatureFn` as a `HomogeneousCurvatureFn` satisfying
all of Assumption 2.1 (including Andrews' inequality Eq. (2.1)). -/
def elemSymmHomogeneousCurvatureFn (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    HomogeneousCurvatureFn n (gardingCone n k hk1 hkn) :=
  (elemSymmRootCurvatureFn n k hk1 hkn).toHomogeneousCurvatureFn

end CrtViscosity
