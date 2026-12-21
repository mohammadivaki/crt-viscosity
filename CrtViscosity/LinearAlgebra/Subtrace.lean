import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Lemma

open scoped BigOperators Matrix RealInnerProductSpace

namespace CrtViscosity

variable {n : ℕ}

/-- Permutation sorting the eigenvalues of a real symmetric matrix in ascending order. -/
noncomputable def sortedPerm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Equiv.Perm (Fin n) :=
  Tuple.sort hA.eigenvalues

/-- Eigenvalues of a real symmetric matrix sorted in ascending order:
`λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}`. -/
noncomputable def sortedEig {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Fin n → ℝ :=
  hA.eigenvalues ∘ sortedPerm hA

theorem sortedEig_mono {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Monotone (sortedEig hA) :=
  Tuple.monotone_sort hA.eigenvalues

/-- Orthonormal eigenbasis of `A` aligned with `sortedEig hA`. -/
noncomputable def sortedBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  hA.eigenvectorBasis.reindex (sortedPerm hA).symm

/-- Action of `A` on its sorted orthonormal eigenbasis. -/
theorem toEuclideanLin_sortedBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    Matrix.toEuclideanLin A (sortedBasis hA i) = sortedEig hA i • sortedBasis hA i := by
  simp only [sortedBasis, sortedEig, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    Function.comp_apply]
  have h := hA.mulVec_eigenvectorBasis (sortedPerm hA i)
  ext j
  simpa [Matrix.toLpLin_apply] using congrFun h j

/-- The sorted eigenvalues of a diagonal matrix with monotone diagonal `lam` equal `lam`. -/
theorem sortedEig_diagonal {lam : Fin n → ℝ} (hlam : Monotone lam)
    (hD : (Matrix.diagonal lam).IsHermitian) :
    sortedEig hD = lam := by
  -- Both `sortedEig hD` and `lam` are monotone and have the same multiset of values (charpoly roots).
  have hchar1 : (Matrix.diagonal lam).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) :=
    Matrix.charpoly_diagonal lam
  have hchar2 : (Matrix.diagonal lam).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hD.eigenvalues i)) :=
    hD.charpoly_eq
  have hroots1 : (Matrix.diagonal lam).charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar1, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots2 : (Matrix.diagonal lam).charpoly.roots =
      Multiset.map (sortedEig hD) Finset.univ.val := by
    rw [hD.roots_charpoly_eq_eigenvalues]
    simp only [sortedEig, RCLike.ofReal_real_eq_id, Function.id_comp]
    have hperm : Multiset.map (sortedPerm hD) Finset.univ.val = Finset.univ.val := by
      simpa using Finset.map_univ_equiv (sortedPerm hD)
    rw [← Multiset.map_map, hperm]
  have hmult : Multiset.map (sortedEig hD) Finset.univ.val = Multiset.map lam Finset.univ.val :=
    hroots2.symm.trans hroots1
  have hu : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  have hperm : (List.ofFn (sortedEig hD)).Perm (List.ofFn lam) := by
    rw [← Multiset.coe_eq_coe]
    simpa only [hu, Multiset.map_coe, List.ofFn_eq_map] using hmult
  have hpair1 : (List.ofFn (sortedEig hD)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hab => sortedEig_mono hD (le_of_lt hab)
  have hpair2 : (List.ofFn lam).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hab => hlam (le_of_lt hab)
  have hlist : List.ofFn (sortedEig hD) = List.ofFn lam :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpair1 hpair2
  exact List.ofFn_injective hlist

/-- Multiplicity cutoff `D_m` from Bryan–Ivaki–Scheuer Eq. (3.2):
the largest count `D_m` (`m ≤ D_m ≤ n`) such that
`λ_0 ≤ ... ≤ λ_{m-1} = ... = λ_{D_m - 1} < λ_{D_m} ≤ ... ≤ λ_{n-1}`. -/
noncomputable def multCutoff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) : ℕ :=
  (Finset.univ.filter fun j : Fin n =>
    sortedEig hA j ≤ sortedEig hA ⟨m - 1, by omega⟩).card

theorem multCutoff_le_n {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    multCutoff hA m hm1 hmn ≤ n := by
  unfold multCutoff
  calc
    (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem card_filter_lt_fin (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have hbij : Finset.univ.filter (fun i : Fin n => i.val < k) =
      (Finset.range k).attach.image
        (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hj; exact ⟨j.val, hj, by ext; rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab; ext; exact congrArg Fin.val hab

theorem le_multCutoff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    m ≤ multCutoff hA m hm1 hmn := by
  unfold multCutoff
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < m
  have hsub : s ⊆ Finset.univ.filter (fun j : Fin n =>
      sortedEig hA j ≤ sortedEig hA ⟨m - 1, by omega⟩) := by
    intro j hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact sortedEig_mono hA (show j ≤ ⟨m - 1, by omega⟩ by
      change j.val ≤ m - 1; omega)
  calc
    m = s.card := (card_filter_lt_fin m hmn).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem sortedEig_le_iff_lt_multCutoff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (j : Fin n) :
    sortedEig hA j ≤ sortedEig hA ⟨m - 1, by omega⟩ ↔ j.val < multCutoff hA m hm1 hmn := by
  let P : Fin n → Prop := fun i => sortedEig hA i ≤ sortedEig hA ⟨m - 1, by omega⟩
  have hdown : ∀ a b : Fin n, a ≤ b → P b → P a := fun a b hab hb =>
    le_trans (sortedEig_mono hA hab) hb
  let S := Finset.univ.filter P
  change P j ↔ j.val < S.card
  have hS : S = Finset.univ.filter (fun i : Fin n => i.val < S.card) := by
    by_contra hne
    have hnot : ¬ (∀ i ∈ S, i.val < S.card) := by
      intro hall
      apply hne
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hall i hi
      · have hle : S.card ≤ n := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) P
        rw [card_filter_lt_fin S.card hle]
    push Not at hnot
    obtain ⟨k, hkS, hkge⟩ := hnot
    have hsub : Finset.univ.filter (fun i : Fin n => i.val < k.val + 1) ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdown i k (show i.val ≤ k.val by omega) (Finset.mem_filter.mp hkS).2
    have hcard_le : (Finset.univ.filter (fun i : Fin n => i.val < k.val + 1)).card = k.val + 1 :=
      card_filter_lt_fin (k.val + 1) k.isLt
    have := Finset.card_le_card hsub
    omega
  have := Finset.ext_iff.mp hS j
  simpa [S] using this

theorem sortedEig_eq_of_mem_block {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {j : Fin n}
    (hj1 : m - 1 ≤ j.val) (hj2 : j.val < multCutoff hA m hm1 hmn) :
    sortedEig hA j = sortedEig hA ⟨m - 1, by omega⟩ := by
  apply le_antisymm
  · exact (sortedEig_le_iff_lt_multCutoff hA hm1 hmn j).mpr hj2
  · exact sortedEig_mono hA (show ⟨m - 1, by omega⟩ ≤ j from hj1)

theorem sortedEig_lt_of_ge_multCutoff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {k r : Fin n}
    (hk : k.val < m) (hr : multCutoff hA m hm1 hmn ≤ r.val) :
    sortedEig hA k < sortedEig hA r := by
  have h1 : sortedEig hA k ≤ sortedEig hA ⟨m - 1, by omega⟩ :=
    sortedEig_mono hA (show k ≤ ⟨m - 1, by omega⟩ by change k.val ≤ m - 1; omega)
  have h2 : ¬ sortedEig hA r ≤ sortedEig hA ⟨m - 1, by omega⟩ := by
    rw [sortedEig_le_iff_lt_multCutoff hA hm1 hmn r]
    omega
  linarith

/-- The `m`-th subtrace `G_m(A) = ∑_{k < m} λ_k(A)` for a symmetric matrix `A`
(defined to be `0` if `A` is not Hermitian). -/
noncomputable def subtrace (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hA : A.IsHermitian then
    ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), sortedEig hA k
  else 0

theorem subtrace_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (m : ℕ) :
    subtrace m A = ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), sortedEig hA k := by
  unfold subtrace
  split_ifs
  rfl

/-- Ky Fan's minimum principle (orthonormal frame version):
for any orthonormal family `u : Fin m → ℝ^n`, `G_m(A) ≤ ∑_k ⟨A u_k, u_k⟩`. -/
theorem subtrace_le_sum_orthonormal {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm : m ≤ n) {u : Fin m → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u) :
    subtrace m A ≤ ∑ k : Fin m, ⟪Matrix.toEuclideanLin A (u k), u k⟫ := by
  rw [subtrace_eq_sum hA]
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let e := sortedBasis hA
  let lam := sortedEig hA
  let c : Fin m → Fin n → ℝ := fun k r => ⟪e r, u k⟫
  have hray : ∀ k : Fin m,
      ⟪Matrix.toEuclideanLin A (u k), u k⟫ = ∑ r : Fin n, lam r * (c k r) ^ 2 := by
    intro k
    have hexp : u k = ∑ r : Fin n, c k r • e r := by
      simpa [c] using (e.sum_repr' (u k)).symm
    conv_lhs => rw [hexp]
    simp only [e, lam, map_sum, map_smul, toEuclideanLin_sortedBasis, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · have hnorm : ⟪sortedBasis hA r, sortedBasis hA r⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, (sortedBasis hA).orthonormal.1 r]; norm_num
      rw [hnorm]; ring
    · intro s _ hsr
      have horth : ⟪sortedBasis hA s, sortedBasis hA r⟫ = 0 := (sortedBasis hA).orthonormal.2 hsr
      rw [horth]; ring
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hrow : ∀ k : Fin m, ∑ r : Fin n, (c k r) ^ 2 = 1 := by
    intro k
    have h1 := e.sum_sq_inner_right (u k)
    have h2 : ‖u k‖ = 1 := hu.1 k
    simpa [c, h2] using h1
  have hcol : ∀ r : Fin n, ∑ k : Fin m, (c k r) ^ 2 ≤ 1 := by
    intro r
    have h1 := hu.sum_inner_products_le (s := Finset.univ) (e r)
    have h2 : ‖e r‖ = 1 := e.orthonormal.1 r
    have h1' : ∑ k : Fin m, ‖⟪u k, e r⟫‖ ^ 2 ≤ 1 := by simpa [h2] using h1
    have hsym' : ∀ k : Fin m, ‖⟪u k, e r⟫‖ ^ 2 = (c k r) ^ 2 := fun k => by
      rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    have heq : (∑ k : Fin m, ‖⟪u k, e r⟫‖ ^ 2) = ∑ k : Fin m, (c k r) ^ 2 :=
      Finset.sum_congr rfl fun k _ => hsym' k
    linarith
  let w : Fin n → ℝ := fun r => ∑ k : Fin m, (c k r) ^ 2
  have hw_nonneg : ∀ r : Fin n, 0 ≤ w r := fun r =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hw_le_one : ∀ r : Fin n, w r ≤ 1 := hcol
  have hw_sum : ∑ r : Fin n, w r = (m : ℝ) := by
    calc
      ∑ r : Fin n, w r = ∑ k : Fin m, ∑ r : Fin n, (c k r) ^ 2 := Finset.sum_comm
      _ = ∑ _k : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun k _ => hrow k
      _ = (m : ℝ) := by simp
  have hrhs : ∑ k : Fin m, ⟪Matrix.toEuclideanLin A (u k), u k⟫ = ∑ r : Fin n, lam r * w r := by
    simp_rw [hray]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
  rw [hrhs]
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hScard : (S.card : ℝ) = (m : ℝ) := by exact_mod_cast card_filter_lt_fin m hm
  let lam_m : ℝ := lam ⟨m - 1, by omega⟩
  have hdiff :
      (∑ r : Fin n, lam r * w r) - (∑ r ∈ S, lam r) =
      (∑ r ∈ S, (lam r - lam_m) * (w r - 1)) + (∑ r ∈ Sᶜ, (lam r - lam_m) * w r) := by
    have hsplit1 : ∑ r : Fin n, lam r * w r =
        (∑ r ∈ S, lam r * w r) + (∑ r ∈ Sᶜ, lam r * w r) := by
      rw [Finset.sum_add_sum_compl]
    have hsplit2 : ∑ r : Fin n, w r = (∑ r ∈ S, w r) + (∑ r ∈ Sᶜ, w r) := by
      rw [Finset.sum_add_sum_compl]
    have hbal : (∑ r ∈ S, (w r - 1)) + (∑ r ∈ Sᶜ, w r) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
      linarith
    have h1 : ∑ r ∈ S, (lam r - lam_m) * (w r - 1) =
        (∑ r ∈ S, lam r * w r) - (∑ r ∈ S, lam r) - lam_m * (∑ r ∈ S, (w r - 1)) := by
      calc
        ∑ r ∈ S, (lam r - lam_m) * (w r - 1)
            = ∑ r ∈ S, (lam r * w r - lam r - lam_m * (w r - 1)) :=
              Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ r ∈ S, lam r * w r) - (∑ r ∈ S, lam r) - ∑ r ∈ S, lam_m * (w r - 1) := by
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    have h2 : ∑ r ∈ Sᶜ, (lam r - lam_m) * w r =
        (∑ r ∈ Sᶜ, lam r * w r) - lam_m * (∑ r ∈ Sᶜ, w r) := by
      calc
        ∑ r ∈ Sᶜ, (lam r - lam_m) * w r
            = ∑ r ∈ Sᶜ, (lam r * w r - lam_m * w r) :=
              Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ r ∈ Sᶜ, lam r * w r) - ∑ r ∈ Sᶜ, lam_m * w r := by rw [Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    rw [hsplit1, h1, h2]
    have hzero : lam_m * (∑ r ∈ S, (w r - 1)) + lam_m * (∑ r ∈ Sᶜ, w r) = 0 := by
      rw [← mul_add, hbal, mul_zero]
    linarith
  have hnonneg1 : 0 ≤ ∑ r ∈ S, (lam r - lam_m) * (w r - 1) := by
    refine Finset.sum_nonneg fun r hr => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hlam : lam r ≤ lam_m :=
      sortedEig_mono hA (show r ≤ ⟨m - 1, by omega⟩ by change r.val ≤ m - 1; omega)
    have hw : w r ≤ 1 := hw_le_one r
    nlinarith
  have hnonneg2 : 0 ≤ ∑ r ∈ Sᶜ, (lam r - lam_m) * w r := by
    refine Finset.sum_nonneg fun r hr => ?_
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
    have hlam : lam_m ≤ lam r :=
      sortedEig_mono hA (show ⟨m - 1, by omega⟩ ≤ r by change m - 1 ≤ r.val; omega)
    have hw : 0 ≤ w r := hw_nonneg r
    nlinarith
  linarith

/-- Equality case of Ky Fan's minimum principle on the lowest `m` sorted eigenvectors. -/
theorem subtrace_eq_sum_sortedBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm : m ≤ n) :
    subtrace m A =
      ∑ k : Fin m,
        ⟪Matrix.toEuclideanLin A (sortedBasis hA ⟨k.val, by omega⟩),
          sortedBasis hA ⟨k.val, by omega⟩⟫ := by
  rw [subtrace_eq_sum hA]
  have hterm : ∀ k : Fin m,
      ⟪Matrix.toEuclideanLin A (sortedBasis hA ⟨k.val, by omega⟩),
        sortedBasis hA ⟨k.val, by omega⟩⟫ = sortedEig hA ⟨k.val, by omega⟩ := by
    intro k
    rw [toEuclideanLin_sortedBasis, inner_smul_left]
    have hnorm : ⟪sortedBasis hA ⟨k.val, by omega⟩, sortedBasis hA ⟨k.val, by omega⟩⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (sortedBasis hA).orthonormal.1 ⟨k.val, by omega⟩]; norm_num
    rw [hnorm]; simp
  simp_rw [hterm]
  refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun x : Fin m => x.val) hij)
  · intro k _
    refine ⟨⟨k.val, by omega⟩, ?_, by ext; rfl⟩
    simp
  · intro i _
    congr 1

/-- Ky Fan's minimum principle for an arbitrary linearly independent `m`-frame `w`:
`G_m(A) ≤ tr(G⁻¹ * M)` where `G_{kl} = ⟨w_k, w_l⟩` and `M_{kl} = ⟨A w_k, w_l⟩`. -/
theorem subtrace_le_gram_inv_trace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm : m ≤ n) {w : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : LinearIndependent ℝ w) :
    let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l => ⟪w k, w l⟫
    let M : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun k l => ⟪Matrix.toEuclideanLin A (w k), w l⟫
    subtrace m A ≤ (G⁻¹ * M).trace := by
  intro G M
  let u' : Fin m → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidtNormed ℝ w
  have hu_orth : Orthonormal ℝ u' := InnerProductSpace.gramSchmidtNormed_orthonormal hw
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k a => ⟪u' a, w k⟫
  have hw_exp : ∀ k : Fin m, w k = ∑ a : Fin m, C k a • u' a := by
    intro k
    have hmem : w k ∈ Submodule.span ℝ (Set.range u') := by
      rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
      exact Submodule.subset_span ⟨k, rfl⟩
    have hproj : ∀ x ∈ Submodule.span ℝ (Set.range u'), x = ∑ a : Fin m, ⟪u' a, x⟫ • u' a := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨b, rfl⟩
        rw [Finset.sum_eq_single b]
        · have hn : ⟪u' b, u' b⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, hu_orth.1 b]; norm_num
          rw [hn, one_smul]
        · intro a _ hab
          rw [hu_orth.2 hab, zero_smul]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · simp
      · intro x y _ _ hx' hy'
        simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
        rw [← hx', ← hy']
      · intro r x _ hx'
        simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum]
        rw [← hx']
    exact hproj (w k) hmem
  have hG : G = C * Cᵀ := by
    ext k l
    simp only [G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    conv_lhs => rw [hw_exp k, hw_exp l]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · have hn : ⟪u' a, u' a⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hu_orth.1 a]; norm_num
      rw [hn]; ring
    · intro b _ hba
      rw [hu_orth.2 hba]; ring
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  let N : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a b => ⟪Matrix.toEuclideanLin A (u' a), u' b⟫
  have hM : M = C * N * Cᵀ := by
    ext k l
    simp only [M, N, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    conv_lhs => rw [hw_exp k, hw_exp l]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hC_unit : IsUnit C.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    have hdetT : Cᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hcomb : ∑ k : Fin m, v k • w k = 0 := by
      calc
        ∑ k : Fin m, v k • w k
            = ∑ k : Fin m, v k • ∑ a : Fin m, C k a • u' a := by
              refine Finset.sum_congr rfl fun k _ => by rw [hw_exp k]
        _ = ∑ k : Fin m, ∑ a : Fin m, (v k * C k a) • u' a := by
              refine Finset.sum_congr rfl fun k _ => by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun a _ => by rw [smul_smul]
        _ = ∑ a : Fin m, ∑ k : Fin m, (Cᵀ a k * v k) • u' a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun k _ => by simp [Matrix.transpose_apply, mul_comm]
        _ = ∑ a : Fin m, (Cᵀ *ᵥ v) a • u' a := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_smul]; rfl
        _ = 0 := by simp [hv_mul]
    have hv0 : ∀ k, v k = 0 := (Fintype.linearIndependent_iff.mp hw) v hcomb
    exact hv_ne (funext hv0)
  have htr : (G⁻¹ * M).trace = N.trace := by
    have hC_inv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_unit
    have hCT_unit : IsUnit Cᵀ.det := by simpa using hC_unit
    have hCT_inv : Cᵀ * (Cᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Cᵀ hCT_unit
    have hG_inv : G⁻¹ = (Cᵀ)⁻¹ * C⁻¹ := by
      rw [hG, Matrix.mul_inv_rev]
    rw [hG_inv, hM]
    calc
      ((Cᵀ)⁻¹ * C⁻¹ * (C * N * Cᵀ)).trace
          = ((Cᵀ)⁻¹ * ((C⁻¹ * C) * (N * Cᵀ))).trace := by simp [Matrix.mul_assoc]
      _ = ((Cᵀ)⁻¹ * (N * Cᵀ)).trace := by rw [hC_inv, Matrix.one_mul]
      _ = (N * (Cᵀ * (Cᵀ)⁻¹)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = N.trace := by rw [hCT_inv, Matrix.mul_one]
  rw [htr]
  simpa [N, Matrix.trace, Matrix.diag] using subtrace_le_sum_orthonormal hA hm hu_orth

/-- Orthogonal conjugation preserves the `m`-th subtrace `G_m`. -/
theorem subtrace_conj_orthogonal {A Q : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) {m : ℕ} (hm : m ≤ n) :
    subtrace m (Qᵀ * A * Q) = subtrace m A := by
  have hB : (Qᵀ * A * Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
    rw [hA, Matrix.mul_assoc]
  have horth_pres : ∀ (P : Matrix (Fin n) (Fin n) ℝ), Pᵀ * P = 1 →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        ⟪Matrix.toEuclideanLin P x, Matrix.toEuclideanLin P y⟫ = ⟪x, y⟫ := by
    intro P hP x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP,
      Matrix.one_mulVec]
  have hray_conj : ∀ (P M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ⟪Matrix.toEuclideanLin (Pᵀ * M * P) x, x⟫ =
        ⟪Matrix.toEuclideanLin M (Matrix.toEuclideanLin P x), Matrix.toEuclideanLin P x⟫ := by
    intro P M x
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  apply le_antisymm
  · let u : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun k => Matrix.toEuclideanLin Qᵀ (sortedBasis hA ⟨k.val, by omega⟩)
    have hu : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro i j
      have h1 := horth_pres Qᵀ (by simpa using hQ')
        (sortedBasis hA ⟨i.val, by omega⟩) (sortedBasis hA ⟨j.val, by omega⟩)
      rw [h1]
      have h2 := (orthonormal_iff_ite.mp (sortedBasis hA).orthonormal)
        ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      simpa [Fin.ext_iff] using h2
    calc
      subtrace m (Qᵀ * A * Q)
          ≤ ∑ k : Fin m, ⟪Matrix.toEuclideanLin (Qᵀ * A * Q) (u k), u k⟫ :=
            subtrace_le_sum_orthonormal hB hm hu
      _ = ∑ k : Fin m, ⟪Matrix.toEuclideanLin A (sortedBasis hA ⟨k.val, by omega⟩),
            sortedBasis hA ⟨k.val, by omega⟩⟫ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hray_conj]
          have hQQ : Matrix.toEuclideanLin Q (u k) = sortedBasis hA ⟨k.val, by omega⟩ := by
            ext j
            simp [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQ']
          rw [hQQ]
      _ = subtrace m A := (subtrace_eq_sum_sortedBasis hA hm).symm
  · let v : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun k => Matrix.toEuclideanLin Q (sortedBasis hB ⟨k.val, by omega⟩)
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      have h1 := horth_pres Q hQ
        (sortedBasis hB ⟨i.val, by omega⟩) (sortedBasis hB ⟨j.val, by omega⟩)
      rw [h1]
      have h2 := (orthonormal_iff_ite.mp (sortedBasis hB).orthonormal)
        ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      simpa [Fin.ext_iff] using h2
    calc
      subtrace m A
          ≤ ∑ k : Fin m, ⟪Matrix.toEuclideanLin A (v k), v k⟫ :=
            subtrace_le_sum_orthonormal hA hm hv
      _ = ∑ k : Fin m, ⟪Matrix.toEuclideanLin (Qᵀ * A * Q) (sortedBasis hB ⟨k.val, by omega⟩),
            sortedBasis hB ⟨k.val, by omega⟩⟫ := by
          refine Finset.sum_congr rfl fun k _ => (hray_conj Q A _).symm
      _ = subtrace m (Qᵀ * A * Q) := (subtrace_eq_sum_sortedBasis hB hm).symm

/-- Lipschitz bound for `subtrace m` with respect to entrywise supremum (or Frobenius) norm:
`|G_m(A) - G_m(B)| ≤ m * ∑ i j, |A i j - B i j|`. -/
theorem abs_subtrace_sub_le {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {m : ℕ} (hm : m ≤ n) :
    |subtrace m A - subtrace m B| ≤ (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j| := by
  have hquad_bound : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖x‖ = 1 →
      ⟪Matrix.toEuclideanLin M x, x⟫ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
    intro M x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec]
    have hx_le : ∀ i : Fin n, |x i| ≤ 1 := fun i => by
      have := PiLp.norm_apply_le x i
      rwa [Real.norm_eq_abs, hx] at this
    calc
      ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j
          = ∑ i : Fin n, ∑ j : Fin n, M i j * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 : M i j * (x i * x j) ≤ |M i j * (x i * x j)| := le_abs_self _
            rw [abs_mul, abs_mul] at h1
            have h2 : |x i| * |x j| ≤ 1 := by
              nlinarith [hx_le i, hx_le j, abs_nonneg (x i), abs_nonneg (x j)]
            nlinarith [abs_nonneg (M i j)]
  have hone : ∀ (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian),
      subtrace m X - subtrace m Y ≤ (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |X i j - Y i j| := by
    intro X Y hX hY
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun k => sortedBasis hY ⟨k.val, by omega⟩
    have hu : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro i j
      have h2 := (orthonormal_iff_ite.mp (sortedBasis hY).orthonormal)
        ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      simpa [u, Fin.ext_iff] using h2
    have hXle := subtrace_le_sum_orthonormal hX hm hu
    have hYeq := subtrace_eq_sum_sortedBasis hY hm
    have hsub :
        subtrace m X - subtrace m Y ≤
        ∑ k : Fin m, ⟪Matrix.toEuclideanLin (X - Y) (u k), u k⟫ := by
      have hlin : ∀ k : Fin m,
          ⟪Matrix.toEuclideanLin X (u k), u k⟫ - ⟪Matrix.toEuclideanLin Y (u k), u k⟫ =
          ⟪Matrix.toEuclideanLin (X - Y) (u k), u k⟫ := by
        intro k
        rw [map_sub, LinearMap.sub_apply, inner_sub_left]
      calc
        subtrace m X - subtrace m Y
            ≤ (∑ k : Fin m, ⟪Matrix.toEuclideanLin X (u k), u k⟫) -
              (∑ k : Fin m, ⟪Matrix.toEuclideanLin Y (u k), u k⟫) := by linarith
        _ = ∑ k : Fin m, (⟪Matrix.toEuclideanLin X (u k), u k⟫ -
              ⟪Matrix.toEuclideanLin Y (u k), u k⟫) := by rw [Finset.sum_sub_distrib]
        _ = _ := Finset.sum_congr rfl fun k _ => hlin k
    calc
      subtrace m X - subtrace m Y
          ≤ ∑ k : Fin m, ⟪Matrix.toEuclideanLin (X - Y) (u k), u k⟫ := hsub
      _ ≤ ∑ _k : Fin m, ∑ i : Fin n, ∑ j : Fin n, |(X - Y) i j| :=
          Finset.sum_le_sum fun k _ => hquad_bound (X - Y) (u k) (hu.1 k)
      _ = (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |X i j - Y i j| := by
          simp [Matrix.sub_apply]
  rw [abs_le]
  constructor
  · have h2 := hone B A hB hA
    have hsym : ∑ i : Fin n, ∑ j : Fin n, |B i j - A i j| =
        ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j| := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
    rw [hsym] at h2
    linarith
  · exact hone A B hA hB

/-- Continuity of `x ↦ subtrace m (α x)` whenever `α` is a continuous family of symmetric matrices. -/
theorem continuous_subtrace_comp {X : Type*} [TopologicalSpace X]
    {α : X → Matrix (Fin n) (Fin n) ℝ} (hα_cont : Continuous α)
    (hα_sym : ∀ x, (α x).IsHermitian) {m : ℕ} (hm : m ≤ n) :
    Continuous (fun x => subtrace m (α x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hentry : ∀ i j : Fin n, ContinuousAt (fun x => α x i j) x₀ := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp hα_cont)).continuousAt
  have hsum_cont : ContinuousAt
      (fun x => (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |α x i j - α x₀ i j|) x₀ := by
    fun_prop
  have hnhds := Metric.tendsto_nhds.mp hsum_cont.tendsto ε hε
  filter_upwards [hnhds] with x hx
  rw [Real.dist_eq] at hx ⊢
  have h0 : (m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |α x₀ i j - α x₀ i j| = 0 := by simp
  rw [h0, sub_zero, abs_of_nonneg (by positivity)] at hx
  exact lt_of_le_of_lt (abs_subtrace_sub_le (hα_sym x) (hα_sym x₀) hm) hx

/-- For a positive semi-definite matrix `A`, all sorted eigenvalues are non-negative. -/
theorem posSemidef_sortedEig_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (i : Fin n) : 0 ≤ sortedEig hA.isHermitian i := by
  have h := hA.eigenvalues_nonneg (sortedPerm hA.isHermitian i)
  simpa [sortedEig] using h

theorem posSemidef_subtrace_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (m : ℕ) :
    0 ≤ subtrace m A := by
  rw [subtrace_eq_sum hA.isHermitian]
  exact Finset.sum_nonneg fun i _ => posSemidef_sortedEig_nonneg hA i

theorem posSemidef_subtrace_eq_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (m : ℕ) :
    subtrace m A = 0 ↔ ∀ i : Fin n, i.val < m → sortedEig hA.isHermitian i = 0 := by
  rw [subtrace_eq_sum hA.isHermitian, Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  · intro i _; exact posSemidef_sortedEig_nonneg hA i

/-- Kernel dimension equals the number of zero eigenvalues for a symmetric matrix. -/
theorem finrank_ker_eq_card_zero_eigs {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A)) =
      (Finset.univ.filter (fun i : Fin n => sortedEig hA i = 0)).card := by
  let e := sortedBasis hA
  let Z := Finset.univ.filter (fun i : Fin n => sortedEig hA i = 0)
  have hker_eq : LinearMap.ker (Matrix.toEuclideanLin A) =
      Submodule.span ℝ ((fun i : Z => e i.1) '' Set.univ) := by
    ext x
    rw [LinearMap.mem_ker]
    have hexp : x = ∑ i : Fin n, ⟪e i, x⟫ • e i := (e.sum_repr' x).symm
    have hAx : Matrix.toEuclideanLin A x = ∑ i : Fin n, (sortedEig hA i * ⟪e i, x⟫) • e i := by
      conv_lhs => rw [hexp]
      simp only [e, map_sum, map_smul, toEuclideanLin_sortedBasis, smul_smul, mul_comm]
    constructor
    · intro h0
      rw [h0] at hAx
      have hcoeff : ∀ i : Fin n, sortedEig hA i * ⟪e i, x⟫ = 0 := by
        intro i
        have hi := congrArg (fun v => ⟪e i, v⟫) hAx.symm
        simp only [inner_zero_right, inner_sum, inner_smul_right] at hi
        rw [Finset.sum_eq_single i] at hi
        · have hn : ⟪e i, e i⟫ = 1 := by
            simpa [real_inner_self_eq_norm_sq] using congrArg (· ^ 2) (e.orthonormal.1 i)
          simpa [hn] using hi
        · intro j _ hji
          rw [e.orthonormal.2 hji.symm, mul_zero]
        · intro hi'; exact (hi' (Finset.mem_univ i)).elim
      rw [hexp]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hz : sortedEig hA i = 0
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩⟩, Set.mem_univ _, rfl⟩
      · have h0' : ⟪e i, x⟫ = 0 := (mul_eq_zero.mp (hcoeff i)).resolve_left hz
        rw [h0', zero_smul]
        exact Submodule.zero_mem _
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨i, hi⟩, _, rfl⟩
        rw [toEuclideanLin_sortedBasis, (Finset.mem_filter.mp hi).2, zero_smul]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro r a _ ha; rw [map_smul, ha, smul_zero]
  rw [hker_eq, Set.image_univ]
  have hli : LinearIndependent ℝ (fun i : Z => e i.1) :=
    e.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- For positive semi-definite `A` and `m ≤ n`:
`G_m(A) = 0 ↔ m ≤ dim ker A`. -/
theorem posSemidef_subtrace_eq_zero_iff_le_finrank_ker {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {m : ℕ} (hm : m ≤ n) :
    subtrace m A = 0 ↔ m ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A)) := by
  rw [posSemidef_subtrace_eq_zero_iff hA, finrank_ker_eq_card_zero_eigs hA.isHermitian]
  let Z := Finset.univ.filter (fun i : Fin n => sortedEig hA.isHermitian i = 0)
  constructor
  · intro hall
    have hsub : Finset.univ.filter (fun i : Fin n => i.val < m) ⊆ Z := by
      intro i hi
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hall i hi
    calc
      m = (Finset.univ.filter (fun i : Fin n => i.val < m)).card := (card_filter_lt_fin m hm).symm
      _ ≤ Z.card := Finset.card_le_card hsub
  · intro hcard i hi
    change m ≤ Z.card at hcard
    by_contra hne
    have hpos : 0 < sortedEig hA.isHermitian i :=
      lt_of_le_of_ne (posSemidef_sortedEig_nonneg hA i) (Ne.symm hne)
    have hsub : Z ⊆ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
      intro j hj
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      have := sortedEig_mono hA.isHermitian (show i ≤ j from hge)
      linarith
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_fin i.val (le_of_lt i.isLt)] at hle
    omega

end CrtViscosity
