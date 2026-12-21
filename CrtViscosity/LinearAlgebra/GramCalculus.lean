import CrtViscosity.LinearAlgebra.Subtrace
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Asymptotics

namespace CrtViscosity

/-- Helper: `sortedEig` depends only on the matrix value, not the proof term. -/
theorem sortedEig_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    sortedEig hA = sortedEig hB := by
  subst h; rfl

/-- Helper: `multCutoff` depends only on the matrix value. -/
theorem multCutoff_congr {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    multCutoff hA m hm1 hmn = multCutoff hB m hm1 hmn := by
  subst h; rfl

/-- Helper: summing a function over `k : Fin m` via `embed` equals summing over `i : Fin n` with `i < m`. -/
theorem sum_embed_eq {n m : ℕ} (hmn : m ≤ n) (f : Fin n → ℝ) :
    (∑ k : Fin m, f ⟨k.val, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < m), f i := by
  refine Finset.sum_nbij (fun k : Fin m => (⟨k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (fun x : Fin n => x.val) hab)
  · intro i hi
    have hlt : i.val < m := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro k _; rfl

/-- Second-order Peano Taylor expansion at `0`:
`f s = f0 + f1 * s + (f2 / 2) * s^2 + o(s^2)` as `s → 0`. -/
def HasPeano2At (f : ℝ → ℝ) (f0 f1 f2 : ℝ) : Prop :=
  (fun s : ℝ => f s - (f0 + f1 * s + (f2 / 2) * s ^ 2)) =o[𝓝 0] (fun s : ℝ => s ^ 2)

theorem HasPeano2At.of_hasDerivAt_eq {f f' : ℝ → ℝ} {f1 f2 : ℝ}
    (hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s)
    (hf1 : f' 0 = f1)
    (hf' : HasDerivAt f' f2 0) :
    HasPeano2At f (f 0) f1 f2 := by
  rw [HasPeano2At, isLittleO_iff]
  intro c hc
  have hslope : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f' t - f1 - f2 * t‖ ≤ c * ‖t‖ := by
    have h1 := hf'.isLittleO
    rw [isLittleO_iff] at h1
    filter_upwards [h1 hc] with t ht
    simpa [hf1, sub_zero, smul_eq_mul, mul_comm, sub_sub] using ht
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hf.and hslope)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with s hs
  let g : ℝ → ℝ := fun t => f t - (f 0 + f1 * t + (f2 / 2) * t ^ 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hgd : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt g (f' t - f1 - f2 * t) t := by
    intro t ht
    have hft := (hδ ht).1
    have h1 : HasDerivAt (fun x : ℝ => f 0 + f1 * x) f1 t := by
      have hconst := hasDerivAt_const t (f 0)
      have hlin : HasDerivAt (fun x : ℝ => f1 * x) f1 t := by
        simpa using (hasDerivAt_id t).const_mul f1
      convert hconst.add hlin using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => (f2 / 2) * x ^ 2) (f2 * t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul (f2 / 2) using 1
      ring
    have hpoly : HasDerivAt (fun x : ℝ => f 0 + f1 * x + (f2 / 2) * x ^ 2) (f1 + f2 * t) t :=
      h1.add h2
    convert hft.sub hpoly using 1
    ring
  by_cases hs0 : s = 0
  · subst hs0; simp [g]
  have hsub : Set.Icc (min 0 s) (max 0 s) ⊆ Metric.ball (0 : ℝ) δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rcases le_total 0 s with h0s | hs0'
    · rw [min_eq_left h0s, max_eq_right h0s] at ht
      rw [abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by rwa [abs_of_nonneg h0s] at hs)
    · rw [min_eq_right hs0', max_eq_left hs0'] at ht
      rw [abs_of_nonpos ht.2]
      have : -t ≤ -s := neg_le_neg ht.1
      exact lt_of_le_of_lt this (by rwa [abs_of_nonpos hs0'] at hs)
  have hbound : ∀ t ∈ Set.Icc (min 0 s) (max 0 s), ‖f' t - f1 - f2 * t‖ ≤ c * |s| := by
    intro t ht
    have h1 := (hδ (hsub ht)).2
    have htabs : ‖t‖ ≤ |s| := by
      rw [Real.norm_eq_abs]
      rcases le_total 0 s with h0s | hs0'
      · rw [min_eq_left h0s, max_eq_right h0s] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0s]; exact ht.2
      · rw [min_eq_right hs0', max_eq_left hs0'] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hs0']; exact neg_le_neg ht.1
    exact le_trans h1 (mul_le_mul_of_nonneg_left htabs (le_of_lt hc))
  have hdiff_on : ∀ t ∈ Set.Icc (min 0 s) (max 0 s),
      HasDerivWithinAt g (f' t - f1 - f2 * t) (Set.Icc (min 0 s) (max 0 s)) t :=
    fun t ht => (hgd t (hsub ht)).hasDerivWithinAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (min 0 s) (max 0 s) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hsmem : s ∈ Set.Icc (min 0 s) (max 0 s) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff_on hbound (convex_Icc (min 0 s) (max 0 s)) h0mem hsmem
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
  simpa [g, Real.norm_eq_abs, sq_abs, mul_assoc, sq] using hmvt

theorem HasPeano2At.add {f g : ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ}
    (hf : HasPeano2At f f0 f1 f2) (hg : HasPeano2At g g0 g1 g2) :
    HasPeano2At (fun s => f s + g s) (f0 + g0) (f1 + g1) (f2 + g2) := by
  have h := IsLittleO.add hf hg
  refine h.congr' (Eventually.of_forall fun s => by ring) (Eventually.of_forall fun _ => rfl)

theorem HasPeano2At.sub {f g : ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ}
    (hf : HasPeano2At f f0 f1 f2) (hg : HasPeano2At g g0 g1 g2) :
    HasPeano2At (fun s => f s - g s) (f0 - g0) (f1 - g1) (f2 - g2) := by
  have h := IsLittleO.sub hf hg
  refine h.congr' (Eventually.of_forall fun s => by ring) (Eventually.of_forall fun _ => rfl)

theorem HasPeano2At.const_mul {f : ℝ → ℝ} {f0 f1 f2 : ℝ} (c : ℝ)
    (hf : HasPeano2At f f0 f1 f2) :
    HasPeano2At (fun s => c * f s) (c * f0) (c * f1) (c * f2) := by
  have h := IsLittleO.const_mul_left hf c
  refine h.congr' (Eventually.of_forall fun s => by ring) (Eventually.of_forall fun _ => rfl)

theorem HasPeano2At.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {f0 f1 f2 : ι → ℝ}
    (hf : ∀ i ∈ S, HasPeano2At (f i) (f0 i) (f1 i) (f2 i)) :
    HasPeano2At (fun s => ∑ i ∈ S, f i s) (∑ i ∈ S, f0 i) (∑ i ∈ S, f1 i) (∑ i ∈ S, f2 i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasPeano2At]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem HasPeano2At.mul_id_of_peano2 {f : ℝ → ℝ} {f0 f1 f2 : ℝ}
    (hf : HasPeano2At f f0 f1 f2) :
    HasPeano2At (fun s => s * f s) 0 f0 (2 * f1) := by
  rw [HasPeano2At]
  have h1 : (fun s : ℝ => s * (f s - (f0 + f1 * s + (f2 / 2) * s ^ 2))) =o[𝓝 0]
      (fun s : ℝ => s ^ 2) := by
    have hmul := (isBigO_refl (fun s : ℝ => s) (𝓝 0)).mul_isLittleO hf
    have hcub : (fun s : ℝ => s * s ^ 2) =O[𝓝 0] (fun s : ℝ => s ^ 2) := by
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      simp only [Real.norm_eq_abs, abs_mul, one_mul]
      nlinarith [abs_nonneg (s ^ 2)]
    exact hmul.trans_isBigO hcub
  have h2 : (fun s : ℝ => (f2 / 2) * s ^ 3) =o[𝓝 0] (fun s : ℝ => s ^ 2) := by
    rw [isLittleO_iff]
    intro c hc
    by_cases hf2 : f2 = 0
    · filter_upwards with s; simp [hf2, mul_nonneg (le_of_lt hc) (sq_nonneg s)]
    have hne2 : f2 / 2 ≠ 0 := div_ne_zero hf2 two_ne_zero
    have hpos_f : 0 < |f2 / 2| := abs_pos.mpr hne2
    have hδ : 0 < c / |f2 / 2| := div_pos hc hpos_f
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hle : |f2 / 2| * |s| ≤ c := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt hpos_f)
      rwa [mul_div_cancel₀ _ (ne_of_gt hpos_f)] at this
    calc
      ‖(f2 / 2) * s ^ 3‖ = |f2 / 2| * |s| * ‖s ^ 2‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
        ring
      _ ≤ c * ‖s ^ 2‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  exact (h1.add h2).congr' (Eventually.of_forall fun s => by ring) (Eventually.of_forall fun _ => rfl)

theorem HasPeano2At.mul_sq_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasPeano2At (fun s => s ^ 2 * f s) 0 0 (2 * f 0) := by
  rw [HasPeano2At, isLittleO_iff]
  intro c hc
  have hcont : ∀ᶠ s in 𝓝 (0 : ℝ), ‖f s - f 0‖ ≤ c := by
    have := Metric.tendsto_nhds.mp hf.tendsto c hc
    filter_upwards [this] with s hs
    rw [Real.dist_eq] at hs
    exact le_of_lt (by simpa [Real.norm_eq_abs] using hs)
  filter_upwards [hcont] with s hs
  have hrew : s ^ 2 * f s - (0 + 0 * s + (2 * f 0 / 2) * s ^ 2) = s ^ 2 * (f s - f 0) := by ring
  rw [hrew, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem HasPeano2At.mul_pow_four_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasPeano2At (fun s => s ^ 4 * f s) 0 0 0 := by
  rw [HasPeano2At, isLittleO_iff]
  intro c hc
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ), ‖f s‖ ≤ ‖f 0‖ + 1 := by
    have := Metric.tendsto_nhds.mp hf.tendsto 1 zero_lt_one
    filter_upwards [this] with s hs
    rw [dist_eq_norm] at hs
    have := norm_sub_norm_le (f s) (f 0)
    linarith
  have hM : 0 < ‖f 0‖ + 1 := by positivity
  have hδ : 0 < Real.sqrt (c / (‖f 0‖ + 1)) := Real.sqrt_pos.mpr (div_pos hc hM)
  filter_upwards [hbound, Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs_b hs_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_ball
  have hsq : s ^ 2 ≤ c / (‖f 0‖ + 1) := by
    have h1 := sq_le_sq.mpr (show |s| ≤ |Real.sqrt (c / (‖f 0‖ + 1))| by
      rw [abs_of_pos hδ]; exact le_of_lt hs_ball)
    rwa [Real.sq_sqrt (le_of_lt (div_pos hc hM))] at h1
  have hmul : s ^ 2 * (‖f 0‖ + 1) ≤ c := by
    have := mul_le_mul_of_nonneg_right hsq (le_of_lt hM)
    rwa [div_mul_cancel₀ _ (ne_of_gt hM)] at this
  have hrew : s ^ 4 * f s - (0 + 0 * s + (0 / 2) * s ^ 2) = s ^ 2 * (s ^ 2 * f s) := by ring
  rw [hrew, norm_mul, norm_mul, mul_comm ‖s ^ 2‖]
  calc
    ‖s ^ 2‖ * ‖f s‖ * ‖s ^ 2‖
        ≤ ‖s ^ 2‖ * (‖f 0‖ + 1) * ‖s ^ 2‖ := by gcongr
    _ = s ^ 2 * (‖f 0‖ + 1) * ‖s ^ 2‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    _ ≤ c * ‖s ^ 2‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

theorem HasPeano2At.min_zero {Θ : ℝ → ℝ} {a b : ℝ}
    (hΘ : HasPeano2At Θ 0 a b)
    (hnonneg : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ Θ s) :
    a = 0 ∧ 0 ≤ b := by
  have hrem := isLittleO_iff.mp hΘ
  have ha : a = 0 := by
    by_contra hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hnonneg.and (hrem zero_lt_one))
    set r : ℝ := min (δ / 2) (|a| / (2 * (|b| / 2 + 1) + 1)) with hr_def
    have hrpos : 0 < r := by positivity
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set s : ℝ := if 0 < a then -r else r with hs_def
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, hs_def]
      split_ifs
      · rw [abs_neg, abs_of_pos hrpos]; exact hr_lt_δ
      · rw [abs_of_pos hrpos]; exact hr_lt_δ
    have h1 : 0 ≤ Θ s := (hδ hs_ball).1
    have h2 : ‖Θ s - (0 + a * s + (b / 2) * s ^ 2)‖ ≤ 1 * ‖s ^ 2‖ := (hδ hs_ball).2
    rw [zero_add, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] at h2
    have hsub : Θ s - (a * s + (b / 2) * s ^ 2) ≤ s ^ 2 := (abs_le.mp h2).2
    have hb_le : (b / 2) * s ^ 2 ≤ (|b| / 2) * s ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self b) (by norm_num)) (sq_nonneg s)
    have hΘle : Θ s ≤ a * s + (|b| / 2 + 1) * s ^ 2 := by linarith
    have has : a * s = -(|a| * r) := by
      rw [hs_def]
      split_ifs with h
      · rw [abs_of_pos h]; ring
      · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp h) hne
        rw [abs_of_neg hneg]; ring
    have hs2 : s ^ 2 = r ^ 2 := by
      rw [hs_def]; split_ifs <;> ring
    rw [has, hs2] at hΘle
    have hrmul : (|b| / 2 + 1) * r < |a| / 2 := by
      have hle : r ≤ |a| / (2 * (|b| / 2 + 1) + 1) := min_le_right _ _
      have hden : (0 : ℝ) < 2 * (|b| / 2 + 1) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ |b| / 2 + 1 by positivity)
      have hlt : (|b| / 2 + 1) * (|a| / (2 * (|b| / 2 + 1) + 1)) < |a| / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        have ha_pos : 0 < |a| := abs_pos.mpr hne
        nlinarith
      exact lt_of_le_of_lt hmul hlt
    have hmul_r : (|b| / 2 + 1) * r ^ 2 < (|a| / 2) * r := by
      have := mul_lt_mul_of_pos_right hrmul hrpos
      linarith [show ((|b| / 2 + 1) * r) * r = (|b| / 2 + 1) * r ^ 2 by ring]
    have ha_pos : 0 < |a| * r := mul_pos (abs_pos.mpr hne) hrpos
    linarith
  refine ⟨ha, ?_⟩
  subst ha
  by_contra hbneg
  push Not at hbneg
  have hc : 0 < (-b) / 4 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hnonneg.and (hrem hc))
  set s : ℝ := δ / 2 with hs_def
  have hspos : 0 < s := by positivity
  have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hspos, hs_def]; linarith
  have h1 : 0 ≤ Θ s := (hδ hs_ball).1
  have h2 : ‖Θ s - (0 + 0 * s + (b / 2) * s ^ 2)‖ ≤ ((-b) / 4) * ‖s ^ 2‖ := (hδ hs_ball).2
  rw [zero_mul, add_zero, zero_add, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg s)] at h2
  have hle : Θ s - (b / 2) * s ^ 2 ≤ ((-b) / 4) * s ^ 2 := (abs_le.mp h2).2
  have hs2pos : 0 < s ^ 2 := sq_pos_of_pos hspos
  have hneg_prod : (b / 4) * s ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) hs2pos
  linarith

/-- Core 1D matrix-curve version of Bryan–Ivaki–Scheuer **Lemma 3.2** (generalizing
Brendle–Choi–Daskalopoulos Lemma 5 from `λ_1` to the subtrace `G_m`). -/
theorem subtrace_viscosity_1d {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hAsym : ∀ s, (A s).IsHermitian)
    (lam : Fin n → ℝ) (hlam_mono : Monotone lam)
    (hA0 : A 0 = Matrix.diagonal lam)
    (A1 A2 : Matrix (Fin n) (Fin n) ℝ)
    (hA1_sym : ∀ a b, A1 a b = A1 b a)
    (hA_peano : ∀ a b : Fin n, HasPeano2At (fun s => A s a b) (A 0 a b) (A1 a b) (A2 a b))
    (hA_cont : ∀ a b : Fin n, ContinuousAt (fun s => A s a b) 0)
    (ξ : ℝ → ℝ) (ξ1 ξ2 : ℝ)
    (hξ_peano : HasPeano2At ξ (ξ 0) ξ1 ξ2)
    (hξ_le : ∀ᶠ s in 𝓝 (0 : ℝ), ξ s ≤ subtrace m (A s))
    (hξ0 : ξ 0 = subtrace m (A 0)) :
    let Dm := multCutoff (hAsym 0) m hm1 hmn
    ξ1 = ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), A1 k k ∧
    ξ2 ≤ (∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), A2 k k) -
      2 * ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
        ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
          (A1 k r) ^ 2 / (lam r - lam k) := by
  intro Dm
  have hDm_ge : m ≤ Dm := le_multCutoff (hAsym 0) hm1 hmn
  have hsort_eq : sortedEig (hAsym 0) = lam := by
    have hD : (Matrix.diagonal lam).IsHermitian := hA0 ▸ hAsym 0
    exact (sortedEig_congr (hAsym 0) hD hA0).trans (sortedEig_diagonal hlam_mono hD)
  have hdenom_pos : ∀ k r : Fin n, k.val < m → Dm ≤ r.val → 0 < lam r - lam k := by
    intro k r hk hr
    have hlt := sortedEig_lt_of_ge_multCutoff (hAsym 0) hm1 hmn hk hr
    rw [hsort_eq] at hlt
    linarith
  let embed : Fin m → Fin n := fun k => ⟨k.val, by omega⟩
  let v : Fin m → Fin n → ℝ := fun k r =>
    if Dm ≤ r.val then -(A1 (embed k) r) / (lam r - lam (embed k)) else 0
  have hv_zero : ∀ (k : Fin m) (r : Fin n), r.val < Dm → v k r = 0 := by
    intro k r hr
    simp [v, not_le.mpr hr]
  let w : ℝ → Fin m → EuclideanSpace ℝ (Fin n) := fun s k =>
    WithLp.toLp 2 (fun r : Fin n => (if r = embed k then (1 : ℝ) else 0) + s * v k r)
  have hw_li : ∀ s : ℝ, LinearIndependent ℝ (w s) := by
    intro s
    rw [Fintype.linearIndependent_iff]
    intro c hc k₀
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x (embed k₀)) hc
    simp only [PiLp.zero_apply] at hcoord
    have hsum_apply : (∑ k : Fin m, c k • w s k) (embed k₀) =
        ∑ k : Fin m, c k * (w s k) (embed k₀) := by
      have h1 : ∀ (S : Finset (Fin m)),
          (∑ k ∈ S, c k • w s k) (embed k₀) = ∑ k ∈ S, c k * (w s k) (embed k₀) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp [ih]
      exact h1 Finset.univ
    rw [hsum_apply] at hcoord
    have hv0 : ∀ k : Fin m, v k (embed k₀) = 0 := fun k =>
      hv_zero k (embed k₀) (by simp [embed]; omega)
    rw [Finset.sum_eq_single k₀] at hcoord
    · simpa [w, hv0 k₀] using hcoord
    · intro k _ hk
      have hne : embed k₀ ≠ embed k := by
        intro heq; apply hk; exact Fin.ext (congrArg (fun x : Fin n => x.val) heq.symm)
      simp [w, hne, hv0 k]
    · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l => ∑ r : Fin n, v k r * v l r
  let G : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s =>
    Matrix.of fun k l => ⟪w s k, w s l⟫
  have hG_eq : ∀ s : ℝ, G s = (1 : Matrix (Fin m) (Fin m) ℝ) + (s ^ 2) • V := by
    intro s
    ext k l
    simp only [G, V, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, w,
      PiLp.toLp_apply]
    have hcross1 : ∑ r : Fin n, (if r = embed k then (1 : ℝ) else 0) * (s * v l r) = 0 := by
      simp [hv_zero l (embed k) (by simp [embed]; omega)]
    have hcross2 : ∑ r : Fin n, (s * v k r) * (if r = embed l then (1 : ℝ) else 0) = 0 := by
      simp [hv_zero k (embed l) (by simp [embed]; omega)]
    have hdiag : ∑ r : Fin n,
        (if r = embed k then (1 : ℝ) else 0) * (if r = embed l then (1 : ℝ) else 0) =
        if k = l then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single (embed k)]
      · by_cases hkl : k = l
        · subst hkl; simp
        · have hne : embed k ≠ embed l := by
            intro heq; apply hkl; exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
          simp [hkl, hne]
      · intro r _ hr; simp [hr]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hexpand :
        ∑ r : Fin n,
          ((if r = embed l then (1 : ℝ) else 0) + s * v l r) *
          ((if r = embed k then (1 : ℝ) else 0) + s * v k r) =
        (∑ r : Fin n, (if r = embed k then (1 : ℝ) else 0) * (if r = embed l then (1 : ℝ) else 0)) +
        (∑ r : Fin n, (if r = embed k then (1 : ℝ) else 0) * (s * v l r)) +
        (∑ r : Fin n, (s * v k r) * (if r = embed l then (1 : ℝ) else 0)) +
        s ^ 2 * ∑ r : Fin n, v k r * v l r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hexpand, hdiag, hcross1, hcross2]
    ring
  have hG_unit : ∀ s : ℝ, IsUnit (G s).det := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot0 : x ⬝ᵥ (G s *ᵥ x) = 0 := by simp [hx_mul]
    rw [hG_eq s] at hdot0
    have hquad : x ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) + s ^ 2 • V) *ᵥ x) =
        (∑ k : Fin m, (x k) ^ 2) + s ^ 2 * ∑ r : Fin n, (∑ k : Fin m, x k * v k r) ^ 2 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      congr 1
      · simp only [dotProduct]
        refine Finset.sum_congr rfl fun k _ => by ring
      · congr 1
        simp only [dotProduct, Matrix.mulVec, V, Matrix.of_apply]
        calc
          ∑ k : Fin m, x k * ∑ l : Fin m, (∑ r : Fin n, v k r * v l r) * x l
              = ∑ r : Fin n, ∑ k : Fin m, ∑ l : Fin m, (x k * v k r) * (x l * v l r) := by
                have hpull : ∀ k : Fin m,
                    x k * ∑ l : Fin m, (∑ r : Fin n, v k r * v l r) * x l =
                    ∑ r : Fin n, ∑ l : Fin m, (x k * v k r) * (x l * v l r) := by
                  intro k
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ =>
                    Finset.sum_congr rfl fun l _ => by ring
                simp_rw [hpull]
                exact Finset.sum_comm
          _ = ∑ r : Fin n, (∑ k : Fin m, x k * v k r) ^ 2 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [hquad] at hdot0
    have hsum_pos : 0 < ∑ k : Fin m, (x k) ^ 2 := by
      have hex : ∃ k : Fin m, x k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex
      exact Finset.sum_pos' (fun k _ => sq_nonneg (x k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    have hrem_nonneg : 0 ≤ s ^ 2 * ∑ r : Fin n, (∑ k : Fin m, x k * v k r) ^ 2 :=
      mul_nonneg (sq_nonneg s) (Finset.sum_nonneg fun r _ => sq_nonneg _)
    linarith
  have hG_inv_eq : ∀ s : ℝ,
      (G s)⁻¹ = 1 - (s ^ 2) • V + (s ^ 4) • ((G s)⁻¹ * (V * V)) := by
    intro s
    have hmul_inv : (G s)⁻¹ * G s = 1 := Matrix.nonsing_inv_mul (G s) (hG_unit s)
    have hinv_mul : G s * (G s)⁻¹ = 1 := Matrix.mul_nonsing_inv (G s) (hG_unit s)
    have hcheck : G s * (1 - (s ^ 2) • V + (s ^ 4) • ((G s)⁻¹ * (V * V))) = 1 := by
      calc
        G s * (1 - (s ^ 2) • V + (s ^ 4) • ((G s)⁻¹ * (V * V)))
            = G s * (1 - (s ^ 2) • V) + (s ^ 4) • ((G s * (G s)⁻¹) * (V * V)) := by
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (1 + (s ^ 2) • V) * (1 - (s ^ 2) • V) + (s ^ 4) • (V * V) := by
              rw [hinv_mul, Matrix.one_mul, hG_eq s]
        _ = 1 := by
              rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
              have hs4 : s ^ 2 * s ^ 2 = s ^ 4 := by ring
              rw [hs4]
              abel
    calc
      (G s)⁻¹ = (G s)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (G s)⁻¹ * (G s * (1 - (s ^ 2) • V + (s ^ 4) • ((G s)⁻¹ * (V * V)))) := by rw [hcheck]
      _ = ((G s)⁻¹ * G s) * (1 - (s ^ 2) • V + (s ^ 4) • ((G s)⁻¹ * (V * V))) := by
            rw [Matrix.mul_assoc]
      _ = 1 - (s ^ 2) • V + (s ^ 4) • ((G s)⁻¹ * (V * V)) := by rw [hmul_inv, Matrix.one_mul]
  have hG_entry_cont : ∀ k l : Fin m, Continuous (fun s => G s k l) := fun k l => by
    have heq : (fun s => G s k l) = fun s => (1 : Matrix (Fin m) (Fin m) ℝ) k l + s ^ 2 * V k l :=
      funext fun s => by simp [hG_eq s]
    rw [heq]; fun_prop
  have hG_inv_entry_cont : ∀ k l : Fin m, ContinuousAt (fun s => (G s)⁻¹ k l) 0 := by
    intro k l
    have hdet0 : (G 0).det ≠ 0 := isUnit_iff_ne_zero.mp (hG_unit 0)
    have hinv_eq : (fun s => (G s)⁻¹ k l) = fun s => (G s).det⁻¹ * (G s).adjugate k l := by
      funext s
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hinv_eq]
    have hdet_cont : ContinuousAt (fun s => (G s).det) 0 := by
      have hc : Continuous (fun s => (G s).det) := by
        simp_rw [Matrix.det_apply]
        have := hG_entry_cont
        fun_prop
      exact hc.continuousAt
    have hadj_cont : ContinuousAt (fun s => (G s).adjugate k l) 0 := by
      have hc : Continuous (fun s => (G s).adjugate k l) := by
        simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
        have := hG_entry_cont
        fun_prop
      exact hc.continuousAt
    exact (hdet_cont.inv₀ hdet0).mul hadj_cont
  let M : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s =>
    Matrix.of fun k l => ⟪Matrix.toEuclideanLin (A s) (w s k), w s l⟫
  have hM_expand : ∀ (s : ℝ) (k l : Fin m),
      M s k l = A s (embed k) (embed l) +
        s * (∑ r : Fin n, v l r * A s (embed k) r + ∑ r : Fin n, v k r * A s r (embed l)) +
        s ^ 2 * ∑ r : Fin n, ∑ r' : Fin n, v k r * v l r' * A s r r' := by
    intro s k l
    simp only [M, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, w]
    have hsym_s : ∀ i j : Fin n, A s i j = A s j i := fun i j => by
      have h := congrFun (congrFun (hAsym s) i) j
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hinner_exp : ∀ i : Fin n,
        ∑ j : Fin n, A s i j * ((if j = embed k then (1 : ℝ) else 0) + s * v k j) =
        A s i (embed k) + s * ∑ j : Fin n, v k j * A s i j := by
      intro i
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner_exp, add_mul, mul_add, Finset.sum_add_distrib]
    have t1 : ∑ i : Fin n, (if i = embed l then (1 : ℝ) else 0) * A s i (embed k) =
        A s (embed k) (embed l) := by
      simp [hsym_s]
    have t2 : ∑ i : Fin n, (if i = embed l then (1 : ℝ) else 0) * (s * ∑ j : Fin n, v k j * A s i j) =
        s * ∑ j : Fin n, v k j * A s j (embed l) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [hsym_s]
    have t3 : ∑ i : Fin n, s * v l i * A s i (embed k) =
        s * ∑ i : Fin n, v l i * A s (embed k) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hsym_s]; ring
    have t4 : ∑ i : Fin n, s * v l i * (s * ∑ j : Fin n, v k j * A s i j) =
        s ^ 2 * ∑ r : Fin n, ∑ r' : Fin n, v k r * v l r' * A s r r' := by
      calc
        ∑ i : Fin n, s * v l i * (s * ∑ j : Fin n, v k j * A s i j)
            = s ^ 2 * ∑ i : Fin n, ∑ j : Fin n, v k j * v l i * A s j i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [hsym_s i j]; ring
        _ = s ^ 2 * ∑ r : Fin n, ∑ r' : Fin n, v k r * v l r' * A s r r' := by
              rw [Finset.sum_comm]
    rw [t1, t2, t3, t4]
    ring
  have hM_entry_cont : ∀ k l : Fin m, ContinuousAt (fun s => M s k l) 0 := by
    intro k l
    have heq : (fun s => M s k l) = fun s =>
        A s (embed k) (embed l) +
          s * (∑ r : Fin n, v l r * A s (embed k) r + ∑ r : Fin n, v k r * A s r (embed l)) +
          s ^ 2 * ∑ r : Fin n, ∑ r' : Fin n, v k r * v l r' * A s r r' :=
      funext fun s => hM_expand s k l
    rw [heq]
    fun_prop
  have hA0_apply : ∀ a b : Fin n, A 0 a b = if a = b then lam a else 0 := fun a b => by
    rw [hA0, Matrix.diagonal_apply]
  have hM_diag_peano : ∀ k : Fin m,
      HasPeano2At (fun s => M s k k)
        (lam (embed k))
        (A1 (embed k) (embed k))
        (A2 (embed k) (embed k) +
          2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r)) := by
    intro k
    have heq : (fun s => M s k k) = fun s =>
        A s (embed k) (embed k) +
        s * (∑ r : Fin n, v k r * A s (embed k) r + ∑ r : Fin n, v k r * A s r (embed k)) +
        s ^ 2 * ∑ r : Fin n, ∑ r' : Fin n, v k r * v k r' * A s r r' :=
      funext fun s => hM_expand s k k
    rw [heq]
    have hp1 : HasPeano2At (fun s => A s (embed k) (embed k))
        (lam (embed k)) (A1 (embed k) (embed k)) (A2 (embed k) (embed k)) := by
      simpa [hA0_apply] using hA_peano (embed k) (embed k)
    have hp2_inner1 : HasPeano2At (fun s => ∑ r : Fin n, v k r * A s (embed k) r)
        0 (∑ r : Fin n, v k r * A1 (embed k) r) (∑ r : Fin n, v k r * A2 (embed k) r) := by
      have h0 : ∑ r : Fin n, v k r * A 0 (embed k) r = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hA0_apply]
        by_cases hr : embed k = r
        · subst hr; simp [hv_zero k (embed k) (by simp [embed]; omega)]
        · simp [hr]
      rw [← h0]
      exact HasPeano2At.sum Finset.univ fun r _ => (hA_peano (embed k) r).const_mul (v k r)
    have hp2_inner2 : HasPeano2At (fun s => ∑ r : Fin n, v k r * A s r (embed k))
        0 (∑ r : Fin n, v k r * A1 (embed k) r) (∑ r : Fin n, v k r * A2 r (embed k)) := by
      have h0 : ∑ r : Fin n, v k r * A 0 r (embed k) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hA0_apply]
        by_cases hr : r = embed k
        · subst hr; simp [hv_zero k (embed k) (by simp [embed]; omega)]
        · simp [hr]
      have h1 : ∑ r : Fin n, v k r * A1 r (embed k) = ∑ r : Fin n, v k r * A1 (embed k) r :=
        Finset.sum_congr rfl fun r _ => by rw [hA1_sym]
      rw [← h0, ← h1]
      exact HasPeano2At.sum Finset.univ fun r _ => (hA_peano r (embed k)).const_mul (v k r)
    have hp2 := (hp2_inner1.add hp2_inner2).mul_id_of_peano2
    have hcont3 : ContinuousAt (fun s => ∑ r : Fin n, ∑ r' : Fin n, v k r * v k r' * A s r r') 0 := by
      fun_prop
    have hp3 := HasPeano2At.mul_sq_of_continuousAt hcont3
    have hval3 : ∑ r : Fin n, ∑ r' : Fin n, v k r * v k r' * A 0 r r' =
        ∑ r : Fin n, (v k r) ^ 2 * lam r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [hA0_apply, ↓reduceIte]; ring
      · intro r' _ hr'; simp [hA0_apply, hr'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    rw [hval3] at hp3
    have hcomb := (hp1.add hp2).add hp3
    have hc0 : lam (embed k) + 0 + 0 = lam (embed k) := by ring
    have hc1 : A1 (embed k) (embed k) + (0 + 0) + 0 = A1 (embed k) (embed k) := by ring
    have hc2 : A2 (embed k) (embed k) +
        2 * (∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, v k r * A1 (embed k) r) +
        2 * ∑ r : Fin n, (v k r) ^ 2 * lam r =
        A2 (embed k) (embed k) +
          2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r) := by ring
    rwa [hc0, hc1, hc2] at hcomb
  have hVM_cont : ContinuousAt (fun s => (V * M s).trace) 0 := by
    have heq : (fun s => (V * M s).trace) = fun s => ∑ i : Fin m, ∑ j : Fin m, V i j * M s j i :=
      funext fun s => by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [heq]; fun_prop
  have hVM0 : (V * M 0).trace = ∑ k : Fin m, (∑ r : Fin n, (v k r) ^ 2) * lam (embed k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hM0 : ∀ l : Fin m, M 0 l k = if l = k then lam (embed k) else 0 := fun l => by
      rw [hM_expand 0 l k]
      simp only [zero_mul, add_zero, hA0_apply]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hne : embed l ≠ embed k := by
          intro h; apply hlk; exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
        simp [hlk, hne]
    simp_rw [hM0]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, sq]
    · intro l _ hlk; simp [hlk]
    · intro hmem; exact (hmem (Finset.mem_univ k)).elim
  have hterm2 := (HasPeano2At.mul_sq_of_continuousAt hVM_cont).const_mul (-1)
  have hrem_cont : ContinuousAt (fun s => (((G s)⁻¹ * (V * V)) * M s).trace) 0 := by
    have heq : (fun s => (((G s)⁻¹ * (V * V)) * M s).trace) =
        fun s => ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, (G s)⁻¹ i l * (V * V) l j * M s j i := by
      funext s
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    rw [heq]; fun_prop
  have hterm3 := HasPeano2At.mul_pow_four_of_continuousAt hrem_cont
  let Θ : ℝ → ℝ := fun s => ((G s)⁻¹ * M s).trace - ξ s
  have hΘ_nonneg : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ Θ s := by
    filter_upwards [hξ_le] with s hs
    have hkf := subtrace_le_gram_inv_trace (hAsym s) hmn (hw_li s)
    simp only [Θ, G, M] at *
    linarith
  have hΘ_eq : Θ = fun s =>
      ((∑ k : Fin m, M s k k) + (-1) * (s ^ 2 * (V * M s).trace) +
        s ^ 4 * (((G s)⁻¹ * (V * V)) * M s).trace) - ξ s := by
    funext s
    simp only [Θ]
    have htr_split : ((G s)⁻¹ * M s).trace =
        (M s).trace - s ^ 2 * (V * M s).trace + s ^ 4 * (((G s)⁻¹ * (V * V)) * M s).trace := by
      conv_lhs => rw [hG_inv_eq s]
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
    rw [htr_split]
    simp only [Matrix.trace, Matrix.diag]
    ring
  have hsum_lam_eq : ∑ k : Fin m, lam (embed k) =
      ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), lam k := sum_embed_eq hmn lam
  have hξ0_val : ξ 0 = ∑ k : Fin m, lam (embed k) := by
    rw [hξ0, subtrace_eq_sum (hAsym 0), hsort_eq, ← hsum_lam_eq]
  have htr_peano := HasPeano2At.sum Finset.univ fun k _ => hM_diag_peano k
  have hΘ_peano_raw := ((htr_peano.add hterm2).add hterm3).sub hξ_peano
  rw [← hΘ_eq] at hΘ_peano_raw
  have hconst0 : (∑ k : Fin m, lam (embed k)) + (-1) * 0 + 0 - ξ 0 = 0 := by linarith
  rw [hconst0] at hΘ_peano_raw
  obtain ⟨ha, hb⟩ := hΘ_peano_raw.min_zero hΘ_nonneg
  have hsum_A1 : ∑ k : Fin m, A1 (embed k) (embed k) =
      ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), A1 k k :=
    sum_embed_eq hmn (fun i => A1 i i)
  have hsum_A2 : ∑ k : Fin m, A2 (embed k) (embed k) =
      ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m), A2 k k :=
    sum_embed_eq hmn (fun i => A2 i i)
  constructor
  · rw [← hsum_A1]; linarith
  · have hquad_eval : ∀ k : Fin m,
        2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r) -
          2 * ((∑ r : Fin n, (v k r) ^ 2) * lam (embed k)) =
        -2 * ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
          (A1 (embed k) r) ^ 2 / (lam r - lam (embed k)) := by
      intro k
      have h1 : 2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r) -
          2 * ((∑ r : Fin n, (v k r) ^ 2) * lam (embed k)) =
          2 * ∑ r : Fin n, (2 * v k r * A1 (embed k) r + (v k r) ^ 2 * (lam r - lam (embed k))) := by
        rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1]
      have hterm_r : ∀ r : Fin n,
          2 * v k r * A1 (embed k) r + (v k r) ^ 2 * (lam r - lam (embed k)) =
          if Dm ≤ r.val then -((A1 (embed k) r) ^ 2 / (lam r - lam (embed k))) else 0 := by
        intro r
        by_cases hr : Dm ≤ r.val
        · have hd : lam r - lam (embed k) ≠ 0 :=
            ne_of_gt (hdenom_pos (embed k) r (by simp [embed]) hr)
          simp only [v, hr, ↓reduceIte]
          field_simp [hd]
          ring
        · simp [v, hr]
      simp_rw [hterm_r, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
      ring
    have hsum_quad :
        (∑ k : Fin m, (A2 (embed k) (embed k) +
          2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r))) +
        (-1) * (2 * (V * M 0).trace) =
        (∑ k : Fin m, A2 (embed k) (embed k)) -
        2 * ∑ k : Fin m, ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
          (A1 (embed k) r) ^ 2 / (lam r - lam (embed k)) := by
      rw [hVM0, Finset.mul_sum]
      calc
        (∑ k : Fin m, (A2 (embed k) (embed k) +
            2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r))) +
          (-1) * ∑ k : Fin m, 2 * ((∑ r : Fin n, (v k r) ^ 2) * lam (embed k))
            = ∑ k : Fin m, (A2 (embed k) (embed k) +
                (2 * (2 * ∑ r : Fin n, v k r * A1 (embed k) r + ∑ r : Fin n, (v k r) ^ 2 * lam r) -
                  2 * ((∑ r : Fin n, (v k r) ^ 2) * lam (embed k)))) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin m, (A2 (embed k) (embed k) +
              (-2 * ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
                (A1 (embed k) r) ^ 2 / (lam r - lam (embed k)))) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hquad_eval k]
        _ = (∑ k : Fin m, A2 (embed k) (embed k)) -
            2 * ∑ k : Fin m, ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
              (A1 (embed k) r) ^ 2 / (lam r - lam (embed k)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
    have hsum_dbl :
        ∑ k : Fin m, ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
          (A1 (embed k) r) ^ 2 / (lam r - lam (embed k)) =
        ∑ k ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
          ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
            (A1 k r) ^ 2 / (lam r - lam k) :=
      sum_embed_eq hmn (fun k => ∑ r ∈ Finset.univ.filter (fun i : Fin n => Dm ≤ i.val),
        (A1 k r) ^ 2 / (lam r - lam k))
    rw [← hsum_A2, ← hsum_dbl]
    linarith

end CrtViscosity
