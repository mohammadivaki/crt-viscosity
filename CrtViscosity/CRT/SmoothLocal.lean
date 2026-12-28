import CrtViscosity.CRT.SmoothPartial

/-!
# Local estimates for Theorem 1.6

On a compact neighborhood in a normal coordinate patch, we use a smooth
orthonormal frame. The matrices of α in all orthonormal frames form a
compact family over this neighborhood. This gives uniform ellipticity
and bounds for the matrix and mixed derivatives of F, as well as for Φ.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

private lemma sl_continuousOn_sum {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {u : Set X}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sl_clm_add_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (f g : V →L[ℝ] W) (x : V) : (f + g) x = f x + g x := rfl

private lemma sl_clm_smul_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousConstSMul ℝ W]
    (c : ℝ) (f : V →L[ℝ] W) (x : V) : (c • f) x = c • f x := rfl

private lemma sl_clm_sum_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W] {ι : Type*}
    (s : Finset ι) (f : ι → V →L[ℝ] W) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sl_clm_add_apply, ih]

private lemma sl_bilin_sum_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (c : ι → ℝ) (d : κ → ℝ) (u : ι → V) (v : κ → V) :
    B (∑ i ∈ s, c i • u i) (∑ j ∈ t, d j • v j) =
      ∑ i ∈ s, ∑ j ∈ t, c i * d j * B (u i) (v j) := by
  have h1 : B (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • B (u i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul B (c i) (u i)
  rw [h1, sl_clm_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sl_clm_smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]; ring

private lemma compact_orthogonal_matrices (n : ℕ) :
    IsCompact {Q : Matrix (Fin n) (Fin n) ℝ | Qᵀ * Q = 1 ∧ Q * Qᵀ = 1} := by
  have ht : Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ => Qᵀ) :=
    continuous_id.matrix_transpose
  refine ((isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1).image
    (Matrix.ofContinuousLinearEquiv ℝ).continuous).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (ht.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul ht) continuous_const)
  · intro Q hQ
    refine ⟨fun i j => Q i j, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact abs_entry_le_one_of_orth hQ.1 i j

private lemma compact_uniform_bound {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {K : Set X} (hK : IsCompact K) (f : X → ι → ℝ)
    (hf : ∀ i, ContinuousOn (fun p => f p i) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ i, |f p i| ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := f) (continuousOn_pi.2 hf)
  refine ⟨max B 0, le_max_right _ _, fun p hp i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans ((hB p hp).trans (le_max_left _ _))

private lemma compact_ellipticity {X : Type*} [TopologicalSpace X] {n : ℕ}
    {K : Set X} (hK_comp : IsCompact K) (hne : K.Nonempty)
    (G : X → Matrix (Fin n) (Fin n) ℝ)
    (hGrad_cont : ∀ i j, ContinuousOn (fun z => G z i j) K)
    (hPD : ∀ z ∈ K, (G z).PosDef) :
    ∃ lamF : ℝ, 0 < lamF ∧ ∀ z ∈ K, ∀ v : Fin n → ℝ,
      lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, G z i j * v i * v j := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨1, zero_lt_one, fun _ _ v => by simp⟩
  · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, Nat.pos_of_ne_zero hn0⟩
    have he0S : e0 ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _
    have hKS_comp : IsCompact (K ×ˢ S) := hK_comp.prod hS_comp
    have hKS_ne : (K ×ˢ S).Nonempty := ⟨(x₀, e0), hx₀, he0S⟩
    let q : X × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
      ∑ i, ∑ j, G p.1 i j * (p.2.ofLp i) * (p.2.ofLp j)
    have hq_cont : ContinuousOn q (K ×ˢ S) := by
      refine sl_continuousOn_sum fun i _ => sl_continuousOn_sum fun j _ => ?_
      have h1 : ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin n) => G p.1 i j)
          (K ×ˢ S) :=
        (hGrad_cont i j).comp continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin n) => p.2.ofLp i) (K ×ˢ S) :=
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
      have h3 : ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin n) => p.2.ofLp j) (K ×ˢ S) :=
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn
      exact (h1.mul h2).mul h3
    obtain ⟨⟨z₀, u₀⟩, ⟨hz₀K, hu₀S⟩, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne hq_cont
    have hu₀_ne : (fun i => u₀.ofLp i) ≠ 0 := by
      intro h0
      have hu0 : u₀ = 0 := by ext i; exact congrFun h0 i
      rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu₀S
      norm_num at hu₀S
    have hpd0 : (G z₀).PosDef :=
      hPD z₀ hz₀K
    have hlam_pos : 0 < q (z₀, u₀) := by
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd0).2 hu₀_ne
      have hquad : star (fun i => u₀.ofLp i) ⬝ᵥ (G z₀ *ᵥ (fun i => u₀.ofLp i)) =
          q (z₀, u₀) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, q]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rwa [← hquad]
    refine ⟨q (z₀, u₀), hlam_pos, fun z hzK v => ?_⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    by_cases hw0 : ‖w‖ = 0
    · have hv0 : ∀ i, v i = 0 := fun i => by
        have : w = 0 := norm_eq_zero.mp hw0
        exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => u.ofLp i) this
      simp [hv0]
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
      have huS : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ (ne_of_gt hw_pos)]
      have hle : q (z₀, u₀) ≤ q (z, u) := hmin ⟨hzK, huS⟩
      have hw_sq : ∑ i : Fin n, (v i) ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      have hscale : ∑ i, ∑ j, G z i j * v i * v j = ‖w‖ ^ 2 * q (z, u) := by
        simp only [q, u, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hwi : w.ofLp i = v i := rfl
        have hwj : w.ofLp j = v j := rfl
        rw [hwi, hwj]; field_simp [ne_of_gt hw_pos]
      rw [hw_sq, hscale, mul_comm (q (z₀, u₀))]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} (hn : Module.finrank ℝ E = n)

private abbrev slHomTop : ∀ x : M, TopologicalSpace (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => ContinuousLinearMap.topologicalSpace

private abbrev slBilinTop : ∀ x : M, TopologicalSpace (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => ContinuousLinearMap.topologicalSpace

attribute [local instance] slHomTop slBilinTop

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Differentiate in the manifold variable along a smooth local field
while allowing the parameter to vary. -/
private lemma continuousOn_param_mvfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V × M → ℝ) (s : Set (V × M)) (v : Π z : M, TangentSpace I z)
    (hg : ∀ p ∈ s, ContMDiffAt ((𝓘(ℝ,V)).prod I) 𝓘(ℝ) 2 g p)
    (hv : ∀ p ∈ s, ContMDiffAt I I.tangent ∞ (T% v) p.2) :
    ContinuousOn (fun p : V × M => mvfderiv I (fun y => g (p.1,y)) p.2 (v p.2)) s := by
  let J := 𝓘(ℝ,V)
  let W : V × M → TangentBundle (J.prod I) (V × M) := fun p => ⟨p, (0, v p.2)⟩
  have hW : ∀ p ∈ s, ContMDiffAt (J.prod I) (J.prod I).tangent ∞ W p := by
    intro p hp
    have heq : W = (equivTangentBundleProd J V I M).symm ∘
        fun p : V × M => (Bundle.zeroSection V (TangentSpace J) p.1, ⟨p.2, v p.2⟩) := rfl
    rw [heq]
    exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp p
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := V))).comp contMDiff_fst).contMDiffAt
        ).prodMk ((hv p hp).comp p contMDiff_snd.contMDiffAt))
  have hdiff : ContinuousOn (fun p => mvfderiv (J.prod I) g (W p).proj (W p).snd) s := by
    intro p hp
    have h := ContMDiffAt.contMDiffAt_mvfderiv_apply (p := W p) (m := 1) (hg p hp)
      (by norm_num)
    exact (h.continuousAt.comp (hW p hp).continuousAt).continuousWithinAt
  refine hdiff.congr fun p hp => ?_
  have h := mvfderiv_comp_apply (f := fun y : M => (p.1,y)) (g := g)
    p.2 ((hg p hp).mdifferentiableAt (by norm_num))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (v p.2)
  rw [mfderiv_prod_right] at h
  exact h

private lemma compact_tensor_bound {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (T : X → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hc : ContinuousOn (fun p => ∑ i, ∑ j, ∑ r, ∑ s, (T p i j r s) ^ 2) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ i j r s, |T p i j r s| ≤ B := by
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hKne (Real.continuous_sqrt.comp_continuousOn hc)
  refine ⟨_, Real.sqrt_nonneg (∑ i, ∑ j, ∑ r, ∑ s, (T q i j r s) ^ 2),
    fun p hp i j r s => le_trans ?_ (hmax hp)⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_trans
    (Finset.single_le_sum (f := fun l => (T p i j r l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
    (le_trans
      (Finset.single_le_sum (f := fun k => ∑ l, (T p i j k l) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r))
      (le_trans
        (Finset.single_le_sum (f := fun b => ∑ k, ∑ l, (T p i b k l) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, ∑ l, (T p a b k l) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))))

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
set_option maxHeartbeats 600000 in
private lemma compact_operator_bounds {Γ : CurvatureCone n}
    (F : SmoothPointwiseCurvatureFn I M n Γ)
    {K Ubig : Set M} (hK_comp : IsCompact K) (hKne : K.Nonempty)
    (hUbig_open : IsOpen Ubig) (hK_sub_Ubig : K ⊆ Ubig)
    (A_E : M → Matrix (Fin n) (Fin n) ℝ) (hAE_cont : ContinuousOn A_E Ubig)
    (hAE_sym : ∀ z ∈ Ubig, (A_E z).IsHermitian)
    (hAE_adm : ∀ z (hz : z ∈ Ubig), sortedEig (hAE_sym z hz) ∈ Γ.carrier)
    (Ef : Fin n → Π z : M, TangentSpace I z)
    (hEf_sm : ∀ a : Fin n, ContMDiffOn I I.tangent ∞ (T% (Ef a)) Ubig) :
    ∃ (lamF LamF B : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ B ∧
      ∀ (x : M), x ∈ K → ∀ O : Matrix (Fin n) (Fin n) ℝ, Oᵀ * O = 1 → O * Oᵀ = 1 →
        (∀ k : Fin n, tangentBasisAt I hn x k = ∑ a, O a k • Ef a x) →
        ∀ A, A = rotMat O (A_E x) →
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, F.dA A x i j * v i * v j) ∧
          (∀ i j, |F.dA A x i j| ≤ LamF) ∧
          (∀ i j r s, |F.d2A A x i j r s| ≤ B) ∧
          (∀ i j r s, |F.Phi A x i j r s| ≤ B) ∧
          (∀ k i j, |F.dxdA hn A x k i j| ≤ B) := by
  obtain ⟨x₀, hx₀K⟩ := hKne
  -- Take all orthogonal changes of the smooth frame over K.
  let Oset := {Q : Matrix (Fin n) (Fin n) ℝ | Qᵀ * Q = 1 ∧ Q * Qᵀ = 1}
  let S : Set (Matrix (Fin n) (Fin n) ℝ × M) :=
    (fun p => (rotMat p.2 (A_E p.1), p.1)) '' (K ×ˢ Oset)
  have hS : IsCompact S := by
    refine (hK_comp.prod (compact_orthogonal_matrices n)).image_of_continuousOn ?_
    have hA : ContinuousOn (fun p : M × Matrix (Fin n) (Fin n) ℝ => A_E p.1) (K ×ˢ Oset) :=
      hAE_cont.comp continuousOn_fst (fun _ hp => hK_sub_Ubig hp.1)
    exact (((continuous_snd.matrix_transpose.continuousOn.mul hA).mul
      continuousOn_snd).prodMk continuousOn_fst)
  have hSne : S.Nonempty :=
    ⟨_, (x₀,1), ⟨hx₀K, by simp [Oset]⟩, rfl⟩
  have hSadm : ∀ p ∈ S, ∃ h : p.1.IsHermitian, sortedEig h ∈ Γ.carrier := by
    rintro _ ⟨⟨z,Q⟩, ⟨hz,hQ,hQ'⟩, rfl⟩
    refine ⟨rotMat_isHermitian Q (hAE_sym z (hK_sub_Ubig hz)), ?_⟩
    rw [sortedEig_rotMat _ hQ hQ']
    exact hAE_adm z (hK_sub_Ubig hz)
  have hsm : ∀ i j : Fin n, ∀ p ∈ S,
      ContMDiffAt ((𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)).prod I) 𝓘(ℝ) 2
        (fun z => F.dA z.1 z.2 i j) p := by
    intro i j p hp
    obtain ⟨h, hh⟩ := hSadm p hp
    exact F.smooth_dA p.1 h hh p.2 i j
  have hcont : ∀ i j : Fin n,
      ContinuousOn (fun p : Matrix (Fin n) (Fin n) ℝ × M => F.dA p.1 p.2 i j) S :=
    fun i j p hp => (hsm i j p hp).continuousAt.continuousWithinAt
  obtain ⟨lamF, hlamF_pos, hlamF⟩ := compact_ellipticity hS hSne
    (fun p => F.dA p.1 p.2) hcont (by
      intro p hp
      obtain ⟨h, hh⟩ := hSadm p hp
      exact F.strictly_elliptic p.1 h hh p.2)
  obtain ⟨LamF, hLamF_nn, hLamF⟩ := compact_uniform_bound hS
    (fun p (a : Fin n × Fin n) => F.dA p.1 p.2 a.1 a.2) (fun a => hcont a.1 a.2)
  obtain ⟨MHess, hMHess_nn, hMHess⟩ := compact_uniform_bound hS
    (fun p (a : Fin n × Fin n × Fin n × Fin n) => F.d2A p.1 p.2 a.1 a.2.1 a.2.2.1 a.2.2.2)
    (by
      rintro ⟨i,j,r,s⟩ p hp
      obtain ⟨h, hh⟩ := hSadm p hp
      exact (F.cont_d2A p.1 h hh p.2 i j r s).continuousWithinAt)
  obtain ⟨MPhi, _, hMPhi⟩ := compact_tensor_bound hS hSne
    (fun p => F.Phi p.1 p.2) (by
      intro p hp
      obtain ⟨h, hh⟩ := hSadm p hp
      exact (F.phi_norm_cont p.1 h hh p.2).continuousWithinAt)
  obtain ⟨MMix, _, hMMix⟩ := compact_uniform_bound hS
    (fun p (a : Fin n × Fin n × Fin n) =>
      mvfderiv I (fun y => F.dA p.1 y a.2.1 a.2.2) p.2 (Ef a.1 p.2))
    (by
      rintro ⟨k,i,j⟩
      refine continuousOn_param_mvfderiv I (fun z => F.dA z.1 z.2 i j) S (Ef k) (hsm i j) ?_
      rintro _ ⟨⟨z,Q⟩, hz, rfl⟩
      exact (hEf_sm k).contMDiffAt (hUbig_open.mem_nhds (hK_sub_Ubig hz.1)))

  refine ⟨lamF, LamF, max MHess (max MPhi (n * MMix)), hlamF_pos, hLamF_nn,
    hMHess_nn.trans (le_max_left _ _), fun x hxK O hO hO' hO_exp A hval_eq => ?_⟩
  have hp : (A, x) ∈ S :=
    ⟨(x, O), ⟨hxK, hO, hO'⟩, Prod.ext hval_eq.symm rfl⟩
  refine ⟨hlamF (A,x) hp, fun i j => hLamF (A,x) hp (i,j), ?_, ?_, ?_⟩
  · intro i j r s
    exact (hMHess (A,x) hp (i,j,r,s)).trans (le_max_left _ _)
  · intro i j r s
    exact (hMPhi (A,x) hp i j r s).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro k i j
    refine le_trans (b := n * MMix) ?_
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [SmoothPointwiseCurvatureFn.dxdA, hO_exp k, map_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (b := ∑ _ : Fin n, MMix) (Finset.sum_le_sum fun a _ => ?_) (by simp)
    rw [map_smul, smul_eq_mul, abs_mul]
    exact (mul_le_mul (abs_entry_le_one_of_orth hO a k) (hMMix (A,x) hp (a,i,j))
      (abs_nonneg _) zero_le_one).trans (one_mul _).le

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 900000 in
/-- Uniform local estimates for a smooth admissible tensor in Theorem 1.6. -/
theorem smooth_pointwise_local_bounds {Γ : CurvatureCone n}
    (F : SmoothPointwiseCurvatureFn I M n Γ)
    (α : SmoothBilinSection I M)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (lamF LamF Mbound : ℝ), 0 < lamF ∧ 0 ≤ LamF ∧ 0 ≤ Mbound ∧
        ∀ x ∈ U,
          (∀ v : Fin n → ℝ, lamF * (∑ i, (v i) ^ 2) ≤
            ∑ i, ∑ j, F.dA ((α.toSmoothSymTensor I hn).val x) x i j * v i * v j) ∧
          (∀ i j, |F.dA ((α.toSmoothSymTensor I hn).val x) x i j| ≤ LamF) ∧
          (∀ i j r s, |F.d2A ((α.toSmoothSymTensor I hn).val x) x i j r s| ≤ Mbound) ∧
          (∀ i j r s, |F.Phi ((α.toSmoothSymTensor I hn).val x) x i j r s| ≤ Mbound) ∧
          (∀ k i j, |F.dxdA hn ((α.toSmoothSymTensor I hn).val x) x k i j| ≤ Mbound) ∧
          (∀ i j k l, |(tauCetiRiemannianManifold I hn).Rm x i j k l| ≤ Mbound) ∧
          (∀ a b c, |(α.toSmoothSymTensor I hn).deriv1 x a b c| ≤ Mbound) := by
  set cov := leviCivitaConnection I M
  let b₀ := tangentBasisAt I hn x₀
  obtain ⟨R, hR_pos, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) x₀
  let Ubig : Set M := riemannianExp I M x₀ '' Metric.ball 0 R
  have hUbig_open : IsOpen Ubig := hN.isOpen_image
  -- The closed half-ball maps to a compact neighborhood in the patch.
  let U : Set M := riemannianExp I M x₀ '' Metric.ball (0 : TangentSpace I x₀) (R / 2)
  let K : Set M := riemannianExp I M x₀ '' Metric.closedBall (0 : TangentSpace I x₀) (R / 2)
  have hball_sub : Metric.closedBall (0 : TangentSpace I x₀) (R / 2) ⊆ Metric.ball 0 R := fun v hv => by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hU_sub_K : U ⊆ K := Set.image_mono Metric.ball_subset_closedBall
  have hK_sub_Ubig : K ⊆ Ubig := Set.image_mono hball_sub
  have hx₀U : x₀ ∈ U := ⟨0, Metric.mem_ball_self (half_pos hR_pos), riemannianExp_zero x₀⟩
  have hU_open : IsOpen U := by
    have heq : U = Ubig ∩ (riemannianLog I M x₀ (Metric.ball 0 R)) ⁻¹'
        Metric.ball (0 : TangentSpace I x₀) (R / 2) := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩
        have hvR : v ∈ Metric.ball (0 : TangentSpace I x₀) R :=
          hball_sub (Metric.ball_subset_closedBall hv)
        exact ⟨⟨v, hvR, rfl⟩, by simpa [hN.riemannianLog_riemannianExp hvR] using hv⟩
      · rintro ⟨⟨v, hvR, rfl⟩, hlog⟩
        rw [Set.mem_preimage, hN.riemannianLog_riemannianExp hvR] at hlog
        exact ⟨v, hlog, rfl⟩
    rw [heq]
    have hlog_cont : ContinuousOn (riemannianLog I M x₀ (Metric.ball 0 R)) Ubig :=
      (hN.contMDiffOn_riemannianLog).continuousOn
    exact hlog_cont.isOpen_inter_preimage hUbig_open Metric.isOpen_ball
  have hK_comp : IsCompact K := by
    have hexp_cont : ContinuousOn (riemannianExp I M x₀) (Metric.closedBall 0 (R / 2)) :=
      ((contMDiffOn_riemannianExp (I := I) x₀).mono (hball_sub.trans hN.subset_expDomain)).continuousOn
    exact (isCompact_closedBall (0 : TangentSpace I x₀) (R / 2)).image_of_continuousOn hexp_cont
  -- Smooth orthonormal frame on the normal coordinate patch.
  let Ef : Fin n → Π z : M, TangentSpace I z := fun a =>
    normalOrthonormalFrame I M x₀ (Metric.ball 0 R) b₀ a
  have hEf_sm : ∀ a : Fin n, ContMDiffOn I I.tangent ∞ (T% (Ef a)) Ubig := fun a =>
    hN.contMDiffOn_normalOrthonormalFrame b₀ a
  let bEf : ∀ z ∈ Ubig, OrthonormalBasis (Fin n) ℝ (TangentSpace I z) := fun z hz =>
    OrthonormalBasis.mk (hN.orthonormal_normalOrthonormalFrame b₀ hz)
      ((hN.isLocalFrameOn_normalOrthonormalFrame b₀).generating hz)
  -- Smooth matrix `A_E z` of `α` in `Ef`
  let A_E : M → Matrix (Fin n) (Fin n) ℝ := fun z =>
    Matrix.of fun a b => α.toFun z (Ef a z) (Ef b z)
  have hAE_cont : ContinuousOn A_E Ubig := by
    have hent : ∀ a b : Fin n, ContinuousOn (fun z => A_E z a b) Ubig := fun a b =>
      (α.smooth.contMDiffOn.clm_bundle_apply₂_trivial (hEf_sm a) (hEf_sm b)).continuousOn
    have hpi : ContinuousOn (fun z (a b : Fin n) => A_E z a b) Ubig :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hent a b
    exact (Matrix.ofContinuousLinearEquiv ℝ).continuous.comp_continuousOn hpi
  -- Orthogonal transition `O z` from `bEf z` to `tangentBasisAt z`, so `α.val z = rotMat (O z) (A_E z)`
  have hconj : ∀ z ∈ Ubig, ∃ O : Matrix (Fin n) (Fin n) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      (α.toSmoothSymTensor I hn).val z = rotMat O (A_E z) := fun z hz => by
    let O := basisTransitionMat (bEf z hz) (tangentBasisAt I hn z)
    refine ⟨O, basisTransitionMat_transpose_mul _ _, basisTransitionMat_mul_transpose _ _, ?_⟩
    ext i j
    simp only [SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, rotMat_apply, A_E]
    have hi : tangentBasisAt I hn z i = ∑ p, O p i • Ef p z := by
      simpa [bEf, O] using (sum_basisTransitionMat_smul (bEf z hz) (tangentBasisAt I hn z) i).symm
    have hj : tangentBasisAt I hn z j = ∑ q, O q j • Ef q z := by
      simpa [bEf, O] using (sum_basisTransitionMat_smul (bEf z hz) (tangentBasisAt I hn z) j).symm
    rw [hi, hj, sl_bilin_sum_sum]
  have hAE_sym : ∀ z ∈ Ubig, (A_E z).IsHermitian := fun z _ => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b; exact α.symm z (Ef b z) (Ef a z)
  have hAE_adm : ∀ z (hz : z ∈ Ubig), sortedEig (hAE_sym z hz) ∈ Γ.carrier := fun z hz => by
    obtain ⟨O, hO, hO', hval⟩ := hconj z hz
    have h1 : A_E z = rotMat Oᵀ ((α.toSmoothSymTensor I hn).val z) := by
      rw [hval]; simp only [rotMat, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc O Oᵀ, hO', Matrix.one_mul, Matrix.mul_one]
    have hrot := sortedEig_rotMat ((α.toSmoothSymTensor I hn).val_symm z)
      (by rw [Matrix.transpose_transpose]; exact hO')
      (by rw [Matrix.transpose_transpose]; exact hO)
    have heq : sortedEig (hAE_sym z hz) = sortedEig ((α.toSmoothSymTensor I hn).val_symm z) :=
      (sortedEig_congr (hAE_sym z hz) _ h1).trans hrot
    rw [heq]; exact hadm z

  obtain ⟨lamF, LamF, B, hlamF_pos, hLamF_nn, hB_nn, hB⟩ :=
    compact_operator_bounds I hn F hK_comp ⟨x₀,hU_sub_K hx₀U⟩ hUbig_open hK_sub_Ubig
      A_E hAE_cont hAE_sym hAE_adm Ef hEf_sm
  -- Continuity of `Rm_E z a b c d` and `D1_E z a b c` on `Ubig`
  let Rm_E : M → Fin n → Fin n → Fin n → Fin n → ℝ := fun z a b c d =>
    cov.riemannCurvatureTensor z (Ef a z) (Ef b z) (Ef d z) (Ef c z)
  have hRmE_cont : ∀ a b c d : Fin n, ContinuousOn (fun z => Rm_E z a b c d) Ubig := by
    intro a b c d z hz
    -- Extend `Ef a, Ef b, Ef c, Ef d` locally near `z ∈ Ubig`
    have hext (p : Fin n) := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
      isCompact_singleton (by rw [nhdsSet_singleton]; exact hUbig_open.mem_nhds hz) (hEf_sm p)
    choose e he_eq _ using hext
    simp only [nhdsSet_singleton] at he_eq
    have hcurv_sm : ContMDiff I I.tangent ∞
        (T% (fun y => cov.curvatureTensor y (e a y) (e b y) (e d y))) := by
      have he_sm1 : ∀ p : Fin n, CMDiff (∞ + 1) (T% (fun y => e p y)) := fun p => by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using (e p).contMDiff
      have hbd : CMDiff (∞ + 1) (T% (fun w => cov (e d) w (e b w))) := by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
          CovariantDerivative.contMDiff_apply cov (e b).contMDiff (he_sm1 d)
      have had' : CMDiff (∞ + 1) (T% (fun w => cov (e d) w (e a w))) := by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
          CovariantDerivative.contMDiff_apply cov (e a).contMDiff (he_sm1 d)
      have h1 : CMDiff ∞ (T% (fun y => cov (fun w => cov (e d) w (e b w)) y (e a y))) :=
        CovariantDerivative.contMDiff_apply cov (e a).contMDiff hbd
      have h2 : CMDiff ∞ (T% (fun y => cov (fun w => cov (e d) w (e a w)) y (e b y))) :=
        CovariantDerivative.contMDiff_apply cov (e b).contMDiff had'
      have h3 : CMDiff ∞ (T% (fun y => cov (e d) y (VectorField.mlieBracket I (e a) (e b) y))) :=
        CovariantDerivative.contMDiff_apply cov
          (VectorField.contMDiff_mlieBracket (e a).contMDiff (e b).contMDiff) (he_sm1 d)
      exact ((h1.sub_section h2).sub_section h3).congr fun y =>
        congrArg (TotalSpace.mk' E (E := TangentSpace I) y) (by
          rw [cov.curvatureTensor_apply y (e a).contMDiff (e b).contMDiff (e d).contMDiff,
            cov.curvatureOperator_apply]; rfl)
    have hglob : ContMDiff I 𝓘(ℝ) ∞
        (fun y => cov.riemannCurvatureTensor y (e a y) (e b y) (e d y) (e c y)) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hcurv_sm (e c).contMDiff
    refine (hglob.continuous.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [he_eq a, he_eq b, he_eq c, he_eq d] with y ha hb hc hd
    simp only [Rm_E, ha, hb, hc, hd]
  let D1_E : M → Fin n → Fin n → Fin n → ℝ := fun z a b c =>
    cov.derivBilinearTensor α.toFun z (Ef a z) (Ef b z) (Ef c z)
  have hD1E_cont : ∀ a b c : Fin n, ContinuousOn (fun z => D1_E z a b c) Ubig := by
    intro a b c z hz
    have hext (p : Fin n) := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
      isCompact_singleton (by rw [nhdsSet_singleton]; exact hUbig_open.mem_nhds hz) (hEf_sm p)
    choose e he_eq _ using hext
    simp only [nhdsSet_singleton] at he_eq
    have hB_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w →L[ℝ] ℝ) y
          (cov.bilinear α.toFun y (e c y))) :=
      CovariantDerivative.contMDiff_apply cov.bilinear (e c).contMDiff (by simpa using α.smooth)
    have hglob : ContMDiff I 𝓘(ℝ) ∞ (fun y => cov.derivBilinearTensor α.toFun y (e a y) (e b y) (e c y)) := by
      have heq : (fun y => cov.derivBilinearTensor α.toFun y (e a y) (e b y) (e c y)) =
          fun y => cov.bilinear α.toFun y (e c y) (e a y) (e b y) := funext fun y =>
        (cov.bilinear_apply (α.smooth.mdifferentiableAt (by simp)) (e c y) (e a y) (e b y)).symm
      rw [heq]
      exact contMDiffOn_univ.mp (hB_sm.contMDiffOn.clm_bundle_apply₂_trivial
        (e a).contMDiff.contMDiffOn (e b).contMDiff.contMDiffOn)
    refine (hglob.continuous.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [he_eq a, he_eq b, he_eq c] with y ha hb hc
    simp only [D1_E, ha, hb, hc]
  have hK_ne : K.Nonempty := ⟨x₀, hU_sub_K hx₀U⟩
  have hmax_on : ∀ (g : M → ℝ), ContinuousOn g Ubig → (∀ z ∈ K, 0 ≤ g z) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, g z ≤ C := fun g hg hnn => by
    obtain ⟨z₁, hz₁, hmax⟩ := hK_comp.exists_isMaxOn hK_ne (hg.mono hK_sub_Ubig)
    exact ⟨g z₁, hnn z₁ hz₁, fun z hz => hmax hz⟩
  obtain ⟨MRm, _, hMRm⟩ := hmax_on
    (fun z => ∑ a, ∑ b, ∑ c, ∑ d, |Rm_E z a b c d|)
    (sl_continuousOn_sum fun a _ =>
      sl_continuousOn_sum fun b _ =>
        sl_continuousOn_sum fun c _ =>
          sl_continuousOn_sum fun d _ => (hRmE_cont a b c d).abs)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨MD1, _, hMD1⟩ := hmax_on
    (fun z => ∑ a, ∑ b, ∑ c, |D1_E z a b c|)
    (sl_continuousOn_sum fun a _ =>
      sl_continuousOn_sum fun b _ =>
        sl_continuousOn_sum fun c _ => (hD1E_cont a b c).abs)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)

  let Mbound := max B (max MRm MD1)
  have hMb_nn : 0 ≤ Mbound := hB_nn.trans (le_max_left _ _)
  refine ⟨U, hU_open, hx₀U, lamF, LamF, Mbound, hlamF_pos, hLamF_nn, hMb_nn, fun x hxU => ?_⟩
  have hxK : x ∈ K := hU_sub_K hxU
  have hxUbig : x ∈ Ubig := hK_sub_Ubig hxK
  let O := basisTransitionMat (bEf x hxUbig) (tangentBasisAt I hn x)
  have hO : Oᵀ * O = 1 := basisTransitionMat_transpose_mul _ _
  have hO' : O * Oᵀ = 1 := basisTransitionMat_mul_transpose _ _
  have hO_exp : ∀ m : Fin n, tangentBasisAt I hn x m = ∑ a, O a m • Ef a x := fun m => by
    simpa [bEf, O] using (sum_basisTransitionMat_smul (bEf x hxUbig) (tangentBasisAt I hn x) m).symm
  have hval_eq : (α.toSmoothSymTensor I hn).val x = rotMat O (A_E x) := by
    ext i j
    simp only [SmoothBilinSection.toSmoothSymTensor, Matrix.of_apply, rotMat_apply, A_E]
    rw [hO_exp i, hO_exp j, sl_bilin_sum_sum]

  obtain ⟨hpos, hfirst, hsecond, hphi, hmixed⟩ := hB x hxK O hO hO' hO_exp _ hval_eq
  refine ⟨hpos, hfirst, fun i j r s => (hsecond i j r s).trans (le_max_left _ _),
    fun i j r s => (hphi i j r s).trans (le_max_left _ _),
    fun k i j => (hmixed k i j).trans (le_max_left _ _), ?_, ?_⟩
  · -- `|Rm| ≤ Mbound`
    intro i j k l
    have hRm_eq : (tauCetiRiemannianManifold I hn).Rm x i j k l = rotTensor4 O (Rm_E x) i j k l := by
      have hR_lin : ∀ (u₁ u₂ u₃ u₄ : TangentSpace I x),
          cov.riemannCurvatureTensor x u₁ u₂ u₃ u₄ = ⟪cov.curvatureTensor x u₁ u₂ u₃, u₄⟫_ℝ :=
        fun _ _ _ _ => rfl
      simp only [tauCetiRiemannianManifold, hO_exp, rotTensor4]
      change ⟪cov.curvatureTensor x (∑ a, O a i • Ef a x) (∑ b, O b j • Ef b x) (∑ d, O d l • Ef d x),
        ∑ c, O c k • Ef c x⟫_ℝ = _
      have hC1 : cov.curvatureTensor x (∑ a, O a i • Ef a x) =
          ∑ a, O a i • cov.curvatureTensor x (Ef a x) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul _ _ _
      rw [hC1, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left]
      have hC2 : cov.curvatureTensor x (Ef a x) (∑ b, O b j • Ef b x) =
          ∑ b, O b j • cov.curvatureTensor x (Ef a x) (Ef b x) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun b _ => map_smul _ _ _
      rw [hC2, LinearMap.sum_apply, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [LinearMap.smul_apply, real_inner_smul_left, map_sum, sum_inner, Finset.mul_sum]
      have hinner_exp : ∀ d : Fin n,
          ⟪cov.curvatureTensor x (Ef a x) (Ef b x) (O d l • Ef d x), ∑ c, O c k • Ef c x⟫_ℝ =
          ∑ c, O c k * (O d l * Rm_E x a b c d) := fun d => by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun c _ => by
          rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hR_lin]
          change O d l * (O c k * Rm_E x a b c d) = _
          ring
      simp_rw [hinner_exp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hRm_eq]
    exact le_trans (abs_rotTensor4_le_sum_abs hO' (Rm_E x) i j k l)
      (le_trans (hMRm x hxK) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · -- `|deriv1| ≤ Mbound`
    intro a b c
    have hD1_eq : (α.toSmoothSymTensor I hn).deriv1 x a b c = rotTensor3 O (D1_E x) a b c := by
      simp only [SmoothBilinSection.toSmoothSymTensor, hO_exp, rotTensor3]
      have hL1 : cov.derivBilinearTensor α.toFun x (∑ p, O p a • Ef p x) =
          ∑ p, O p a • cov.derivBilinearTensor α.toFun x (Ef p x) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun p _ => map_smul _ _ _
      rw [hL1, sl_clm_sum_apply, sl_clm_sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sl_clm_smul_apply, sl_clm_smul_apply, smul_eq_mul, sl_bilin_sum_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by change O p a * (O q b * O r c * D1_E x p q r) = _; ring
    rw [hD1_eq]
    exact le_trans (abs_rotTensor3_le_sum_abs hO' (D1_E x) a b c)
      (le_trans (hMD1 x hxK) (le_trans (le_max_right _ _) (le_max_right _ _)))

end CrtViscosity
