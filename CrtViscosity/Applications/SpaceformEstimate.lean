import CrtViscosity.Applications.NormalDerivatives
import CrtViscosity.Applications.FrozenHessian
import CrtViscosity.Applications.SpaceformHeight

/-! The principal-direction estimate in Theorem 2.5. -/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity.Spaceform

noncomputable section

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [T2Space N] [ChartedSpace HN N] [IsManifold J ∞ N]

variable {n d : ℕ}

omit [I.Boundaryless] [T2Space M] in
private lemma remove_inverse {f_M : M → ℝ} (hfM_sm : ContMDiff I 𝓘(ℝ) ∞ f_M)
    (hF_pos : ∀ x, 0 < f_M x) (x : M) (em : TangentSpace I x)
    {B C R τ : ℝ} (hB : f_M x ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : -C * R ≤ hessian I (fun y => (f_M y)⁻¹) x em em + τ * (f_M x)⁻¹) :
    -(B^2 * C) * R ≤ 2 * (f_M x)⁻¹ * (mvfderiv I f_M x em)^2 -
        hessian I f_M x em em + τ * f_M x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hhess_inv :
      2 * (f_M x)⁻¹ * (mvfderiv I f_M x em) ^ 2 - hessian I f_M x em em =
        (f_M x) ^ 2 * hessian I (fun y => (f_M y)⁻¹) x em em := by
    have hinv_eq : (fun y => (f_M y)⁻¹) = fun y => (f_M y) ^ (-1 : ℝ) :=
      funext fun y => by rw [Real.rpow_neg_one]
    rw [hinv_eq, hessian_rpow I ((hfM_sm x).of_le (by simp)) (hF_pos x) (-1) em]
    have hpos := hF_pos x
    have hne : f_M x ≠ 0 := ne_of_gt hpos
    have hr1 : (f_M x) ^ ((-1 : ℝ) - 1) = ((f_M x) ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hpos),
        Real.rpow_natCast]
    have hr2 : (f_M x) ^ ((-1 : ℝ) - 2) = ((f_M x) ^ 3)⁻¹ := by
      rw [show (-1 : ℝ) - 2 = -(3 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hpos),
        Real.rpow_natCast]
    rw [hr1, hr2]
    field_simp [hne]
    ring
  rw [hhess_inv]
  calc
    _ ≤ (f_M x)^2 * (-C * R) := by
      have hsq := pow_le_pow_left₀ (hF_pos x).le hB 2
      linarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg hC hR)]
    _ ≤ (f_M x)^2 * (hessian I (fun y => (f_M y)⁻¹) x em em + τ * (f_M x)⁻¹) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      have := (hF_pos x).ne'
      field_simp

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ EN]
  [T2Space N] in
private lemma unit_tangent
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    gN (f x) (mfderiv I J f x v) (mfderiv I J f x v) = 1 := by
  simpa [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    real_inner_self_eq_norm_sq, hv] using hf x v v

omit [I.Boundaryless] in
private lemma coordDD_eq
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1)
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    {b ρ : N → Coord d} (hb : ContMDiff J 𝓘(ℝ, Coord d) ∞ b)
    (hh : ∀ (i : Fin d) (y : N) (u v : TangentSpace J y),
      ambientHessian J gN (fun t => b t i) y u v = ρ y i * gN y u v)
    (x : M) (e : TangentSpace I x) (he : ‖e‖ = 1) :
    let l := (scalarSFFSection I J hf hν_sm).toFun x e e
    let Z : Coord d := fun i => normalHeight I J f ν (fun p => b p i) x
    coordDD I (b ∘ f) x e = ρ (f x) - (σ * l) • Z := by
  funext i
  have hbi := contMDiff_pi_module_iff.mp hb i
  have h := hessian_comp_immersion I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit
    ((hbi (f x)).of_le (by simp)) e e
  rw [hh i, unit_tangent I J hf x e he, mul_one] at h
  exact h

private lemma normal_jet (hn : finrank ℝ EM = n) (h : SmoothBilinSection I M)
    (hcod : IsLeviCivitaCodazzi I h) {Y Z : M → Coord d}
    (hY : ContMDiff I 𝓘(ℝ, Coord d) ∞ Y) (hZ : ContMDiff I 𝓘(ℝ, Coord d) ∞ Z)
    (hd : ∀ (i : Fin d) (x : M) (v : TangentSpace I x),
      mvfderiv I (fun y => Z y i) x v = h.toFun x v (mgradient I (fun y => Y y i) x))
    (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hQ : Qᵀ * Q = 1) (hdiag : rotMat Q ((h.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam)
    (m : Fin n) :
    let e := rotateBasis (tangentBasisAt I hn x) Q hQ
    let r := rotTensor3 Q ((h.toSmoothSymTensor I hn).deriv1 x) m m
    coordD I Z x (e m) = lam m • coordD I Y x (e m) ∧
    coordDD I Z x (e m) = (∑ k, r k • coordD I Y x (e k)) + lam m • coordDD I Y x (e m) := by
  have hi (i : Fin d) := normal_principal I hn h hcod
    (contMDiff_pi_module_iff.mp hY i) (contMDiff_pi_module_iff.mp hZ i) (hd i) x Q lam hQ hdiag m
  refine ⟨funext (fun i => (hi i).1), ?_⟩
  funext i
  simp only [Pi.add_apply, Finset.sum_apply]
  exact (hi i).2

attribute [local instance] CrtViscosity.instContMDiffLeviCivitaNondegenerate

/-- Coordinates of the normal in the ambient linear space. -/
def normalCoords (f : C^∞⟮I, M; J, N⟯)
    (ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x)
    (b : N → Coord d) (x : M) : Coord d :=
  fun i => normalHeight I J f ν (fun p => b p i) x

/-- Theorem 2.5 in coordinates whose Hessians are multiples of the ambient metric.
We fix the normal in the ambient inequality and estimate the terms from
differentiating it on the hypersurface. -/
theorem constant_rank_of_heights [ConnectedSpace M]
    (hn : Module.finrank ℝ EM = n) (hNdim : Module.finrank ℝ EN = n + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) gN f)
    {σ τ_N : ℝ} (hσ_sq : σ ^ 2 = 1)
    (hcurvN : ∀ (z : N) (a b c : TangentSpace J z),
      gN.leviCivitaConnection.curvatureTensor z a b c =
        τ_N • (gN z b c • a - gN z a c • b))
    {ν : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hν_sm : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (ν x)))
    (hν_nor : IsNormalSection gN f ν)
    (hν_unit : ∀ x : M, gN (f x) (ν x) (ν x) = σ)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (hpsd : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (scalarSFFSection I J hf hν_sm).toFun x v v)
    (hadm : ∀ x : M,
      sortedEig (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    {b ρ : N → Coord d} (hb : ContMDiff J 𝓘(ℝ, Coord d) ∞ b) (hρ : Continuous ρ)
    (hh : ∀ (i : Fin d) (y : N) (u v : TangentSpace J y),
      ambientHessian J gN (fun t => b t i) y u v = ρ y i * gN y u v)
    (F : Coord d × Coord d → ℝ)
    (hF : ∀ x, ContDiffAt ℝ ∞ F (b (f x), normalCoords I J f ν b x))
    (hpos : ∀ x, 0 < F (b (f x), normalCoords I J f ν b x))
    (hpde : ∀ x, Ψ.val (((scalarSFFSection I J hf hν_sm).toSmoothSymTensor I hn).val x) =
      F (b (f x), normalCoords I J f ν b x))
    (hamb : ∀ (x : M) (u : TangentSpace J (f x)),
      0 ≤ ambientHessian J gN (fun y => (F (b y, normalCoords I J f ν b x))⁻¹) (f x) u u +
        τ_N * (F (b (f x), normalCoords I J f ν b x))⁻¹ * gN (f x) u u) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I J hf hν_sm).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I J hf hν_sm).toFun y).toLinearMap) := by
  let h := scalarSFFSection I J hf hν_sm
  let hT := h.toSmoothSymTensor I hn
  have hcod : IsLeviCivitaCodazzi I h :=
    isLeviCivitaCodazzi_scalarSFF I J hn hNdim hf hσ_sq hcurvN hν_sm hν_nor hν_unit
  let Y := b ∘ f
  let Z := normalCoords I J f ν b
  let A := fun y => (Y y, Z y)
  let f_M := fun y => F (A y)
  let G := fun p => (F p)⁻¹
  have hY : ContMDiff I 𝓘(ℝ, Coord d) ∞ Y := hb.comp f.contMDiff
  have hZ : ContMDiff I 𝓘(ℝ, Coord d) ∞ Z := by
    exact contMDiff_pi_module_iff.mpr fun i =>
      contMDiff_normalHeight I J f hν_sm (contMDiff_pi_module_iff.mp hb i)
  have hd (i : Fin d) (x : M) (v : TangentSpace I x) :
      mvfderiv I (fun y => Z y i) x v = h.toFun x v (mgradient I (fun y => Y y i) x) :=
    mvfderiv_normalHeight I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit
      (ρ := fun y => ρ y i) (contMDiff_pi_module_iff.mp hb i) (hh i) x v
  have hA : ContMDiff I 𝓘(ℝ, Coord d × Coord d) ∞ A := hY.prodMk_space hZ
  have hfM : ContMDiff I 𝓘(ℝ) ∞ f_M := fun x => (hF x).contMDiffAt.comp x (hA x)
  have hG (x : M) : ContDiffAt ℝ 2 G (Y x, Z x) :=
    ((hF x).inv (hpos x).ne').of_le (by simp)
  have habs : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hσ_sq, Real.sqrt_one]
  refine theorem_2_5_spaceform_hypersurface_riemannian I J hn hNdim hf hσ_sq hcurvN
    hν_sm hν_nor hν_unit Ψ hpsd hadm f_M hfM hpos hpde ?_
  intro x₀
  obtain ⟨B,hB,hnear⟩ := uniform_bounds I hn h hY hZ.continuous
    (hρ.comp f.contMDiff.continuous) hfM.continuous x₀ (hG x₀)
  obtain ⟨U,hu,ho,hx₀⟩ := mem_nhds_iff.mp hnear
  have hC := errorBound_nonneg n hB
  refine ⟨U,ho,hx₀,B^2 * errorBound n B, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro x hx Q lam hQ hQ' hdiag m
  obtain ⟨hfx,hL,hH,hS,hZB,hP,hV⟩ := hu hx
  let e := rotateBasis (tangentBasisAt I hn x) Q hQ
  let r := rotTensor3 Q (hT.deriv1 x) m m
  let V := fun i => coordD I Y x (e i)
  have he (k : Fin n) : ‖e k‖ = 1 := e.orthonormal.norm_eq_one k
  have hl := posSemidef_diag_nonneg ((h.posSemidef_val_iff I hn x).mp (hpsd x)) hdiag m
  have hls := principal_le_size I hn h x Q lam hQ hQ' hdiag m
  have hval : h.toFun x (e m) (e m) = lam m := principal_value I hn h x Q lam hQ hdiag m
  have hacc : ‖coordDD I Y x (e m)‖ ≤ B := by
    have hacc' : coordDD I Y x (e m) = ρ (f x) - (σ * lam m) • Z x := by
      rw [← hval]
      exact coordDD_eq I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit hb hh x (e m) (he m)
    rw [hacc']
    refine (norm_sub_le _ _).trans (le_trans ?_ hP)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, habs, one_mul, abs_of_nonneg hl]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hls (norm_nonneg _))
  have hjet := normal_jet I hn h hcod hY hZ hd x Q lam hQ hdiag m
  refine remove_inverse I hfM hpos x (e m) hfx hC (add_nonneg hl (Real.sqrt_nonneg _)) ?_
  change _ ≤ hessian I (fun y => G (Y y,Z y)) x (e m) (e m) + τ_N * (f_M x)⁻¹
  rw [hessian_pair I hY hZ x (e m) (hG x), hjet.1, hjet.2]
  refine normal_error hB hl (hls.trans hS) r V (fun i => hV (e i) (he i))
    (V m) (coordDD I Y x (e m)) (hV (e m) (he m)) hacc _ _ hL hH ?_
  have hfr := frozen_hessian I J hn hNdim hf hσ_sq hν_sm hν_nor hν_unit hb (Z x) x (e m) (hG x)
  let L := fderiv ℝ G (Y x, Z x)
  let T := fderiv ℝ (fderiv ℝ G) (Y x, Z x)
  let u := mfderiv I J f x (e m)
  let H := ambientHessian J gN (fun y => G (b y, Z x)) (f x) u u
  change T (V m,0) (V m,0) + L (coordDD I Y x (e m),0) =
    H - σ * h.toFun x (e m) (e m) * L (Z x,0) at hfr
  rw [hval] at hfr
  have ha := hamb x u
  rw [show gN (f x) u u = 1 from unit_tangent I J hf x (e m) (he m), mul_one] at ha
  change 0 ≤ H + τ_N * (f_M x)⁻¹ at ha
  have hz0 : ‖(Z x,(0 : Coord d))‖ ≤ B := by simpa [Prod.norm_def] using hZB
  have hhL : |L (Z x,0)| ≤ B * B := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul hL hz0 (norm_nonneg _) hB)
  have heL : σ * lam m * L (Z x,0) ≤ lam m * (B * B) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, habs, one_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hhL hl
  change -(lam m * (B * B)) ≤ T (V m,0) (V m,0) + L (coordDD I Y x (e m),0) + τ_N * (f_M x)⁻¹
  linarith only [hfr,ha,heL]

end
end CrtViscosity.Spaceform
