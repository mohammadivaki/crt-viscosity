import CrtViscosity.Applications.SpaceformHeight
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Linear heights on quadrics

Let B be a nondegenerate symmetric form on a vector space E. For an isometric
immersion b of codimension one with B(b,b) = τ, τ² = 1, the restriction of any
linear function L satisfies Hess (L ∘ b) = -τ (L ∘ b) g. This treats the spherical,
hyperbolic and de Sitter cases with the same sign convention.
-/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CrtViscosity.Spaceform

noncomputable section

variable {EN HN N E : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] (J : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ EN] [IsManifold J ∞ N] in
private theorem d_pair (B : E →L[ℝ] E →L[ℝ] ℝ)
    {p q : N → E} {x : N} (hp : MDifferentiableAt J 𝓘(ℝ, E) p x)
    (hq : MDifferentiableAt J 𝓘(ℝ, E) q x) (u : TangentSpace J x) :
    mvfderiv J (fun y ↦ B (p y) (q y)) x u =
      B (mvfderiv J p x u) (q x) + B (p x) (mvfderiv J q x u) := by
  have hB : MDifferentiableAt J 𝓘(ℝ, E →L[ℝ] ℝ) (B ∘ p) x :=
    B.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _ |>.comp x hp
  exact (TauCeti.mvfderiv_clm_apply hB hq u).trans
    (congrArg (fun z : E →L[ℝ] ℝ ↦ z (q x) + _) (B.mvfderiv_comp_apply hp u))

omit [FiniteDimensional ℝ EN] in
private theorem mdiff_d_immersion (b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯)
    {V : Π y : N, TangentSpace J y} {x : N} (hV : MDiffAt (T% V) x) :
    MDifferentiableAt J 𝓘(ℝ, E) (fun y ↦ mvfderiv J b y (V y)) x := by
  have h := mdifferentiableAt_pushforwardVec b hV
  rw [mdifferentiableAt_section_iff] at h
  simp only [FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply,
    trivializationAt_model_space_apply] at h
  exact h

/-- The Hessian of a vector valued function. -/
private def vectorHessian (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
    (b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯) (x : N) (u v : TangentSpace J x) : E :=
  let V := FiberBundle.extend EN v
  mvfderiv J (fun y ↦ mvfderiv J b y (V y)) x u -
    mvfderiv J b x (gN.leviCivitaConnection V x u)

private theorem linear_vectorHessian (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
    (b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯) (L : E →L[ℝ] ℝ) (x : N) (u v : TangentSpace J x) :
    ambientHessian J gN (L ∘ b) x u v = L (vectorHessian J gN b x u v) := by
  let V := FiberBundle.extend EN v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend J EN v
  have hL : ContMDiff J 𝓘(ℝ) ∞ (L ∘ b) := L.contDiff.contMDiff.comp b.contMDiff
  have hhess := gN.metricHessian_apply_eq_mvfderiv_sub ((hL x).of_le (by simp))
    (FiberBundle.extend EN u) V hV
  have hVx : V x = v := extend_apply_self _ _
  rw [hVx, extend_apply_self] at hhess
  have hdiff : (fun y ↦ mvfderiv J (L ∘ b) y (V y)) =
      L ∘ (fun y ↦ mvfderiv J b y (V y)) :=
    funext fun y ↦ L.mvfderiv_comp_apply (b.contMDiff.mdifferentiable (by simp) y) (V y)
  rw [hdiff, L.mvfderiv_comp_apply (mdiff_d_immersion J b hV),
    L.mvfderiv_comp_apply (b.contMDiff.mdifferentiable (by simp) x)] at hhess
  rw [vectorHessian, map_sub]
  exact hhess

/-- Differentiating the isometry equation shows that the vector Hessian is normal. -/
private theorem vectorHessian_normal
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    (x : N) (u v w : TangentSpace J x) :
    B (vectorHessian J gN b x u v) (mvfderiv J b x w) = 0 := by
  let Q := vectorHessian J gN b x
  let D := mvfderiv J b x
  have hsymm (a c : TangentSpace J x) : Q a c = Q c a := by
    refine sub_eq_zero.mp (hd.1 _ (fun z ↦ ?_))
    change B (Q a c - Q c a) z = 0
    rw [show B (Q a c - Q c a) z = B z (Q a c - Q c a) from hs.eq _ _, map_sub]
    change B z (vectorHessian J gN b x a c) - B z (vectorHessian J gN b x c a) = 0
    rw [← linear_vectorHessian, ← linear_vectorHessian]
    have hL : ContMDiff J 𝓘(ℝ) ∞ (B z ∘ b) := (B z).contDiff.contMDiff.comp b.contMDiff
    exact sub_eq_zero.mpr (gN.metricHessian_symm ((hL x).of_le (by simp)) a c)
  have hskew (a c d : TangentSpace J x) :
      B (Q a c) (D d) + B (Q a d) (D c) = 0 := by
    let V := FiberBundle.extend EN c
    let W := FiberBundle.extend EN d
    have hV : MDiffAt (T% V) x := mdifferentiableAt_extend J EN c
    have hW : MDiffAt (T% W) x := mdifferentiableAt_extend J EN d
    have hv : V x = c := extend_apply_self _ _
    have hw : W x = d := extend_apply_self _ _
    have hp := d_pair J B (mdiff_d_immersion J b hV) (mdiff_d_immersion J b hW) a
    have heq : (fun y ↦ B (mvfderiv J b y (V y)) (mvfderiv J b y (W y))) =
        fun y ↦ gN y (V y) (W y) := funext fun y ↦ hg y (V y) (W y)
    rw [heq, gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hV hW a, hv, hw] at hp
    have hiso (p q : TangentSpace J x) : gN x p q = B (D p) (D q) := (hg x p q).symm
    rw [hiso, hiso] at hp
    have sym (y z : E) : B y z = B z y := hs.eq _ _
    rw [sym _ (D d), sym _ (D c)]
    dsimp only [Q, vectorHessian, D, V, W]
    rw [map_sub, map_sub, sym (mvfderiv J b x d), sym (mvfderiv J b x d)]
    dsimp only [D, V, W] at hp
    linarith only [hp]
  change B (Q u v) (D w) = 0
  have h1 := hskew u v w
  have h2 := hskew w u v
  have h3 := hskew v w u
  rw [hsymm w u, hsymm w v] at h2
  rw [hsymm v u] at h3
  linarith only [h1, h2, h3]

omit [FiniteDimensional ℝ EN] [IsManifold J ∞ N] in
/-- The position vector is normal to the quadric. -/
theorem quadric_orthogonal
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : B.toBilinForm.IsSymm)
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯} {τ : ℝ} (hquad : ∀ x : N, B (b x) (b x) = τ)
    (x : N) (u : TangentSpace J x) :
    B (b x) (mvfderiv J b x u) = 0 := by
  have hb := b.contMDiff.mdifferentiable (by simp) x
  have h := d_pair J B hb hb u
  have hfun : (fun y ↦ B (b y) (b y)) = fun _ ↦ τ := funext hquad
  have sym (y z : E) : B y z = B z y := hs.eq _ _
  rw [hfun, mvfderiv_const, show (0 : TangentSpace J x →L[ℝ] ℝ) u = 0 from rfl, sym _ (b x)] at h
  linarith only [h]

private theorem vectorHessian_radial
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    {τ : ℝ} (hquad : ∀ x : N, B (b x) (b x) = τ) (x : N) (u v : TangentSpace J x) :
    B (b x) (vectorHessian J gN b x u v) = -gN x u v := by
  let V := FiberBundle.extend EN v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend J EN v
  have hv : V x = v := extend_apply_self _ _
  have hp := d_pair J B (b.contMDiff.mdifferentiable (by simp) x) (mdiff_d_immersion J b hV) u
  have heq : (fun y ↦ B (b y) (mvfderiv J b y (V y))) =
      fun _ ↦ 0 := funext fun y ↦ quadric_orthogonal J hs hquad y (V y)
  have hiso : B (mvfderiv J b x u) (mvfderiv J b x v) = gN x u v := hg x u v
  rw [heq, mvfderiv_const, show (0 : TangentSpace J x →L[ℝ] ℝ) u = 0 from rfl, hv, hiso] at hp
  change B (b x) (mvfderiv J (fun y ↦ mvfderiv J b y (V y)) x u -
    mvfderiv J b x (gN.leviCivitaConnection V x u)) = _
  rw [map_sub, quadric_orthogonal J hs hquad, sub_zero]
  linarith only [hp]

variable [FiniteDimensional ℝ E]

/-- Every ambient vector decomposes as the sum of a tangent vector and a multiple
of the position vector. -/
theorem quadric_decompose
    (hdim : Module.finrank ℝ E = Module.finrank ℝ EN + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    {τ : ℝ} (hτ : τ ^ 2 = 1) (hquad : ∀ x : N, B (b x) (b x) = τ)
    (x : N) (z : E) :
    ∃ (u : TangentSpace J x) (c : ℝ), mvfderiv J b x u + c • b x = z := by
  let D := (mvfderiv J b x).toLinearMap
  let F : TangentSpace J x × ℝ →ₗ[ℝ] E :=
    D.coprod (LinearMap.toSpanSingleton ℝ E (b x))
  have hτ' : τ ≠ 0 := by
    intro he
    rw [he] at hτ
    norm_num at hτ
  have hinj : Injective F := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, c⟩ hvc
    change mvfderiv J b x v + c • b x = 0 at hvc
    have hc := congrArg (B (b x)) hvc
    rw [map_add, quadric_orthogonal J hs hquad, map_smul, smul_eq_mul, hquad, map_zero,
      zero_add] at hc
    have hc0 := (mul_eq_zero.mp hc).resolve_right hτ'
    rw [hc0, zero_smul, add_zero] at hvc
    have hinjD : Injective (mvfderiv J b x) := hg.injective_mfderiv x
    have hv0 : v = 0 := hinjD (hvc.trans (map_zero (mvfderiv J b x)).symm)
    rw [hv0, hc0]
    exact Submodule.zero_mem _
  have hdim' : Module.finrank ℝ (TangentSpace J x × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, TauCeti.finrank_tangentSpace, hdim]
  obtain ⟨⟨u, c⟩, huc⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hinj z
  exact ⟨u, c, huc⟩

/-- Linear heights on a unit quadric. -/
theorem ambientHessian_quadric_linear
    (hdim : Module.finrank ℝ E = Module.finrank ℝ EN + 1)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    {τ : ℝ} (hτ : τ ^ 2 = 1) (hquad : ∀ x : N, B (b x) (b x) = τ)
    (L : E →L[ℝ] ℝ) (x : N) (u v : TangentSpace J x) :
    ambientHessian J gN (L ∘ b) x u v = (-τ * L (b x)) * gN x u v := by
  let Q := vectorHessian J gN b x u v
  obtain ⟨w, c, hwc⟩ := quadric_decompose J hdim hg hτ hquad x Q
  have hw : w = 0 := by
    refine (gN.nondegenerate x).1 _ fun z ↦ ?_
    have h := vectorHessian_normal J hg x u v z
    change B Q (mvfderiv J b x z) = 0 at h
    have hsym (p q : E) : B p q = B q p := hs.eq _ _
    rw [← hwc, hsym, map_add, map_smul, hsym _ (b x), quadric_orthogonal J hs hquad,
      smul_zero, add_zero, hsym] at h
    change gN x w z = 0
    exact (hg x w z).symm.trans h
  rw [hw, map_zero, zero_add] at hwc
  have hc : c = -τ * gN x u v := by
    have h := vectorHessian_radial J hg hquad x u v
    change B (b x) Q = -gN x u v at h
    rw [← hwc, map_smul, smul_eq_mul, hquad] at h
    linear_combination τ * h - c * hτ
  rw [linear_vectorHessian]
  change L Q = _
  rw [← hwc, hc, map_smul, smul_eq_mul]
  ring

/-- Linear heights in the flat model. -/
theorem ambientHessian_flat_linear
    (hdim : Module.finrank ℝ E = Module.finrank ℝ EN)
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {hs : B.toBilinForm.IsSymm} {hd : B.toBilinForm.Nondegenerate}
    {b : C^∞⟮J, N; 𝓘(ℝ, E), E⟯}
    (hg : IsPseudoIsometricImmersion gN (ContMDiffNondegenerateMetric.const B hs hd) b)
    (L : E →L[ℝ] ℝ) (x : N) (u v : TangentSpace J x) :
    ambientHessian J gN (L ∘ b) x u v = 0 := by
  have hdim' : Module.finrank ℝ (TangentSpace J x) = Module.finrank ℝ E := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hinj : Injective (mvfderiv J b x).toLinearMap := hg.injective_mfderiv x
  have h0 : vectorHessian J gN b x u v = 0 := by
    refine hd.1 _ (fun z ↦ ?_)
    obtain ⟨w, rfl⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hinj z
    exact vectorHessian_normal J hg x u v w
  rw [linear_vectorHessian, h0, map_zero]

end

end CrtViscosity.Spaceform
