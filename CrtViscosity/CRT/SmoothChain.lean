import CrtViscosity.CRT.SmoothOperator

/-!
# Differentiating the equation twice along a curve

The two mixed terms agree by symmetry of the second Fréchet derivative.
This gives the factor 2 in the estimate on p. 17.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

namespace SmoothPointwiseCurvatureFn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma second_along_curve {G : V → ℝ} {a b : ℝ → V} {c : V}
    (hG : ContDiffAt ℝ 2 G (a 0))
    (ha : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt a (b s) s)
    (hb : HasDerivAt b c 0) :
    deriv (deriv (fun s => G (a s))) 0 =
      fderiv ℝ (fderiv ℝ G) (a 0) (b 0) (b 0) + fderiv ℝ G (a 0) c := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (a 0) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdG : ∀ᶠ y in 𝓝 (a 0), DifferentiableAt ℝ G y :=
    (hG.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have heq : deriv (fun s => G (a s)) =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ G (a s) (b s) := by
    filter_upwards [ha, ha.self_of_nhds.continuousAt.tendsto.eventually hdG] with s hs hGs
    exact (hGs.hasFDerivAt.comp_hasDerivAt s hs).deriv
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 ha.self_of_nhds
  exact ((h.clm_apply hb).congr_of_eventuallyEq heq).deriv

private lemma first_partial {G : V × ℝ → ℝ} {A : V} {t : ℝ}
    (hG : DifferentiableAt ℝ G (A,t)) (H : V) :
    fderiv ℝ (fun B => G (B,t)) A H = fderiv ℝ G (A,t) (H,0) := by
  have h := hG.hasFDerivAt.comp A
    ((hasFDerivAt_id (𝕜 := ℝ) A).prodMk (hasFDerivAt_const t A))
  exact congrArg (fun L : V →L[ℝ] ℝ => L H) h.fderiv

private lemma second_partial {G : V × ℝ → ℝ} {A : V}
    (hG : ContDiffAt ℝ 2 G (A,0)) (H : V) :
    fderiv ℝ (fderiv ℝ (fun B => G (B,0))) A H H =
      fderiv ℝ (fderiv ℝ G) (A,0) (H,0) (H,0) := by
  have hG₀ : ContDiffAt ℝ 2 (fun B => G (B,0)) A :=
    hG.comp A (f := fun B => (B,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hd₀ := (hG₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := hd₀.hasFDerivAt.clm_apply (hasFDerivAt_const H A)
  have h₂ := (hd.hasFDerivAt.comp A
    ((hasFDerivAt_id (𝕜 := ℝ) A).prodMk (hasFDerivAt_const (0 : ℝ) A))).clm_apply
      (hasFDerivAt_const (H,(0 : ℝ)) A)
  have hcont : ContinuousAt (fun B : V => (B,(0 : ℝ))) A :=
    continuousAt_id.prodMk continuousAt_const
  have heq : (fun B => fderiv ℝ (fun Z => G (Z,0)) B H) =ᶠ[𝓝 A]
      fun B => fderiv ℝ G (B,0) (H,0) := by
    filter_upwards [hcont.tendsto.eventually (hG.eventually (by norm_num))] with B hB
    exact first_partial (hB.differentiableAt (by norm_num)) H
  have Hder := h₁.unique (h₂.congr_of_eventuallyEq heq)
  simpa using congrArg (fun L : V →L[ℝ] ℝ => L H) Hder

private lemma mixed_partial {G : V × ℝ → ℝ} {A : V}
    (hG : ContDiffAt ℝ 2 G (A,0)) (H : V) :
    deriv (fun s => fderiv ℝ (fun B => G (B,s)) A H) 0 =
      fderiv ℝ (fderiv ℝ G) (A,0) (0,1) (H,0) := by
  have hd := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasDerivAt (fun s : ℝ => (A,s)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) A).prodMk (hasDerivAt_id (0 : ℝ))
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply
    (hasDerivAt_const (0 : ℝ) (H,(0 : ℝ)))
  have heq : (fun s => fderiv ℝ (fun B => G (B,s)) A H) =ᶠ[𝓝 0]
      fun s => fderiv ℝ G (A,s) (H,0) := by
    filter_upwards [hc.continuousAt.tendsto.eventually (hG.eventually (by norm_num))] with s hs
    exact first_partial (hs.differentiableAt (by norm_num)) H
  simpa using (h.congr_of_eventuallyEq heq).deriv

/-- The second derivative of an equation with an explicit spatial variable. -/
theorem second_of_eq_zero {G : V × ℝ → ℝ} {a b : ℝ → V} {c : V}
    (hG : ContDiffAt ℝ 2 G (a 0,0))
    (ha : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt a (b s) s)
    (hb : HasDerivAt b c 0)
    (heq : (fun s => G (a s,s)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0) :
    fderiv ℝ (fderiv ℝ (fun B => G (B,0))) (a 0) (b 0) (b 0) +
    2 * deriv (fun s => fderiv ℝ (fun B => G (B,s)) (a 0) (b 0)) 0 +
    fderiv ℝ (fun B => G (B,0)) (a 0) c +
    deriv (deriv (fun s => G (a 0,s))) 0 = 0 := by
  have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => (a t,t)) (b s,1) s :=
    ha.mono fun s hs => hs.prodMk (hasDerivAt_id s)
  have h₂ : HasDerivAt (fun t => (b t,(1 : ℝ))) (c,0) 0 :=
    hb.prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have htotal := second_along_curve (G := G) (a := fun t => (a t,t)) (b := fun t => (b t,1)) hG h₁ h₂
  have hzero : deriv (deriv (fun s => G (a s,s))) 0 = 0 := by
    have hev : deriv (fun s => G (a s,s)) =ᶠ[𝓝 (0 : ℝ)] deriv (fun _ : ℝ => (0 : ℝ)) :=
      heq.eventuallyEq_nhds.mono fun _ h => h.deriv_eq
    rw [hev.deriv_eq]
    simp
  rw [hzero] at htotal
  have ht₁ : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => (a 0,t)) ((0 : V),1) s :=
    Eventually.of_forall fun s => (hasDerivAt_const s (a 0)).prodMk (hasDerivAt_id s)
  have ht₂ : HasDerivAt (fun _ : ℝ => ((0 : V),(1 : ℝ))) 0 0 := hasDerivAt_const _ _
  have ht := second_along_curve (G := G) (b := fun _ => (0,1)) hG ht₁ ht₂
  rw [second_partial hG, mixed_partial hG,
    first_partial (hG.differentiableAt (by norm_num)), ht]
  have hsplit : (b 0,(1 : ℝ)) = (b 0,(0 : ℝ)) + ((0 : V),(1 : ℝ)) := by simp
  have hsym := (hG.isSymmSndFDerivAt (by simp)).eq (b 0,0) (0,1)
  simp only [map_zero, add_zero]
  have hplus (D E : V × ℝ →L[ℝ] ℝ) (u : V × ℝ) : (D + E) u = D u + E u := rfl
  simp only [hsplit, map_add, hplus, hsym] at htotal
  linarith only [htotal]

end SmoothPointwiseCurvatureFn

end CrtViscosity
