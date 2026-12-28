import CrtViscosity.Applications.SpaceformEstimate

/-!
# Theorem 2.5 in Euclidean space

In addition to the linear coordinates we use the height `y ↦ ‖y‖² / 2`,
whose normal derivative is the support function. Freezing the normal
derivatives of all these heights keeps both the support function and the
unit normal fixed in the ambient Hessian.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity

noncomputable section

open Spaceform

variable {n : ℕ}

private abbrev FlatSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The ambient Hessian for the Euclidean metric is the second Fréchet derivative. -/
theorem euclidean_ambientHessian_eq_fderiv
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hg : ContDiffAt ℝ 2 g y) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ambientHessian 𝓘(ℝ, _) (euclideanAmbientMetric n) g y u v =
      fderiv ℝ (fderiv ℝ g) y u v := by
  let J := 𝓘(ℝ, FlatSpace n)
  let W : Π z : FlatSpace n, TangentSpace J z := fun _ => v
  have hW : MDifferentiableAt J J.tangent (T% W) y :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v)
  have hconn : (euclideanAmbientMetric n).leviCivitaConnection W y u = 0 := by
    erw [euclideanAmbientMetric_leviCivitaConnection_eq n hW u]
    change fderiv ℝ (fun _ : FlatSpace n => v) y u = 0
    rw [(hasFDerivAt_const v y).fderiv]
    rfl
  have hh := (euclideanAmbientMetric n).metricHessian_apply_eq_mvfderiv_sub
    hg.contMDiffAt (fun _ => u) W hW
  rw [hconn, map_zero, sub_zero] at hh
  refine hh.trans ?_
  simp only [W, mvfderiv_eq_fderiv]
  let L : (FlatSpace n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd := L.hasFDerivAt.comp y
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ (L ∘ fderiv ℝ g) y u = _
  rw [hd.fderiv]
  rfl

private def halfSq (y : FlatSpace n) : ℝ := (1 / 2 : ℝ) * ‖y‖ ^ 2

private lemma halfSq_smooth : ContDiff ℝ ∞ (halfSq (n := n)) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma halfSq_diff (y : FlatSpace n) :
    fderiv ℝ halfSq y = innerSL ℝ y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1/2 : ℝ)
  rw [show fderiv ℝ halfSq y = _ from h.fderiv]
  ext u
  simp [two_smul]
  ring

private def euclideanHeights (y : FlatSpace n) : Coord (n + 2) :=
  Fin.cons (halfSq y) (fun i : Fin (n + 1) => y i)

private def euclideanWeights (n : ℕ) : Coord (n + 2) :=
  Fin.cons 1 (fun _ : Fin (n + 1) => 0)

private lemma euclideanHeights_smooth : ContDiff ℝ ∞ (euclideanHeights (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact halfSq_smooth
  | succ k => exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

private lemma euclideanHeights_hessian (i : Fin (n + 2)) (y u v : FlatSpace n) :
    ambientHessian 𝓘(ℝ, _) (euclideanAmbientMetric n) (fun t => euclideanHeights t i) y u v =
      euclideanWeights n i * (euclideanAmbientMetric n) y u v := by
  have h : ContDiffAt ℝ 2 (fun t : FlatSpace n => euclideanHeights t i) y :=
    ((contDiff_pi.mp euclideanHeights_smooth i).contDiffAt).of_le (by simp)
  rw [euclidean_ambientHessian_eq_fderiv h]
  cases i using Fin.cases with
  | zero =>
    change fderiv ℝ (fderiv ℝ halfSq) y u v = 1 * ⟪u,v⟫_ℝ
    rw [show fderiv ℝ halfSq = (innerSL ℝ (E := FlatSpace n)) from funext halfSq_diff,
      ContinuousLinearMap.fderiv, one_mul]
    rfl
  | succ k =>
    let L : FlatSpace n →L[ℝ] ℝ := EuclideanSpace.proj k
    change fderiv ℝ (fderiv ℝ L) y u v = 0 * ⟪u,v⟫_ℝ
    rw [show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      fderiv_const_apply, zero_mul]
    rfl

private def readVector (t : Coord (n + 2)) : FlatSpace n :=
  WithLp.toLp 2 (fun i => t i.succ)

private lemma readVector_smooth : ContDiff ℝ ∞ (readVector (n := n)) := by
  have ht : ContDiff ℝ ∞ (fun t : Coord (n + 2) => fun i : Fin (n + 1) => t i.succ) :=
    contDiff_pi.mpr fun i => (ContinuousLinearMap.proj i.succ : Coord (n + 2) →L[ℝ] ℝ).contDiff
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.contDiff.comp ht

private lemma readVector_heights (y : FlatSpace n) : readVector (euclideanHeights y) = y := by
  ext i
  rfl

private def readArguments (p : Coord (n + 2) × Coord (n + 2)) : FlatSpace n × ℝ × FlatSpace n :=
  (readVector p.1, p.2 0, readVector p.2)

private lemma readArguments_smooth : ContDiff ℝ ∞ (readArguments (n := n)) :=
  (readVector_smooth.comp contDiff_fst).prodMk
    (((ContinuousLinearMap.proj 0 : Coord (n + 2) →L[ℝ] ℝ).contDiff.comp contDiff_snd).prodMk
      (readVector_smooth.comp contDiff_snd))

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [InnerProductSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [FiniteDimensional ℝ EM] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
private lemma readArguments_normal
    (f : C^∞⟮I, M; 𝓘(ℝ, FlatSpace n), FlatSpace n⟯)
    (ν : M → FlatSpace n) (x : M) (y : FlatSpace n) :
    readArguments (euclideanHeights y, normalCoords I 𝓘(ℝ, FlatSpace n) f
      (fun p => ν p) euclideanHeights x) = (y, ⟪f x, ν x⟫_ℝ, ν x) := by
  refine Prod.ext (readVector_heights y) (Prod.ext ?_ ?_)
  · change mvfderiv 𝓘(ℝ, FlatSpace n) halfSq (f x) (ν x) = _
    rw [mvfderiv_eq_fderiv, halfSq_diff]
    rfl
  · ext i
    let L : FlatSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
    change mvfderiv 𝓘(ℝ, FlatSpace n) L (f x) (ν x) = ν x i
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl

set_option maxHeartbeats 800000 in
/-- Theorem 2.5 in Euclidean space. We evaluate the ambient Hessian at `f x`
with `s = ⟪f x, ν x⟫` and `ν x` held fixed. -/
theorem theorem_2_5_euclidean_ambient [ConnectedSpace M] {n : ℕ}
    (hn : Module.finrank ℝ EM = n)
    {f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯}
    (hf : IsPseudoIsometricImmersion (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (euclideanAmbientMetric n) f)
    {ν : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ν)
    (hν_nor : ∀ (x : M) (v : TangentSpace I x), ⟪ν x, mfderiv I 𝓘(ℝ, _) f x v⟫_ℝ = 0)
    (hν_unit : ∀ x : M, ⟪ν x, ν x⟫_ℝ = 1)
    {Γ : CurvatureCone n} (Ψ : SmoothHomogeneousCurvatureFn n Γ)
    (hpsd : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun x v v)
    (hadm : ∀ x : M,
      sortedEig (((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val_symm x) ∈
        Γ.carrier)
    (F_amb : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF_sm : ∀ x : M, ContDiffAt ℝ ∞ F_amb (f x, ⟪f x, ν x⟫_ℝ, ν x))
    (hF_pos : ∀ x : M, 0 < F_amb (f x, ⟪f x, ν x⟫_ℝ, ν x))
    (hF_hess : ∀ (x : M) (u : EuclideanSpace ℝ (Fin (n + 1))),
      0 ≤ fderiv ℝ (fderiv ℝ (fun y => (F_amb (y, ⟪f x, ν x⟫_ℝ, ν x))⁻¹)) (f x) u u)
    (hpde : ∀ x : M,
      Ψ.val (((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toSmoothSymTensor I hn).val x) =
        F_amb (f x, ⟪f x, ν x⟫_ℝ, ν x)) :
    ∀ x y : M,
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun x).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker ((scalarSFFSection I 𝓘(ℝ, _) hf
        (contMDiff_pullback_section_of_euclidean I f hν_sm)).toFun y).toLinearMap) := by
  let J := 𝓘(ℝ, FlatSpace n)
  let V : Π x : M, ((f : M → FlatSpace n) *ᵖ (TangentSpace J)) x := fun x => ν x
  let Z := normalCoords I J f V euclideanHeights
  let F := F_amb ∘ readArguments
  have hargs : ∀ (x : M) (y : FlatSpace n),
      readArguments (euclideanHeights y, Z x) = (y, ⟪f x, ν x⟫_ℝ, ν x) :=
    readArguments_normal I f ν
  have hF : ∀ (x : M) (y : FlatSpace n),
      F (euclideanHeights y, Z x) = F_amb (y, ⟪f x, ν x⟫_ℝ, ν x) :=
    fun x y => congrArg F_amb (hargs x y)
  refine constant_rank_of_heights I J hn finrank_euclideanSpace_fin hf
    (σ := 1) (τ_N := 0) (ν := V) (by norm_num)
    (fun y a b c => by erw [zero_smul, euclideanAmbientMetric_curvatureTensor_eq_zero])
    (contMDiff_pullback_section_of_euclidean I f hν_sm) hν_nor hν_unit Ψ hpsd hadm
    (b := euclideanHeights) (ρ := fun _ => euclideanWeights n)
    euclideanHeights_smooth.contMDiff continuous_const euclideanHeights_hessian F ?_ ?_ ?_ ?_
  · intro x
    have hg : ContDiffAt ℝ ∞ F_amb (readArguments (euclideanHeights (f x), Z x)) := by
      rw [hargs]
      exact hF_sm x
    exact hg.comp _ readArguments_smooth.contDiffAt
  · intro x
    exact (hF_pos x).trans_eq (hF x (f x)).symm
  · intro x
    exact (hpde x).trans (hF x (f x)).symm
  · intro x u
    let j : FlatSpace n → FlatSpace n × ℝ × FlatSpace n := fun y => (y, ⟪f x, ν x⟫_ℝ, ν x)
    have hj : ContDiffAt ℝ ∞ j (f x) := contDiffAt_id.prodMk contDiffAt_const
    have hg : ContDiffAt ℝ 2 (fun y => (F_amb (y, ⟪f x, ν x⟫_ℝ, ν x))⁻¹) (f x) :=
      (((hF_sm x).comp (f := j) (f x) hj).inv (hF_pos x).ne').of_le (by simp)
    have heq : (fun y => (F (euclideanHeights y, Z x))⁻¹) =
        (fun y => (F_amb (y, ⟪f x, ν x⟫_ℝ, ν x))⁻¹) :=
      funext fun y => congrArg Inv.inv (hF x y)
    erw [zero_mul, zero_mul, add_zero, heq, euclidean_ambientHessian_eq_fderiv hg]
    exact hF_hess x u

end

end CrtViscosity
