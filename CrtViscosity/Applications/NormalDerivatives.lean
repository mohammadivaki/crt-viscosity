import CrtViscosity.Applications.HypersurfaceApps

/-! Principal derivatives of the normal coordinates in the proof of Theorem 2.5. -/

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

/-- Diagonal entry of the second fundamental form in the rotated basis. -/
theorem principal_value {n : ℕ} (hn : finrank ℝ EM = n) (h : SmoothBilinSection I M)
    (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hQ : Qᵀ * Q = 1) (hdiag : rotMat Q ((h.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam)
    (m : Fin n) :
    let e := rotateBasis (tangentBasisAt I hn x) Q hQ
    h.toFun x (e m) (e m) = lam m := by
  let hT := h.toSmoothSymTensor I hn
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  have hh_vQ : ∀ a b : Fin n, h.toFun x (vQ a) (vQ b) = if a = b then lam a else 0 := fun a b => by
    have h1 : h.toFun x (vQ a) (vQ b) = rotMat Q (hT.val x) a b := by
      simp only [vQ, rotateBasis_apply, rotMat_apply, hT, SmoothBilinSection.toSmoothSymTensor,
        Matrix.of_apply]
      exact hs_bilin_sum_sum (h.toFun x) (fun p => Q p a) (fun q => Q q b)
        (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
    rw [h1, hdiag, Matrix.diagonal_apply]
  simpa only [ite_true] using hh_vQ m m

/-- Differentiating a normal coordinate twice along a principal direction.
The Codazzi equation changes the derivative of the shape operator into ∇hₘₘ. -/
theorem normal_principal {n : ℕ} (hn : finrank ℝ EM = n)
    (h : SmoothBilinSection I M) (hcod : IsLeviCivitaCodazzi I h)
    {u z : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (hd : ∀ (x : M) (v : TangentSpace I x), mvfderiv I z x v = h.toFun x v (mgradient I u x))
    (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hQ : Qᵀ * Q = 1) (hdiag : rotMat Q ((h.toSmoothSymTensor I hn).val x) = Matrix.diagonal lam)
    (m : Fin n) :
    let e := rotateBasis (tangentBasisAt I hn x) Q hQ
    mvfderiv I z x (e m) = lam m * mvfderiv I u x (e m) ∧
    hessian I z x (e m) (e m) =
      (∑ k : Fin n, rotTensor3 Q ((h.toSmoothSymTensor I hn).deriv1 x) m m k *
        mvfderiv I u x (e k)) + lam m * hessian I u x (e m) (e m) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (m := 2) (by simp)
  have : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let covM := leviCivitaConnection I M
  let hT := h.toSmoothSymTensor I hn
  let vQ := rotateBasis (tangentBasisAt I hn x) Q hQ
  have heig (w : TangentSpace I x) : h.toFun x (vQ m) w = lam m * ⟪w, vQ m⟫_ℝ := by
    rw [real_inner_comm, ← vQ.sum_repr' w, map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_smul_right]
    have hh_mj : h.toFun x (vQ m) (vQ j) = if m = j then lam m else 0 := by
      have h1 : h.toFun x (vQ m) (vQ j) = rotMat Q (hT.val x) m j := by
        dsimp only [vQ, hT, SmoothBilinSection.toSmoothSymTensor]
        rw [rotateBasis_apply, rotateBasis_apply, rotMat_apply]
        simpa only [Matrix.of_apply] using
          hs_bilin_sum_sum (h.toFun x) (fun p => Q p m) (fun q => Q q j)
            (fun p => tangentBasisAt I hn x p) (fun q => tangentBasisAt I hn x q)
      rw [h1, hdiag, Matrix.diagonal_apply]
    have hvv : ⟪vQ m, vQ j⟫_ℝ = if m = j then 1 else 0 :=
      orthonormal_iff_ite.mp vQ.orthonormal m j
    rw [hh_mj, hvv]
    split <;> ring
  refine ⟨?_, ?_⟩
  · rw [hd, heig, inner_mgradient]
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I EM ∞ (vQ m)
  have hY_md : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hG_md : MDiffAt (T% (mgradient I z)) x :=
    mdifferentiableAt_mgradient ((hz x).of_le (by simp))
  have hU_md : MDiffAt (T% (mgradient I u)) x :=
    mdifferentiableAt_mgradient ((hu x).of_le (by simp))
  have hhess : hessian I z x (vQ m) (Y x) =
      mvfderiv I (fun y => ⟪mgradient I z y, Y y⟫_ℝ) x (vQ m) -
        ⟪mgradient I z x, covM Y x (vQ m)⟫_ℝ := by
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend EM (vQ m)) hG_md hY_md
    simp only [FiberBundle.extend_apply_self] at hmc
    rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
    linarith
  have hfun : (fun y => ⟪mgradient I z y, Y y⟫_ℝ) =
      fun y => h.toFun y (Y y) (mgradient I u y) := funext fun y => by
    rw [inner_mgradient, hd]
  have hh_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ h.toFun y (σ y) (τ y)) x :=
      fun σ τ hσ hτ => (h.smooth.mdifferentiable (by simp) x).clm_bundle_apply₂_trivial hσ hτ
  have hdb := covM.derivBilinearTensor_apply hh_md hY_md hU_md (vQ m)
  rw [hYx] at hdb
  rw [hYx, hfun, inner_mgradient, hd] at hhess
  have hrot (k : Fin n) : covM.derivBilinearTensor h.toFun x (vQ m) (vQ m) (vQ k) =
      rotTensor3 Q (hT.deriv1 x) m m k := by
    simp only [vQ, rotateBasis_apply, rotTensor3, hT, SmoothBilinSection.toSmoothSymTensor]
    have hlin3 : ∀ (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (c₁ c₂ c₃ : Fin n → ℝ) (e : Fin n → TangentSpace I x),
        T (∑ p, c₁ p • e p) (∑ q, c₂ q • e q) (∑ r, c₃ r • e r) =
          ∑ p, ∑ q, ∑ r, c₁ p * c₂ q * c₃ r * T (e p) (e q) (e r) := by
      intro T c₁ c₂ c₃ e
      have h1 : T (∑ p, c₁ p • e p) = ∑ p, c₁ p • T (e p) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun p _ => map_smul T _ _
      rw [h1, hs_clm_sum_apply, hs_clm_sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hs_clm_smul_apply, hs_clm_smul_apply, smul_eq_mul, hs_bilin_sum_sum (T (e p)) c₂ c₃ e e,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    exact hlin3 (covM.derivBilinearTensor h.toFun x) (fun p => Q p m) (fun q => Q q m)
      (fun r => Q r k) (fun p => tangentBasisAt I hn x p)
  have hexp : covM.derivBilinearTensor h.toFun x (vQ m) (mgradient I u x) (vQ m) =
      ∑ k : Fin n, rotTensor3 Q (hT.deriv1 x) m m k * mvfderiv I u x (vQ k) := by
    rw [hcod x (vQ m) (mgradient I u x) (vQ m), ← vQ.sum_repr' (mgradient I u x), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, hrot]
    rw [real_inner_comm, inner_mgradient, mul_comm]
  rw [hexp, heig (covM (mgradient I u) x (vQ m))] at hdb
  change hessian I z x (vQ m) (vQ m) = _ + lam m * hessian I u x (vQ m) (vQ m)
  rw [hhess, I.hessian_eq_inner_leviCivitaConnection_mgradient]
  linarith

end
end CrtViscosity.Spaceform
