import CrtViscosity.CRT.SmoothMixed
import CrtViscosity.CRT.SmoothChain

/-!
# The second covariant derivative of the equation

We take the components of the tensor in a parallel orthonormal frame
along the geodesic. The spatial derivatives of the operator hold these
components fixed.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace CrtViscosity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} (hn : Module.finrank ℝ E = n) {Γ : CurvatureCone n}

private theorem smooth_along_geodesic (F : SmoothPointwiseCurvatureFn I M n Γ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (had : sortedEig hA ∈ Γ.carrier)
    (x : M) (v : TangentSpace I x) :
    ContDiffAt ℝ 2 (fun z : Matrix (Fin n) (Fin n) ℝ × ℝ =>
      F.val z.1 (riemannianExp I M x (z.2 • v))) (A,0) := by
  let γ : ℝ → M := fun s => riemannianExp I M x (s • v)
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => s • v) := contDiff_id.smul contDiff_const
  have hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ 0 := by
    refine ContMDiffAt.comp (f := fun s : ℝ => s • v) (g := riemannianExp I M x)
      0 (contMDiffAt_riemannianExp ?_) hlin.contMDiff.contMDiffAt
    simp
  have hF := F.smooth A hA had (γ 0)
  rw [← contMDiffAt_iff_contDiffAt]
  exact (hF.comp (A,(0 : ℝ)) (f := fun z : Matrix (Fin n) (Fin n) ℝ × ℝ => (z.1,γ z.2))
    (contDiff_fst.contMDiff.contMDiffAt.prodMk
      (hγ.comp (A,(0 : ℝ)) (f := Prod.snd) contDiff_snd.contMDiff.contMDiffAt))).of_le (by decide)

set_option maxHeartbeats 600000 in
/-- The second derivative identity on p. 17 with equal differentiation indices. -/
theorem smooth_pointwise_pde_deriv2 (F : SmoothPointwiseCurvatureFn I M n Γ)
    (α : SmoothBilinSection I M)
    (hadm : ∀ x, sortedEig ((α.toSmoothSymTensor I hn).val_symm x) ∈ Γ.carrier)
    (hpde : ∀ x, F.val ((α.toSmoothSymTensor I hn).val x) x = 0)
    (x : M) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (k : Fin n) :
    (∑ i, ∑ j, ∑ r, ∑ s,
        rotTensor4 Q (F.d2A ((α.toSmoothSymTensor I hn).val x) x) i j r s *
          rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) i j k *
          rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) r s k) +
    2 * (∑ i, ∑ j, rotTensor3 Q (F.dxdA hn ((α.toSmoothSymTensor I hn).val x) x) k i j *
          rotTensor3 Q ((α.toSmoothSymTensor I hn).deriv1 x) i j k) +
    (∑ i, ∑ j, rotMat Q (F.dA ((α.toSmoothSymTensor I hn).val x) x) i j *
          rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) i j k k) +
    rotMat Q ((tauCetiRiemannianManifold I hn).hess
      (F.val ((α.toSmoothSymTensor I hn).val x)) x) k k = 0 := by
  let v := rotateBasis (tangentBasisAt I hn x) Q hQ k
  let γ : ℝ → M := fun s => riemannianExp I M x (s • v)
  have hγ0 : γ 0 = x := by simp [γ]
  obtain ⟨A, A', hA_conj, hA0, hA_d1, hA'0, hA''0⟩ :=
    α.exists_geodesic_matrix_derivs I hn x hQ k
  have hA0_sym : (A 0).IsHermitian := by
    rw [hA0]
    exact rotMat_isHermitian _ ((α.toSmoothSymTensor I hn).val_symm x)
  have hA0_adm : sortedEig hA0_sym ∈ Γ.carrier := by
    have hrot := sortedEig_rotMat ((α.toSmoothSymTensor I hn).val_symm x) hQ hQ'
    rw [sortedEig_congr hA0_sym
      (rotMat_isHermitian Q ((α.toSmoothSymTensor I hn).val_symm x)) hA0, hrot]
    exact hadm x
  let G := fun z : Matrix (Fin n) (Fin n) ℝ × ℝ => F.val z.1 (γ z.2)
  have hG : ContDiffAt ℝ 2 G (A 0,0) :=
    smooth_along_geodesic I F _ hA0_sym hA0_adm x v
  have hp : (fun s => G (A s,s)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hA_conj] with s ⟨O, hO, hO', hAs⟩
    change F.val (A s) (γ s) = 0
    rw [hAs, F.orth_inv _ _ O hO hO', hpde (γ s)]
  have heq := SmoothPointwiseCurvatureFn.second_of_eq_zero
    (a := A) (b := A') hG hA_d1 hA''0 hp
  simp only [G, hγ0] at heq
  have hA'0_sym : (A' 0).IsHermitian := by
    rw [hA'0, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, rotTensor3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    rw [(α.toSmoothSymTensor I hn).deriv1_symm12 x q p r]
    ring
  have hA''0_sym : (Matrix.of fun a b =>
      rotTensor4 Q ((α.toSmoothSymTensor I hn).deriv2 x) a b k k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, rotTensor4]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [(α.toSmoothSymTensor I hn).deriv2_symm12 x q p r s]
    ring
  let ψ := fun B => F.val B x
  have hc : ContDiffAt ℝ 2 ψ (A 0) := F.smooth_matrix _ hA0_sym hA0_adm x
  have hgrad_rot : ∀ i j : Fin n, matGrad ψ (A 0) i j =
      rotMat Q (F.dA ((α.toSmoothSymTensor I hn).val x) x) i j := fun i j => by
    rw [hA0]
    exact matGrad_rotMat (Ψ := ψ) (F.orth_inv x) hQ hQ'
      (by rw [← hA0]; exact hc.differentiableAt (by norm_num)) i j
  have hhess_rot : ∀ i j r s : Fin n, matHess ψ (A 0) i j r s =
      rotTensor4 Q (F.d2A ((α.toSmoothSymTensor I hn).val x) x) i j r s := fun i j r s => by
    rw [hA0]
    exact matHess_rotMat (Ψ := ψ) (F.orth_inv x) hQ hQ' (by rw [← hA0]; exact hc) i j r s
  have hmixed : deriv (fun s => fderiv ℝ (fun Z => F.val Z (γ s)) (A 0) (A' 0)) 0 =
      ∑ i, ∑ j, rotTensor3 Q (F.dxdA hn ((α.toSmoothSymTensor I hn).val x) x) k i j *
        A' 0 i j := by
    rw [hA0]
    exact F.mixed_deriv hn _ _ (hadm x) x hQ hQ' k hA'0_sym
  have hspace : deriv (deriv (fun s => F.val (A 0) (γ s))) 0 =
      hessian I (F.val ((α.toSmoothSymTensor I hn).val x)) x v v := by
    have hi : F.val (A 0) = F.val ((α.toSmoothSymTensor I hn).val x) := by
      rw [hA0]
      exact funext fun y => F.orth_inv y _ _ hQ hQ'
    rw [hi]
    have hs : ContMDiffAt I 𝓘(ℝ) 2 (F.val ((α.toSmoothSymTensor I hn).val x)) x :=
      ((F.smooth _ _ (hadm x) x).comp x
        (f := fun y => (((α.toSmoothSymTensor I hn).val x),y))
        (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by decide)
    exact (TauCeti.Manifold.hasDerivAt_deriv_comp_riemannianExp hs v).deriv
  rw [fderiv2_apply_hermitian ψ (A 0) hA'0_sym hA'0_sym,
    fderiv_apply_hermitian ψ (A 0) hA''0_sym, hmixed, hspace] at heq
  simp only [hhess_rot, hgrad_rot, hA'0, Matrix.of_apply] at heq
  rw [rotMat_hess_eq_hessian I hn hQ k]
  exact heq

end CrtViscosity
