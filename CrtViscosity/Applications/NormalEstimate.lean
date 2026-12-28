import CrtViscosity.Applications.CoordinateHessian

/-! Local error from varying the normal in the ambient Hessian condition. -/

set_option maxHeartbeats 2000000

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder Topology

namespace CrtViscosity.Spaceform

noncomputable section


variable {n d : ℕ}

private lemma component_le (r : Fin n → ℝ) (i : Fin n) :
    |r i| ≤ Real.sqrt (∑ k, (r k)^2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (r k)) (Finset.mem_univ i))

def errorBound (n : ℕ) (B : ℝ) :=
  B * B + B * B * (B + B * B) + B * B * B + B * (B + (n : ℝ) * B)

lemma errorBound_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ errorBound n B := by
  unfold errorBound
  positivity

/-- At a unit principal vector the normal velocity equals λ times the position
velocity. Its acceleration consists of a term linear in ∇hₘₘ and λ times the
position acceleration. -/
theorem normal_error {B l t : ℝ} (hB : 0 ≤ B) (hl : 0 ≤ l) (hlB : l ≤ B)
    (r : Fin n → ℝ) (V : Fin n → Coord d) (hV : ∀ i, ‖V i‖ ≤ B)
    (v a : Coord d) (hv : ‖v‖ ≤ B) (ha : ‖a‖ ≤ B)
    (L : Coord d × Coord d →L[ℝ] ℝ)
    (H : Coord d × Coord d →L[ℝ] Coord d × Coord d →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ B) (hH : ‖H‖ ≤ B)
    (hamb : -(l * (B * B)) ≤ H (v, 0) (v, 0) + L (a, 0) + t) :
    let w := (v, l • v)
    let b := (∑ k, r k • V k) + l • a;
    -(errorBound n B) * (l + Real.sqrt (∑ k, (r k)^2)) ≤ H w w + L (a, b) + t := by
  let R := Real.sqrt (∑ k, (r k)^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let w := (v, l • v)
  let u := (v, (0 : Coord d))
  let b := (∑ k, r k • V k) + l • a
  have hv' : ‖l • v‖ ≤ l * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hv hl
  have hw : ‖w‖ ≤ B + B * B := by
    rw [show w = (v, l • v) from rfl, Prod.norm_def]
    exact max_le (hv.trans (le_add_of_nonneg_right (by positivity)))
      ((hv'.trans (mul_le_mul_of_nonneg_right hlB hB)).trans (le_add_of_nonneg_left hB))
  have hu : ‖u‖ ≤ B := by simpa [u, Prod.norm_def] using hv
  have hw₀ : ‖w - u‖ ≤ l * B := by simpa [w, u, Prod.norm_def] using hv'
  have hb : ‖b‖ ≤ (n : ℝ) * (R * B) + l * B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ k, ‖r k • V k‖ ≤ ∑ _k : Fin n, R * B := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (component_le r k) (hV k) (norm_nonneg _) hR
        _ = _ := by simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left ha hl
  have hb' : ‖((0 : Coord d), b)‖ ≤ (n : ℝ) * (R * B) + l * B := by
    simpa [Prod.norm_def] using hb
  have h₁ : |H (w-u) w| ≤ B * (l * B) * (B + B * B) := by
    rw [← Real.norm_eq_abs]
    exact (H.le_opNorm₂ _ _).trans (by gcongr)
  have h₂ : |H u (w-u)| ≤ B * B * (l * B) := by
    rw [← Real.norm_eq_abs]
    exact (H.le_opNorm₂ _ _).trans (by gcongr)
  have h₃ : |L (0,b)| ≤ B * ((n : ℝ) * (R * B) + l * B) := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (by gcongr)
  have hsplit : H w w + L (a,b) + t =
      H u u + L (a,0) + t + H (w-u) w + H u (w-u) + L (0,b) := by
    rw [map_sub, show (H w - H u) w = H w w - H u w from rfl, map_sub,
        show (a,b) = (a, (0 : Coord d)) + ((0 : Coord d), b) by simp, map_add]
    ring
  change -errorBound n B * (l + R) ≤ H w w + L (a,b) + t
  change -(l * (B * B)) ≤ H u u + L (a,0) + t at hamb
  rw [hsplit]
  have h₄ : 0 ≤ (B * B + B * B * (B + B * B) + B * B * B) * R +
      B * (n : ℝ) * B * l + B * B * R := by positivity
  unfold errorBound
  linarith only [hamb, (abs_le.mp h₁).1, (abs_le.mp h₂).1, (abs_le.mp h₃).1, h₄]

end
end CrtViscosity.Spaceform
