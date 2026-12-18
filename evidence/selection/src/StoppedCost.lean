import StoppedArrival
import StoppedShort

/-!
# Uniform competition cost

Equation (7) follows from the stopped-process inequality and the
explicit finite sum and integral in StoppedCore. No further analytic
premises enter. The loss threshold applies at every positive capacity.
-/

open Real
noncomputable section
namespace SelectionStop

theorem large_bound {k : ℕ} (hk : 4 ≤ k) :
    M k (tilt k) < 0.26546*(1-0.25*mesh k) := by
  have hx := mesh_pos (by omega : 0 < k)
  have hu := mesh_le_half hk
  have hp : 0 < 1-0.25*mesh k := by linarith
  apply lt_of_mul_lt_mul_left _ normalizer_pos.le
  rw [M,mul_add]
  have hπ : 2*(0.332697:ℝ) < 0.26546 * normalizer := normalizer_bound
  linarith only [missing_bound hk,early_bound hk,hx,mul_lt_mul_of_pos_right hπ hp]

theorem analytic_threshold {k : ℕ} (hk : 0 < k) :
    M k (tilt k) < exp (-1/2 - (5.4-mesh k/2)*(0.153+0.060*mesh k)) := by
  have hx := mesh_pos hk
  rcases lt_or_ge k 4 with h|h
  · refine (short_bound hk h).trans (small_threshold.trans_le (Real.exp_le_exp.mpr ?_))
    have hu := mesh_le_one hk
    nlinarith only [hu,sq_nonneg (1-mesh k)]
  · have hu := mesh_le_half h
    have hp : 0 < 1-0.25*mesh k := by linarith
    have he : 1-0.25*mesh k ≤ exp (-(0.25*mesh k)) := by
      linarith only [Real.add_one_le_exp (-(0.25*mesh k))]
    refine (large_bound h).trans_le (le_trans (mul_le_mul main_threshold.le he hp.le
      (Real.exp_pos _).le) ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [hx,sq_nonneg (mesh k)]

theorem analytic_log {k : ℕ} (hk : 0 < k) :
    (5.4-mesh k/2)*(0.153+0.060*mesh k) < -1/2 - log (M k (tilt k)) := by
  have he := (Real.log_lt_iff_lt_exp (M_pos hk (tilt k))).mpr (analytic_threshold hk)
  linarith only [he]

/-- Equation (7) under the displayed stopped-process inequality. -/
theorem competition_cost {k : ℕ} (hk : 0 < k) {β : ℝ} (h : stopped k β) :
    0.153+0.060/√k < √k*(1-β) := by
  have he := (analytic_log hk).trans_le h
  have hp : 0 < 5.4-mesh k/2 := by linarith only [mesh_le_one hk]
  rw [div_eq_mul_one_div]
  exact (mul_lt_mul_iff_right₀ hp).mp he

/-- The analytic input as an explicit inequality, without a wrapper. -/
theorem cost_explicit {k : ℕ} (hk : 0 < k) {β : ℝ}
    (h : -1/2 - log
      ((∑ j ∈ Finset.range k, exp (-(2.7/√k)*((j:ℝ)+1)) *
        (exp (-(k:ℝ)) * (k:ℝ)^(k-(j+1)) / (k-(j+1)).factorial)) +
       ∫ s in (0:ℝ)..(k:ℝ), exp (-(2.7/√k)*((k:ℝ)-s)) *
         exp (-s) * s^(k-1) / (k-1).factorial) ≤
       (5.4-(1/√k)/2)*(√k*(1-β))) :
    0.153+0.060/√k < √k*(1-β) := by
  apply competition_cost hk
  unfold stopped tilt mesh M missing poisson early arrival
  rw [← div_eq_mul_one_div]
  exact h

end SelectionStop
