import StoppedBetaLaw

/-!
# The beta entropy budget

The single elementary bound log z ≤ (z−1/z)/2 for z ≥ 1 makes
H_j − log j − 1/(2j) increasing. This suffices for the exact entropy
budget, without Euler's constant, infinite integrals or asymptotics.
-/

open Real Set
noncomputable section
namespace SelectionStop

def component (p q : ℝ) := q*log q - log p*q
def kl (p q : ℝ) := component p q + component (1-p) (1-q)

theorem component_cont (p : ℝ) : Continuous (component p) :=
  Real.continuous_mul_log.sub (continuous_const.mul continuous_id')

theorem kl_cont (p : ℝ) : Continuous (kl p) :=
  (component_cont p).add ((component_cont (1-p)).comp (continuous_const.sub continuous_id'))

private theorem log_trapezoid {z : ℝ} (hz : 1 ≤ z) :
    log z ≤ (z-1/z)/2 := by
  let F := fun y : ℝ => (y-y⁻¹)/2-log y
  have hd (y : ℝ) (hy : 1 ≤ y) : HasDerivAt F ((y-1)^2/(2*y^2)) y := by
    have hy' : 0 < y := by linarith
    have h := hasDerivAt_id' y
    convert ((h.fun_sub (h.fun_inv hy'.ne')).div_const 2).fun_sub (h.log hy'.ne') using 1 <;> try rfl
    field_simp
    ring
  have hm : MonotoneOn F (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hd y (interior_subset hy)).deriv]; positivity)
  have hh := hm (show (1:ℝ) ∈ Ici 1 by simp) (show z ∈ Ici 1 from hz) hz
  rw [show F 1 = 0 by simp [F], show F z=(z-1/z)/2-log z by simp [F]] at hh
  exact sub_nonneg.mp hh

private def correction (j : ℕ) : ℝ := harmonic j - log j - 1/(2*j:ℝ)

private theorem correction_step {j : ℕ} (hj : 0 < j) :
    correction j ≤ correction (j+1) := by
  have h := log_trapezoid (show (1:ℝ) ≤ ((j:ℝ)+1)/j by
    rw [one_le_div (by positivity)]
    linarith)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have h1 : (((j:ℝ)+1)/j - 1/(((j:ℝ)+1)/j))/2 =
      1/((j:ℝ)+1) + 1/(2*j:ℝ) - 1/(2*((j:ℝ)+1)) := by
    field_simp
    ring
  rw [h1] at h
  unfold correction
  rw [harmonic_succ,Nat.cast_add,Nat.cast_one]
  linarith only [h]

private theorem correction_mono {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    correction k ≤ correction n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (correction_step (by omega))

theorem beta_component {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    ((k:ℝ)+r) * betaAvg k r (component ((k:ℝ)/(k+r:ℝ))) ≤
      (r:ℝ)/(2*((k:ℝ)+r)) := by
  have hp : 0 < (k:ℝ)+r := by positivity
  have hh := correction_mono hk (show k ≤ k+r by omega)
  unfold correction at hh
  rw [Nat.cast_add] at hh
  unfold component
  rw [beta_sub _ _ Real.continuous_mul_log (show Continuous (fun q => log ((k:ℝ)/(k+r:ℝ))*q) by fun_prop),
      beta_mul,beta_log hk hr,beta_mean hk hr,Real.log_div (by positivity) hp.ne']
  field_simp at hh ⊢
  linarith only [hh]

/-- Finite entropy cost under the normalized beta allocation. -/
theorem beta_entropy {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    ((k:ℝ)+r) * betaAvg k r (kl ((k:ℝ)/(k+r:ℝ))) ≤ 1/2 := by
  have hx : 1 - (k:ℝ)/(k+r:ℝ) = (r:ℝ)/(k+r:ℝ) := by field_simp; ring
  unfold kl
  have hc : Continuous (fun q => component (1 - (k:ℝ)/(k+r:ℝ)) (1-q)) :=
    (component_cont _).comp (continuous_const.sub continuous_id')
  rw [beta_add _ _ (component_cont _) hc, hx, beta_swap, mul_add]
  have h := beta_component hr hk
  rw [add_comm (r:ℝ) k] at h
  have h' := beta_component hk hr
  refine le_trans (add_le_add h' h) (le_of_eq ?_)
  field_simp
  ring

end SelectionStop
