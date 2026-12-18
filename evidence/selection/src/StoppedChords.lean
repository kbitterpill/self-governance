import StoppedScalars
import StoppedIntegrals

/-!
# The two convex chords

The translation of the midpoint sum yields a decreasing factor.
The change of variables for the early arrival yields an increasing
integrand. Convexity of exp suffices for both estimates.
-/

open Real
noncomputable section
namespace SelectionStop

theorem exp_chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (a b : ℝ) :
    exp ((1-2*x)*a+2*x*b) ≤ (1-2*x)*exp a+2*x*exp b := by
  have he := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b)
    (show 0 ≤ 1-2*x by linarith) (show 0 ≤ 2*x by positivity) (by ring)
  simpa only [smul_eq_mul] using he

def shift (x : ℝ) := exp (-2.7*x/2+x^2/8)

theorem shift_est {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    shift x ≤ 1-0.94*x := by
  have hi := mul_nonneg hx (sub_nonneg.mpr hu)
  have he := exp_chord hx hu 0 (-0.64375)
  rw [Real.exp_zero] at he
  unfold shift
  refine le_trans (Real.exp_le_exp.mpr ?_) (he.trans ?_)
  · linarith only [hi]
  · linarith only [mul_le_mul_of_nonneg_left shift_upper.le hx]

theorem arrival_chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (v : ℝ) :
    bell (2.7-x) (1-x^2) v ≤
      (1-2*x)*bell 2.7 1 v+2*x*bell 2.2 0.75 v := by
  have hi := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu)) (sq_nonneg v)
  unfold bell
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_chord hx hu _ _)
  linarith only [hi]

/-- A version of log(1-u) ≤ -u-u²/2 that includes u=1. -/
theorem one_sub_bound {u : ℝ} (hu : 0 ≤ u) :
    1-u ≤ exp (-u-u^2/2) := by
  let F := fun x => (1-x)*exp (x+x^2/2)
  have hd (x : ℝ) : HasDerivAt F (-x^2*exp (x+x^2/2)) x := by
    have h := hasDerivAt_id' x
    convert (h.const_sub 1).fun_mul ((h.fun_add ((h.fun_pow 2).div_const 2)).exp) using 1 <;> try rfl
    norm_num
    ring
  have ha : Antitone F := antitone_of_deriv_nonpos
    (fun x => (hd x).differentiableAt) (fun x => by
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_pos _).le)
  have hh := ha hu
  rw [show F 0=1 by simp [F]] at hh
  rw [show -u-u^2/2=-(u+u^2/2) by ring, Real.exp_neg, ← one_div, le_div_iff₀ (by positivity)]
  exact hh

end SelectionStop
