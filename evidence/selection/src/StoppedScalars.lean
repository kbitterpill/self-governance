import StoppedCore

/-!
# Exact exponential comparisons

The upper estimates for exp(-u) use the positive Taylor sum for exp(u).
The lower estimates apply Mathlib's remainder bound at u/2 and square it.
-/

open Real Finset
noncomputable section
namespace SelectionStop

private theorem exp_upper {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (n : ℕ)
    (h : 1 < c * ∑ j ∈ range n, u^j/(j.factorial:ℝ)) : exp (-u) < c := by
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]
  exact h.trans_le (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hu n) hc)

private theorem exp_lower {u c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) (hc : 0 < c)
    (h : ((∑ j ∈ range 5, (u/2)^j/(j.factorial:ℝ)) +
      (u/2)^5 * (5+1) / ((Nat.factorial 5:ℝ)*5))^2 < c⁻¹) :
    c < exp (-u) := by
  rw [Real.exp_neg,lt_inv_comm₀ hc (by positivity)]
  have hh := Real.exp_bound' (by linarith : 0 ≤ u/2) (by linarith : u/2 ≤ 1)
    (by norm_num : 0 < 5)
  rw [Nat.cast_ofNat] at hh
  have he : exp u = (exp (u/2))^2 := by
    rw [sq,← Real.exp_add,add_halves]
  rw [he]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans_lt h

theorem small_threshold : (0.212:ℝ) < exp (-1.5437) := by
  apply exp_lower (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]

theorem main_threshold : (0.26546:ℝ) < exp (-1.3262) := by
  apply exp_lower (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]

theorem shift_upper : exp (-0.64375) < 0.53 := by
  apply exp_upper (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_one : exp (-1) < 0.368 := by
  apply exp_upper (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_two : exp (-2) < 0.136 := by
  apply exp_upper (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_three : exp (-3) < 0.050 := by
  apply exp_upper (by norm_num) (by norm_num) 9
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_27 : exp (-2.7) < 0.068 := by
  apply exp_upper (by norm_num) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_19 : exp (-1.9) < 0.150 := by
  apply exp_upper (by norm_num) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_155 : exp (-1.55) < 0.213 := by
  apply exp_upper (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ,Nat.factorial]

theorem short_lower_17 : 0.182 < exp (-1.7) := by
  apply exp_lower (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]

theorem short_upper_18 : exp (-1.8) < 0.166 := by
  apply exp_upper (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ,Nat.factorial]

theorem short_lower_165 : 0.192 < exp (-1.65) := by
  apply exp_lower (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]

theorem normalizer_bound :
    2*(0.332697:ℝ) < 0.26546 * √(2*π) := by
  have hs : (2:ℝ)*0.332697/0.26546 < √(2*π) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
    linarith only [Real.pi_gt_d6]
  rw [mul_comm (0.26546:ℝ)]
  exact (div_lt_iff₀ (by norm_num)).mp hs

end SelectionStop
