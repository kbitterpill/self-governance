import StoppedShortFormula
import StoppedScalars

/-!
# The three smallest capacities

The tilt is decreased to 2.7, 1.9 and 1.55 respectively. Each bound
then follows by direct substitution into the exact recurrence.
-/

open Real Finset
noncomputable section
namespace SelectionStop

private theorem tilt_lower {k : ℕ} (hk : 0 < k) {u : ℝ}
    (hu : u^2*k ≤ 2.7^2) : u ≤ tilt k := by
  rw [tilt,mesh,← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  have he : (u*√k)^2 ≤ 2.7^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]; exact hu
  nlinarith only [he]

private theorem Q_one : Q 1 2.7 0 ≤ 0.482 := by
  have h := Q_zero 1 2.7
  rw [show -(2.7-1:ℝ)*1= -1.7 by norm_num] at h
  linarith only [h,short_lower_17]

private theorem Q_two : Q 2 1.9 1 ≤ 1.194 := by
  have h := Q_zero 2 1.9
  rw [show -(1.9-1:ℝ)*2= -1.8 by norm_num] at h
  have h1 := Q_step 2 1.9 0
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,pow_one,div_one] at h1
  linarith only [h,h1,short_upper_18]

private theorem Q_three : Q 3 1.55 2 ≤ 3.13 := by
  have h := Q_zero 3 1.55
  rw [show -(1.55-1:ℝ)*3= -1.65 by norm_num] at h
  have h1 := Q_step 3 1.55 0
  have h2 := Q_step 3 1.55 1
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,pow_one,div_one] at h1
  rw [show 1+1=(2:ℕ) by rfl,show (↑(Nat.factorial 2):ℝ)=2 by norm_num] at h2
  linarith only [h,h1,h2,short_lower_165]

theorem short_one : M 1 (tilt 1) < 0.212 := by
  apply short_reduce (u := 2.7) (z := 0.068) (c := 0.368) (q := 0.482)
    (tilt_lower (by norm_num) (by norm_num)) short_upper_27.le
  · simpa only [Nat.cast_one] using short_upper_one.le
  · simpa only [Nat.cast_one,Nat.sub_self] using Q_one
  · norm_num [countPart,sum_range_succ,Nat.factorial]
  · norm_num [countPart,sum_range_succ,Nat.factorial]

theorem short_two : M 2 (tilt 2) < 0.212 := by
  apply short_reduce (u := 1.9) (z := 0.150) (c := 0.136) (q := 1.194)
    (tilt_lower (by norm_num) (by norm_num)) short_upper_19.le
  · simpa only [Nat.cast_ofNat] using short_upper_two.le
  · simpa only [Nat.cast_ofNat,Nat.reduceSub] using Q_two
  · norm_num [countPart,sum_range_succ,Nat.factorial]
  · norm_num [countPart,sum_range_succ,Nat.factorial]

theorem short_three : M 3 (tilt 3) < 0.212 := by
  apply short_reduce (u := 1.55) (z := 0.213) (c := 0.050) (q := 3.13)
    (tilt_lower (by norm_num) (by norm_num)) short_upper_155.le
  · simpa only [Nat.cast_ofNat] using short_upper_three.le
  · simpa only [Nat.cast_ofNat,Nat.reduceSub] using Q_three
  · norm_num [countPart,sum_range_succ,Nat.factorial]
  · norm_num [countPart,sum_range_succ,Nat.factorial]

theorem short_bound {k : ℕ} (hk : 0 < k) (hu : k < 4) : M k (tilt k) < 0.212 := by
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · exact short_one
  · exact short_two
  · exact short_three

end SelectionStop
