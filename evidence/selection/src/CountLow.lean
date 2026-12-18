import CountScale

/-!
# Reducing the exponential bound (M7) to rational comparisons
-/
open Real
noncomputable section
namespace SelectionCounts

private theorem inset_bound {k r n : ℝ} (hk : 0 < k) (hr : 1 ≤ r) (hn : r ≤ n) :
    4*r*n/k * (k/(12*r*n)+1/(144*n^2)+2*(k+4/9)/(9*(2*r-2/3)*(2*n+2/3)))
    ≤ inset k r := by
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := by linarith
  have hp : 0 < 3*r-1 := by linarith
  have hp' : 0 < r*3-1 := by linarith
  have hp'' : 0 < 2*r-2/3 := by linarith
  have hc : 0 < 1-1/(3*r) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [mul_add, inset]
  refine add_le_add ?_ ?_
  · field_simp
    linarith only [hn]
  · refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(k+4/9))
       (by positivity : 0 < 9*(2*r-2/3)*(2*n))
       (show 9*(2*r-2/3)*(2*n) ≤ 9*(2*r-2/3)*(2*n+2/3)
        from mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)) ?_
    apply le_of_eq
    field_simp
    ring

theorem bracket_le {n k : ℕ} (hk : 0 < k) (h : k < n) :
    1-spread n k*exp (-cost n k) ≤ (1-spread n k)*(1+extra n k*mesh k^2) := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hs := spread_pos hk h
  have ha := frac_pos hk h
  have hb : 4*(↑(n-k):ℝ)*n/k * cost n k ≤ inset k (↑(n-k):ℝ) := by
    exact inset_bound (by positivity)
      (show 1 ≤ (↑(n-k):ℝ) by exact_mod_cast hr)
      (show (↑(n-k):ℝ) ≤ n by exact_mod_cast Nat.sub_le n k)
  have he : 4*(↑(n-k):ℝ)*n/k = spread n k^2*k/frac n k^2 := by
    have hw := width_pos h
    rw [spread_formula hk h,frac]
    field_simp
  rw [he] at hb
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-cost n k)) hs.le
  have hv : spread n k*cost n k ≤ (1-spread n k)*extra n k*mesh k^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hb
    rw [mesh_sq,extra]
    field_simp
    have hid : frac n k^2 = (1-spread n k)*(1+spread n k) := by
      linarith only [spread_sq hk h]
    rw [hid] at hb
    linarith only [hb]
  linarith only [hp,hv]

theorem sharp_le_low {n k : ℕ} (hk : 0 < k) (h : k < n) :
    sharp n k ≤ frac n k*mesh k*low n k := by
  have hs := spread_pos hk h
  have hg := gain_pos hk
  have hm := mesh_pos hk
  have hf := frac_pos hk h
  have hp := bracket_pos hk h
  have hh := div_le_div_of_nonneg_right (exponent_le hk)
    (show 0 ≤ √(2*π*k) by positivity)
  refine le_trans (mul_le_mul hh (bracket_le hk h) hp.le (by positivity)) ?_
  unfold low coeff
  rw [Real.sqrt_mul (show 0 ≤ 2*π by positivity)]
  have he : frac n k^2=(1-spread n k)*(1+spread n k) := by
    linarith only [spread_sq hk h]
  apply le_of_eq
  unfold mesh
  field_simp
  rw [he]
  ring

theorem low_bound {n k : ℕ} (hk : 0 < k) (h : k < n)
    {y : ℝ} (hy : 0 < y) (hm : y ≤ width n k) :
    diff n k y < frac n k*mesh k*low n k :=
  (sharp_bound hk h hy hm).trans_le (sharp_le_low hk h)

end SelectionCounts
