import CountCost

/-!
# The explicit finite-k count inequality, (M7)
-/
open Real Stirling Set
noncomputable section
namespace SelectionCounts

def exponent (k : ℕ) : ℝ :=
  k * log (1+2/(3*(k:ℝ))) - 2/3 - 1/(12*(k:ℝ)+1)

def sharp (n k : ℕ) : ℝ :=
  exp (exponent k) / √(2*π*k) * (1-spread n k*exp (-cost n k))

theorem pm_center_exp {k : ℕ} (hk : 0 < k) :
    pm k k = exp (-corr k)/√(2*π*k) := by
  have hs := stir_pos hk
  rw [pm_central hk,Real.exp_neg,corr_exp hk,
      show 2*π*k=2*(k:ℝ)*π by ring, Real.sqrt_mul (by positivity)]
  field_simp
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]

theorem pm_at_upper {k : ℕ} (hk : 0 < k) :
    pm k (upper k) < exp (exponent k)/√(2*π*k) := by
  have hstep : pm k (upper k) =
      pm k k * exp (k * log (1+2/(3*(k:ℝ))) - 2/3) := by
    have hp : 0 < 1+2/(3*(k:ℝ)) := by positivity
    rw [pm,pm,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hp,
        upper, neg_add, Real.exp_add,Real.exp_neg (2/3),
        show (k:ℝ)+2/3=k*(1+2/(3*(k:ℝ))) by field_simp, mul_pow]
    ring
  rw [hstep,pm_center_exp hk,div_mul_eq_mul_div,← Real.exp_add]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [Real.exp_lt_exp,exponent]
  linarith only [(robbins hk).1]

theorem bracket_pos {n k : ℕ} (hk : 0 < k) (h : k < n) :
    0 < 1-spread n k*exp (-cost n k) := by
  have hx : exp (-cost n k) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cost_pos hk h).le)
  apply sub_pos.mpr
  exact lt_of_le_of_lt (mul_le_of_le_one_right (spread_pos hk h).le hx) (spread_lt hk h)

theorem massDiff_upper {n k : ℕ} (hk : 0 < k) (h : k < n) :
    massDiff n k (upper k) < sharp n k := by
  have hp := pm_pos k (upper_pos k)
  have hb := (le_div_iff₀ hp).mp (H_upper_lower hk h)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (pm_at_upper hk) (bracket_pos hk h))
  unfold massDiff
  linarith only [hb]

theorem sharp_bound {n k : ℕ} (hk : 0 < k) (h : k < n)
    {y : ℝ} (hy : 0 < y) (hm : y ≤ width n k) :
    diff n k y < sharp n k := by
  obtain ⟨x,hx⟩ := crossing hk h
  have hx0 : 0 < x := lt_trans (by positivity) hx.left
  have he : diff n k x = massDiff n k x := by
    rw [diff_eq h hx0,hx.zero,mul_zero,add_zero,massDiff]
  have hle : diff n k y ≤ diff n k x := by
    by_cases hh : y = x
    · exact le_of_eq (congrArg _ hh)
    · exact (diff_lt_peak hk h hx hy hm hh).le
  rw [he] at hle
  exact hle.trans_lt ((massDiff_increases hk h hx.left hx.right).trans (massDiff_upper hk h))

end SelectionCounts
