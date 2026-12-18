import UrnMixture

/-!
# Upper bounds on the two one-sided cutoff shortfalls

These are the urn side of the comparison in equation (8).
-/

open Real
noncomputable section
namespace SelectionUrn

/-- The sign is +1 or -1, encoded by the assumption sign²=1. -/
def stop (n k : ℕ) (sign t : ℝ) : ℝ :=
  mix n k (fun z => max (sign*z-t) 0)

private theorem quad {a : ℝ} (ha : a^2 = 1) (t b z : ℝ) :
    4*b * max (a*z-t) 0 ≤ z^2 + (2*(b-t)*a)*z + (b-t)^2 := by
  by_cases hp : 0 ≤ a*z-t
  · rw [max_eq_left hp]
    have h := sq_nonneg (a*z-t-b)
    linarith only [h, congrArg (fun x => x*z^2) ha]
  · rw [max_eq_right (le_of_not_ge hp)]
    have h := sq_nonneg (a*z-t+b)
    linarith only [h, congrArg (fun x => x*z^2) ha]

theorem stop_second {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a : ℝ} (ha : a^2 = 1) (t : ℝ) :
    stop n k a t ≤ (√(t^2+0.194) - t)/2 := by
  let b := √(t^2+0.194)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b^2 = t^2+0.194 := Real.sq_sqrt (by positivity)
  have hn : 0 < n := by omega
  have hk : k ≤ n := by omega
  have h := mix_le n k (quad ha t b)
  rw [mix_mul, mix_add, mix_add, mix_mul, mix_const hn hk, mix_mean] at h
  unfold stop
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*b)
  refine h.trans ?_
  change _ ≤ 4*b*((b-t)/2)
  linarith only [hb', (mixture_bounds hm hr).1]

private theorem quartic {a t : ℝ} (ha : a^2 = 1) (ht : 0 < t) (z : ℝ) :
    (256*t^3) * max (a*z-t) 0 ≤ 27*z^4 := by
  by_cases hp : 0 ≤ a*z-t
  · rw [max_eq_left hp]
    have hs : 0 ≤ a*z := by linarith
    have h : 0 ≤ (3*(a*z)-4*t)^2 * (3*(a*z)^2+8*t*(a*z)+16*t^2) := by positivity
    have h4 : (a*z)^4 = z^4 := by
      rw [mul_pow, show a^4 = (a^2)^2 by ring, ha, one_pow, one_mul]
    linarith only [h,h4]
  · rw [max_eq_right (le_of_not_ge hp), mul_zero]
    positivity

theorem stop_fourth {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a t : ℝ} (ha : a^2 = 1) (ht : 0 < t) :
    stop n k a t ≤ 27*0.225/(256*t^3) := by
  have h := mix_le n k (quartic ha ht)
  rw [mix_mul, mix_mul] at h
  unfold stop
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (mixture_bounds hm hr).2.le (by norm_num))

/-- The quadratic estimate alone is valid at t=0. -/
theorem stop_upper {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a t : ℝ} (ha : a^2 = 1) (ht : 0 < t) :
    stop n k a t ≤ min ((√(t^2+0.194) - t)/2) (27*0.225/(256*t^3)) :=
  le_min (stop_second hm hr ha t) (stop_fourth hm hr ha ht)

end SelectionUrn
