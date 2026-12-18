import UrnMaximum

/-!
# The urn upper envelope against the cubic

On the first branch we compare with a line tangent to the cubic
at 7/10. On the second, two pairs of tangent lines to x³ yield
concave quadratics in t. No mesh, quadrature or root finding enters.
-/

open Real
noncomputable section
namespace SelectionUrn.Barrier

private theorem branch_one {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.75) :
    (√(t^2+0.194)-t)/2 ≤ lower t + 0.010 := by
  have h : 0 ≤ (17-5*t)*(10*t-7)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hl : 0.22*(1-t) ≤ lower t := by
    rw [lower_early (by linarith : t ≤ 1.6)]
    have he : cubic t - (4617/20480)*(1-t) =
        19*(17-5*t)*(10*t-7)^2/102400 := by unfold cubic; ring
    linarith only [he,h,hu]
  refine le_trans ?_ (add_le_add_left hl 0.010)
  rw [div_le_iff₀ (by norm_num), sub_le_iff_le_add, Real.sqrt_le_iff]
  exact ⟨by linarith, by linarith only [ht,mul_nonneg ht (sub_nonneg.mpr hu)]⟩

private theorem cube_tangent {x : ℝ} (hx : 0 ≤ x) {b : ℝ} (hb : 0 ≤ b) :
    b^2*(3*x-2*b) ≤ x^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-b)) (show 0 ≤ x+2*b by linarith)]

private theorem branch_two {t : ℝ} (ht : 0.75 ≤ t) (hu : t ≤ 1.6) :
    27*0.225/(256*t^3) ≤ lower t + 0.010 := by
  have hp : 0 < t := by linarith
  let y := t*(1-t/1.6)
  have hy : 0 ≤ y := mul_nonneg hp.le (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hu))
  rw [lower_early hu, div_le_iff₀ (by positivity)]
  have he : (cubic t+0.010)*(256*t^3) = 256*(0.010*t^3+0.38*y^3) := by
    unfold cubic y
    ring
  rw [he]
  rcases le_total t 1.2 with h|h
  · have hq := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
    have h1 := cube_tangent hp.le (by norm_num : (0:ℝ) ≤ 1)
    have h2 := cube_tangent hy (by norm_num : (0:ℝ) ≤ 1/3)
    rw [show y = t-5*t^2/8 by unfold y; ring] at h2 ⊢
    linarith only [ht,hq,h1,h2]
  · have hq := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
    have h1 := cube_tangent hp.le (by norm_num : (0:ℝ) ≤ 5/4)
    have h2 := cube_tangent hy (by norm_num : (0:ℝ) ≤ 1/4)
    rw [show y = t-5*t^2/8 by unfold y; ring] at h2 ⊢
    linarith only [hu,hq,h1,h2]

theorem urn_upper {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a t : ℝ} (ha : a^2 = 1) (ht : 0 ≤ t) :
    stop n k a t ≤ lower t + 0.010 := by
  rcases le_total t 0.75 with hu|hu
  · exact (stop_second hm hr ha t).trans (branch_one ht hu)
  have hp : 0 < t := by linarith
  refine (stop_fourth hm hr ha hp).trans ?_
  rcases le_total t 1.6 with hb|hb
  · exact branch_two hu hb
  rw [lower_late hb, div_le_iff₀ (by positivity)]
  have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.6) hb 3
  linarith only [hx]

end SelectionUrn.Barrier
