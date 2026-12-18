import CountMargin

/-!
# The exact count inequality in probability coordinates
-/
open Real Set
noncomputable section
namespace SelectionCounts

def adjusted (n k : ℕ) (p : ℝ) := p * ((n:ℝ) - k/2) / (1-p/2)

theorem clipped_zero (k : ℕ) : clipped k 0 = 0 := by
  rw [clipped_formula,pcdf_zero]; ring

theorem benchmark_zero (n k : ℕ) : benchmark n k 0 = 0 := by
  rw [benchmark,bern_zero]
  simp

private theorem rate_coeff {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) :
    (1-rate n k y/2)*(1+y/width n k)=1 ∧
    (1-rate n k y/2)*y*frac n k=rate n k y*k/2 := by
  have hm := width_pos h
  unfold rate frac
  constructor <;> field_simp <;> ring

theorem transfer_eq {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) (β : ℝ) :
    β*benchmark n k (rate n k y) + (1-β)*(rate n k y*k/2) -
      (1-rate n k y/2)*y*β*diff n k y =
    rate n k y*k/2 + (1-rate n k y/2)*β*clipped k y := by
  obtain ⟨h1,h2⟩ := rate_coeff h hy
  have he : y*diff n k y =
      (1+y/width n k)*benchmark n k (rate n k y)-frac n k*y-clipped k y := by
    rw [diff, mul_div_cancel₀ _ hy.ne',widthClip]
  linear_combination -(1-rate n k y/2)*β * he - β*benchmark n k (rate n k y) * h1 + β * h2

theorem count_rate_margin {n k : ℕ} (hk : 0 < k) (h : 50*k ≤ 39*n)
    {β : ℝ} (hβ : 0 ≤ β) (hstop : 0.153+0.060/√k < √k*(1-β))
    {y : ℝ} (hy : 0 < y) (hu : y ≤ width n k) :
    β*benchmark n k (rate n k y) + 0.004*√k*rate n k y <
    rate n k y*k/2 + (1-rate n k y/2)*β*clipped k y := by
  have hkn : k < n := by omega
  have hm := width_pos hkn
  have hp := rate_pos hkn hy
  have hpr : rate n k y ≤ 1 := by
    rw [rate, div_le_one (by positivity)]
    linarith only [hu]
  have hq : 0 < 1-rate n k y/2 := by linarith
  have he := (rate_coeff hkn hy).2
  have hv := mul_le_mul_of_nonneg_left (low_bound hk hkn hy hu).le
    (show 0 ≤ (1-rate n k y/2)*y*β by positivity)
  have he' : (1-rate n k y/2)*y*β*(frac n k*mesh k*low n k) =
      rate n k y*√k*β*low n k/2 := by
    have hg : k*mesh k=√k := by
      unfold mesh
      rw [mul_one_div,div_eq_iff (by positivity),← pow_two,Real.sq_sqrt (by positivity)]
    calc
      _ = (1-rate n k y/2)*y*frac n k*β*mesh k*low n k := by ring
      _ = _ := by rw [he]; linear_combination rate n k y*β*low n k/2 * hg
  rw [he'] at hv
  have hr := mul_lt_mul_of_pos_left (margin hk h hβ hstop)
    (show 0 < rate n k y*√k/2 by positivity)
  have he2 : rate n k y*√k/2 * (√k*(1-β)-β*low n k) =
      (1-β)*(rate n k y*k/2)-rate n k y*√k*β*low n k/2 := by
    linear_combination rate n k y*(1-β)/2 * Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  rw [he2] at hr
  rw [← transfer_eq hkn hy]
  linarith only [hv,hr]

theorem adjusted_pos {n k : ℕ} (h : k < n) {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    0 < adjusted n k p := by
  have hs : 0 < (n:ℝ)-k/2 := by
    have hb := width_pos h
    unfold width at hb
    linarith
  have hq : 0 < 1-p/2 := by linarith
  unfold adjusted
  positivity

theorem adjusted_le_width {n k : ℕ} (h : k < n) {p : ℝ} (hu : p ≤ 1) :
    adjusted n k p ≤ width n k := by
  have hq : 0 < 1-p/2 := by linarith
  have hv := mul_le_of_le_one_left (width_pos h).le hu
  rw [adjusted, div_le_iff₀ hq]
  unfold width at hv ⊢
  linarith only [hv]

theorem rate_adjusted {n k : ℕ} (h : k < n) {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    rate n k (adjusted n k p) = p := by
  have hm := width_pos h
  have hv := adjusted_pos h hp hu
  have hq : 0 < 1-p/2 := by linarith
  have hq' : 0 < 2-p := by linarith
  rw [rate,div_eq_iff (by positivity)]
  unfold adjusted width
  field_simp
  ring

/-- Uniform weak inequality at all cutoffs. At positive cutoffs it is strict. -/
theorem count_margin {n k : ℕ} (hk : 0 < k) (h : 50*k ≤ 39*n)
    {β : ℝ} (hβ : 0 ≤ β) (hstop : 0.153+0.060/√k < √k*(1-β)) :
    ∀ p ∈ Icc (0:ℝ) 1, β*benchmark n k p + 0.004*√k*p ≤
      p*(k:ℝ)/2+(1-p/2)*β*clipped k (adjusted n k p) := by
  intro p hp
  have hkn : k < n := by omega
  rcases hp.1.eq_or_lt with h0|h0
  · subst p
    simp [adjusted,benchmark_zero,clipped_zero]
  · have hu := count_rate_margin hk h hβ hstop
      (adjusted_pos hkn h0 hp.2) (adjusted_le_width hkn hp.2)
    rw [rate_adjusted hkn h0 hp.2] at hu
    exact hu.le

end SelectionCounts
