import UrnBetaStop

/-!
# The uncapped comparison and the static benchmark

The two-cutoff inequality now follows for the explicit binomial
benchmark at every p in [0,1], without a numerical strike grid.
-/

open Real Set Finset
noncomputable section
namespace SelectionUrn.Beta

private theorem urn_base_mean {n k s : ℕ} (h : k ≤ n) (hs : s < n) (a p : ℝ) :
    urnAvg n k s (fun j => base a p (urnCut n k s j)) = base a p ((k:ℝ)/n) := by
  by_cases ha : a=1
  · simp only [base, if_pos ha, cutoff_mean h hs]
  · simp only [base, if_neg ha, urnAvg, avg_const (by omega : 2*k ≤ 2*n) (by omega : s ≤ 2*n)]

private theorem score_scale {n k : ℕ} (hk : 0 < k) (h : k < n) {a : ℝ} (ha : a^2=1)
    (t : ℝ) (s j : ℕ) :
    sigma n k * max (a*zScore n k s j-t) 0 =
      n * (base a (atStrike n k a t) (urnCut n k s j) - min (urnCut n k s j) (atStrike n k a t)) := by
  have hn : 0 < n := by omega
  rw [← positivePart_scale hk h ha]
  unfold zScore positivePart sigma
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), ← mul_div_assoc]

theorem urn_stop_scale {n k : ℕ} (hk : 0 < k) (h : k < n) {a : ℝ} (ha : a^2=1)
    (t : ℝ) :
    sigma n k * stop n k a t =
      n * base a (atStrike n k a t) ((k:ℝ)/n) - fullCoverage n k (atStrike n k a t) := by
  have hn : 0 < n := by omega
  let p := atStrike n k a t
  have he : ∀ s ∈ range n,
      sigma n k * urnAvg n k s (fun j => max (a*zScore n k s j-t) 0) =
      n * (base a p ((k:ℝ)/n) - urnAvg n k s (fun j => min (urnCut n k s j) p)) := by
    intro s hs
    unfold urnAvg
    rw [← avg_mul, ← urn_base_mean h.le (mem_range.mp hs)]
    simp only [score_scale hk h ha, avg_mul, avg_sub]
    rfl
  rw [stop, mix, ← mul_div_assoc, mul_sum, sum_congr rfl he, ← mul_sum, sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rfl

private theorem strike_exists {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    ∃ a t, a^2=(1:ℝ) ∧ 0 ≤ t ∧ atStrike n k a t=p := by
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  rcases le_total (k:ℝ) (n*p) with hu|hu
  · refine ⟨1,(n*p-k)/sigma n k, by norm_num, div_nonneg (sub_nonneg.mpr hu) hs.le, ?_⟩
    unfold atStrike
    field_simp
    ring
  · refine ⟨-1,((k:ℝ)-n*p)/sigma n k, by norm_num, div_nonneg (sub_nonneg.mpr hu) hs.le, ?_⟩
    unfold atStrike
    field_simp
    ring

/-- The two-cutoff lemma, derived directly for the finite benchmark.
The beta representation is proved in beta_layer. -/
theorem uncapped {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    benchmark n k p - fullCoverage n k p ≤ 0.010 * √(scaleSq n k) := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  obtain ⟨a,t,ha,ht,rfl⟩ := strike_exists hk h p
  have hu := mul_le_mul_of_nonneg_left (stop_comparison hm hr ha ht) (sigma_pos hk h).le
  rw [mul_sub, urn_stop_scale hk h ha, betaStop_scale hk h ha hp] at hu
  change _ ≤ 0.010*sigma n k
  linarith only [hu]

theorem static_bound {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    (k:ℝ) - benchmark n k ((k:ℝ)/n) ≤ 0.399 * √(scaleSq n k) := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  rw [central_gap hk h, ← sigma_sq h.le]
  rw [Real.sqrt_sq (sigma_pos hk h).le]
  have hu := mul_le_mul_of_nonneg_right (scaled_mass_bounds hm hr).2.le (sigma_pos hk h).le
  linarith only [hu]

theorem benchmark_lower {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ((k:ℝ)-0.399 * √(scaleSq n k)) * min 1 (p / ((k:ℝ)/n)) ≤ benchmark n k p := by
  refine le_trans ?_ (benchmark_anchor (by omega : 0 < k) (by omega : k < n) hp)
  exact mul_le_mul_of_nonneg_right (by linarith only [static_bound hm hr])
    (le_min zero_le_one (div_nonneg hp.1 (by positivity)))

end SelectionUrn.Beta
