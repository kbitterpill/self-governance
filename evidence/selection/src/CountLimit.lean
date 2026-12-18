import CountLaws

/-!
# The fixed-threshold limit for the transformed probability

The proof uses n p → y and the logarithm slope at one, then the exact
adjacent-probability ratios. Neither endpoint needs a rate estimate.
-/
open Real Finset Filter Topology Set
noncomputable section
namespace SelectionCounts

theorem rate_lim (k : ℕ) (y : ℝ) :
    Tendsto (fun n => rate n k y) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => width n k+y) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (b+k-y)), eventually_ge_atTop 0] with n hn _
    unfold width
    change b+k-y ≤ (n:ℝ) at hn
    linarith only [hn,Nat.cast_nonneg (α := ℝ) n]
  exact tendsto_const_nhds.div_atTop hd

theorem mean_lim (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => n * rate n k y) atTop (𝓝 y) := by
  have he := ((rate_lim k y).const_mul (((k:ℝ)-y)/2)).const_add y
  rw [mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have hpos := width_pos (show k < n by omega)
  unfold rate
  field_simp
  unfold width
  ring

theorem zero_lim (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n => mass n 0 (rate n k y)) atTop (𝓝 (pm 0 y)) := by
  have hl : Tendsto (fun n => rate n k y) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨rate_lim k y,?_⟩
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    exact (rate_pos (by omega : k < n) hy).ne'
  have hd : HasDerivAt (fun p : ℝ => log (1-p)) (-1) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num))
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).comp hl
  have hm := (mean_lim k hy).mul hs
  rw [mul_neg_one] at hm
  have he := (Real.continuous_exp.tendsto (-y)).comp hm
  rw [show pm 0 y = exp (-y) by simp [pm]]
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1), (rate_lim k y).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hp
  have hp0 := rate_pos (by omega : k < n) hy
  have hq : 0 < 1-rate n k y := sub_pos.mpr hp
  simp only [Function.comp_apply,slope_def_field,sub_zero,Real.log_one,mass,Nat.choose_zero_right,
    Nat.cast_one,pow_zero,one_mul,tsub_zero]
  rw [show n * rate n k y * (log (1-rate n k y) / rate n k y) =
      (n:ℝ)*log (1-rate n k y) by field_simp,
    Real.exp_nat_mul,Real.exp_log hq]

theorem mass_ratio {n j : ℕ} (hj : j < n) {p : ℝ} (hp : p < 1) :
    mass n (j+1) p =
      mass n j p * ((n*p-j*p) / (((j:ℝ)+1)*(1-p))) := by
  have hv := sub_pos.mpr hp
  have hs : n*p-j*p = ((n:ℝ)-j)*p := by ring
  have hc : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  unfold mass
  rw [hs,pow_succ p, show n-j=n-(j+1)+1 by omega,pow_succ (1-p)]
  field_simp
  linear_combination p^j * p * hc

theorem mass_lim (k j : ℕ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n => mass n j (rate n k y)) atTop (𝓝 (pm j y)) := by
  induction j with
  | zero => exact zero_lim k hy
  | succ j ih =>
    have hnum := (mean_lim k hy).sub ((rate_lim k y).const_mul (j:ℝ))
    have hden := ((rate_lim k y).const_sub 1).const_mul ((j:ℝ)+1)
    have he := ih.mul (hnum.div hden (by simp; positivity))
    have hp : pm j y * ((y-j*0) / (((j:ℝ)+1)*(1-0))) = pm (j+1) y := by
      have := Nat.factorial_pos j
      unfold pm
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,pow_succ]
      field_simp
      ring
    rw [hp] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (j+1), (rate_lim k y).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hp'
    exact (mass_ratio (by omega : j < n) hp').symm

theorem cdf_lim (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n => cdf n k (rate n k y)) atTop (𝓝 (pcdf k y)) := by
  have hc := tendsto_finsetSum (range (k+1)) (fun j _ => mass_lim k j hy)
  apply hc.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (cdf_sum hn _).symm

theorem gap_pos_of_decrease {k n : ℕ} (hn : k < n) {y : ℝ} (hy : 0 < y)
    (h : ∀ j > k, cdf (j+1) k (rate (j+1) k y) < cdf j k (rate j k y)) :
    0 < gap n k y := by
  refine sub_pos.mpr (lt_of_le_of_lt (le_of_tendsto (cdf_lim k hy) ?_) (h n hn))
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (h j (by omega)).le.trans ih

theorem gap_neg_of_increase {k n : ℕ} (hn : k < n) {y : ℝ} (hy : 0 < y)
    (h : ∀ j > k, cdf j k (rate j k y) < cdf (j+1) k (rate (j+1) k y)) :
    gap n k y < 0 := by
  refine sub_neg.mpr (lt_of_lt_of_le (h n hn) (ge_of_tendsto (cdf_lim k hy) ?_))
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (h j (by omega)).le

end SelectionCounts
