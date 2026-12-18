import CountAtanh

/-!
# Two-sided Robbins corrections

Only the limit of mathlib's normalized Stirling sequence is used.
Both correction inequalities are proved here for every positive integer.
-/
open Real Stirling Filter Topology
noncomputable section
namespace SelectionCounts

def corr (n : ℕ) : ℝ := log (stirlingSeq n) - log (√π)

theorem stir_pos {n : ℕ} (hn : 0 < n) : 0 < stirlingSeq n := by
  have := Nat.factorial_pos n
  unfold stirlingSeq
  positivity

theorem corr_exp {n : ℕ} (hn : 0 < n) :
    exp (corr n) = stirlingSeq n / √π := by
  rw [corr,Real.exp_sub,Real.exp_log (stir_pos hn),Real.exp_log (by positivity)]

private theorem log_stir {n : ℕ} (hn : 0 < n) :
    log (stirlingSeq n) = log n.factorial - (log 2+log n)/2 - n*(log n-1) := by
  have hf := Nat.factorial_pos n
  rw [stirlingSeq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_div (by positivity) (by positivity),Real.log_exp]
  ring

theorem corr_step {n : ℕ} (hn : 0 < n) :
    corr n - corr (n+1) = ((n:ℝ)+1/2)*(log (n+1:ℝ)-log n) - 1 := by
  have hf := Nat.factorial_pos n
  rw [corr,corr,log_stir hn,log_stir (by omega), Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity) (by positivity)]
  ring

private theorem corr_limit (s : ℝ) :
    Tendsto (fun n : ℕ => corr n - 1/(12*n+s)) atTop (𝓝 0) := by
  have hs : Tendsto corr atTop (𝓝 0) := by
    have h := ((Real.continuousAt_log (by positivity : (√π:ℝ)≠0)).tendsto.comp
      tendsto_stirlingSeq_sqrt_pi).sub_const (log √π)
    rw [sub_self] at h
    exact h
  have hd : Tendsto (fun n : ℕ => 12*(n:ℝ)+s) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((b-s)/12))] with n hn
    change (b-s)/12 ≤ (n:ℝ) at hn
    linarith
  simpa using hs.sub (tendsto_const_nhds.div_atTop (a := (1:ℝ)) hd)

theorem robbins {n : ℕ} (hn : 0 < n) :
    1/(12*(n:ℝ)+1) < corr n ∧ corr n < 1/(12*(n:ℝ)) := by
  have hstep (j : ℕ) (hj : 0 < j) :
      corr (j+1) - 1/(12*((j+1:ℕ):ℝ)+1) < corr j - 1/(12*j+1) ∧
      corr j - 1/(12*(j:ℝ)) < corr (j+1) - 1/(12*((j+1:ℕ):ℝ)) := by
    have hs := stirling_step_bounds (by exact_mod_cast hj : (1:ℝ) ≤ j)
    rw [Nat.cast_succ]
    dsimp only at hs
    constructor <;> linarith only [hs.1,hs.2,corr_step hj]
  constructor
  · apply sub_pos.mp
    refine lt_of_le_of_lt (le_of_tendsto (corr_limit 1) ?_) (hstep n hn).1
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (hstep j (by omega)).1.le.trans ih
  · have hu : Tendsto (fun j : ℕ => corr j - 1/(12*(j:ℝ))) atTop (𝓝 0) := by
      simpa only [add_zero] using corr_limit 0
    apply sub_neg.mp
    refine lt_of_lt_of_le (hstep n hn).2 (ge_of_tendsto hu ?_)
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hstep j (by omega)).2.le

end SelectionCounts
