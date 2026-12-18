import StoppedEntropy
import StoppedHitLimit

/-!
# The stopped exponential test as a one-step inequality

A logarithmic continuation value absorbs the stopping-time statistic.
It vanishes on both absorbing boundaries, so summing its drift over
open states implements the entropy test without path-space KL.
-/

open Real Set
noncomputable section
namespace SelectionStop

private theorem log_support {q z : ℝ} (hq : 0 ≤ q) (hz : 0 < z) :
    q-z ≤ q*log q - q*log z := by
  rcases hq.eq_or_lt with h|h
  · subst q
    simp [hz.le]
  have hh := Real.log_le_sub_one_of_pos (div_pos hz h)
  rw [Real.log_div hz.ne' h.ne'] at hh
  have hb := mul_le_mul_of_nonneg_left hh h.le
  rw [mul_sub q (z/q),mul_div_cancel₀ _ h.ne'] at hb
  linarith only [hb]

theorem two_outcomes {p q u v : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hu : 0 < u) (hv : 0 < v) :
    -log (p*u+(1-p)*v) ≤ kl p q - q*log u - (1-q)*log v := by
  let Z := p*u+(1-p)*v
  have hr := sub_pos.mpr hp'
  have hz : 0 < Z := by unfold Z; positivity
  have h1 := log_support hq.1 (show 0 < p*u/Z by positivity)
  have h2 := log_support (sub_nonneg.mpr hq.2) (show 0 < (1-p)*v/Z by positivity)
  rw [Real.log_div (by positivity) hz.ne', Real.log_mul hp.ne' hu.ne'] at h1
  rw [Real.log_div (by positivity) hz.ne', Real.log_mul hr.ne' hv.ne'] at h2
  have hs : p*u/Z + (1-p)*v/Z = 1 := by rw [← add_div]; exact div_self hz.ne'
  change -log Z ≤ _
  unfold kl component
  linarith only [h1,h2,hs]

def value (p a : ℝ) (j n : ℕ) :=
  -log (reference p a j n) - a*((j:ℝ)+p*n)

def drift (V : ℕ → ℕ → ℝ) (j n : ℕ) (q : ℝ) :=
  V (j+1) (n+1) - (q*V j n + (1-q)*V (j+1) n)

def test (p a q : ℝ) := kl p q - a*(q+p)

theorem test_cont (p a : ℝ) : Continuous (test p a) :=
  (kl_cont p).sub (continuous_const.mul (continuous_id'.add continuous_const))

theorem value_zero_slots (p a : ℝ) (n : ℕ) : value p a 0 n = 0 := by
  rw [value,ref_slots,Real.log_exp,Nat.cast_zero]
  ring

theorem value_zero_time (p a : ℝ) (j : ℕ) : value p a j 0 = 0 := by
  rw [value,ref_end,Real.log_exp,Nat.cast_zero]
  ring

theorem drift_bound {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ)
    (j n : ℕ) (hq : q ∈ Icc (0:ℝ) 1) :
    drift (value p a) j n q ≤ test p a q := by
  have h := two_outcomes hp hp' hq (ref_pos hp hp'.le a j n) (ref_pos hp hp'.le a (j+1) n)
  unfold drift value test
  rw [ref_step,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [h]

theorem beta_test {n k : ℕ} (hk : 0 < k) (h : k < n) (a : ℝ) :
    n * betaAvg k (n-k) (test (share k n) a) ≤ 1/2 - 2*a*k := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hid : (k:ℝ)+↑(n-k) = (n:ℝ) := by rw [Nat.cast_sub h.le,add_sub_cancel]
  have he := beta_entropy hk hr
  rw [hid] at he
  have hc : Continuous (fun q => a*(q+share k n)) := by fun_prop
  unfold test
  rw [beta_sub _ _ (kl_cont _) hc,beta_mul,
    beta_add _ _ continuous_id' continuous_const, beta_const, beta_mean hk hr, hid]
  unfold share
  have hp : (k:ℝ)/n*n = k := by field_simp
  linarith only [he, congrArg (fun x => 2*a*x) hp]

end SelectionStop
