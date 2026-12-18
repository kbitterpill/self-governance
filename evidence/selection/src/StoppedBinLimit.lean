import StoppedReference
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Limit of the count component at fixed capacity

Start at probability of zero successes, then take adjacent count
ratios. Only a fixed finite sum remains in the shortfall transform.
-/

open Real Finset Filter Topology
noncomputable section
namespace SelectionStop

def share (k n : ℕ) : ℝ := (k:ℝ)/n

theorem share_pos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : 0 < share k n := by
  unfold share
  positivity

theorem share_lt {k n : ℕ} (h : k < n) : share k n < 1 := by
  have hn : 0 < n := by omega
  exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h)

theorem share_mul {n : ℕ} (hn : 0 < n) (k : ℕ) : share k n * n = k := by
  unfold share
  field_simp

theorem share_limit (k : ℕ) : Tendsto (share k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem bin_ratio {n k j : ℕ} (h : k < n) (hj : j < n) :
    bin (share k n) n (j+1) =
      bin (share k n) n j * (((k:ℝ)-j*share k n) / (((j:ℝ)+1)*(1-share k n))) := by
  have hv : 0 < 1-share k n := sub_pos.mpr (share_lt h)
  have hs : (k:ℝ)-j*share k n = ((n:ℝ)-j)*share k n := by
    linarith only [share_mul (by omega : 0 < n) k]
  have hc : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  unfold bin
  rw [hs,pow_succ (share k n), show n-j=n-(j+1)+1 by omega,pow_succ (1-share k n)]
  field_simp
  linear_combination (share k n)^j * share k n * hc

theorem bin_limit (k j : ℕ) :
    Tendsto (fun n => bin (share k n) n j) atTop (𝓝 (poisson k j)) := by
  induction j with
  | zero =>
    simpa only [bin_zero,share,poisson,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,
      div_one,neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-(k:ℝ))
  | succ j ih =>
    have hnum := ((share_limit k).const_mul (j:ℝ)).const_sub (k:ℝ)
    have hden := ((share_limit k).const_sub 1).const_mul ((j:ℝ)+1)
    have he := ih.mul (hnum.div hden (by simp; positivity))
    have hp : poisson k j * (((k:ℝ)-j*0) / (((j:ℝ)+1)*(1-0))) = poisson k (j+1) := by
      unfold poisson
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,pow_succ]
      field_simp
      ring
    rw [hp] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (k+1),eventually_ge_atTop (j+1)] with n hn hn'
    exact (bin_ratio (by omega : k < n) (by omega : j < n)).symm

theorem unfilled_limit (k : ℕ) (a : ℝ) :
    Tendsto (fun n => unfilled (share k n) a k n) atTop (𝓝 (missing k a)) := by
  unfold unfilled missing
  exact tendsto_finsetSum _ (fun _ _ => (bin_limit _ _).const_mul _)

theorem discount_limit {k : ℕ} (hk : 0 < k) (a : ℝ) :
    Tendsto (fun n => discount (share k n) a) atTop (𝓝 (1-a)) := by
  have hl : Tendsto (share k) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨share_limit k,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (share_pos hk hn).ne'
  have hd : HasDerivAt (fun p => exp (-a*p)) (-a) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp)
  have he := ((hasDerivAt_iff_tendsto_slope.mp hd).comp hl).const_add 1
  simpa only [discount, Function.comp_apply,slope_def_field,mul_zero,Real.exp_zero,sub_zero,
    sub_eq_add_neg,neg_zero,add_zero] using he

end SelectionStop
