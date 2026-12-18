import FiniteGuarantee
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Limit of the benchmark in the auxiliary finite experiments

The only Poisson object needed by the transfer is a finite formula for
the clipped count. This proof includes the zero-intensity case.
-/

noncomputable section
open Finset Filter Topology Selection.Midpoint

namespace Selection.Clock

def probability (j : ℕ) (z : ℝ) := Real.exp (-z) * z^j / j.factorial

def count (k : ℕ) (z : ℝ) :=
  (k:ℝ) - ∑ j ∈ range k, probability j z * ((k:ℝ)-j)

private theorem bin_const (n : ℕ) (p c : ℝ) :
    binExpectation n p (fun _ => c) = c := by
  induction n with
  | zero => simp [binExpectation,binMass]
  | succ n ih => rw [bin_rec,ih]; ring

theorem shortfall {k n : ℕ} (hn : k ≤ n) (p : ℝ) :
    binCount n k p = (k:ℝ) - ∑ j ∈ range k, binMass n j p * ((k:ℝ)-j) := by
  have htotal : (k:ℝ) = ∑ j ∈ range (n+1), binMass n j p * k :=
    (bin_const n p k).symm
  apply eq_sub_iff_add_eq.mpr
  unfold binCount binExpectation
  conv_rhs => rw [htotal]
  rw [← sum_range_add_sum_Ico _ (show k ≤ n+1 by omega)]
  conv_rhs => rw [← sum_range_add_sum_Ico _ (show k ≤ n+1 by omega)]
  rw [add_right_comm, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [min_eq_right (mem_range.mp hi).le]
    ring
  · apply sum_congr rfl
    intro i hi
    simp only [min_eq_left (mem_Ico.mp hi).1]

private theorem mass_step {n j : ℕ} (hj : j < n) (z : ℝ) (hp : z/n < 1) :
    binMass n (j+1) (z/n) = binMass n j (z/n) *
      ((z-j*(z/n))/(((j:ℝ)+1)*(1-z/n))) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv := sub_pos.mpr hp
  have hc : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  have hnum : z-j*(z/n) = ((n:ℝ)-j)*(z/n) := by
    rw [sub_mul,mul_div_cancel₀ _ hn.ne']
  rw [hnum]
  generalize z/(n:ℝ) = p at hv ⊢
  unfold binMass
  rw [pow_succ p,show n-j=n-(j+1)+1 by omega,pow_succ (1-p)]
  field_simp
  linear_combination p^j * p * hc

theorem probability_limit (j : ℕ) (z : ℝ) :
    Tendsto (fun n : ℕ => binMass n j (z/n)) atTop (𝓝 (probability j z)) := by
  have ht : Tendsto (fun n : ℕ => z/n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  induction j with
  | zero =>
    simpa only [binMass, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, tsub_zero, probability, mul_one, Nat.factorial_zero,div_one,
      neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-z)
  | succ j ih =>
    have hnum := (ht.const_mul (j:ℝ)).const_sub z
    have hden := (ht.const_sub 1).const_mul ((j:ℝ)+1)
    have he := ih.mul (hnum.div hden (by simp; positivity))
    have hstep : probability j z * ((z-j*0) / (((j:ℝ)+1)*(1-0))) =
        probability (j+1) z := by
      unfold probability
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp
      ring
    rw [hstep] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (j+1),ht.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hp
    exact (mass_step (by omega : j<n) z hp).symm

theorem count_limit (k : ℕ) (z : ℝ) :
    Tendsto (fun n : ℕ => binCount n k (z/n)) atTop (𝓝 (count k z)) := by
  have ht := tendsto_finsetSum (range k)
    (fun j _ => (probability_limit j z).mul_const ((k:ℝ)-j))
  apply (ht.const_sub (k:ℝ)).congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (shortfall hn _).symm

end Selection.Clock
