import UrnCorrection
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bounding the central mass

The two elementary estimates use consecutive central binomial ratios
and the finite lower Wallis bound. No asymptotics are required.
-/

open Real
noncomputable section
namespace SelectionUrn

/-- Two ways of choosing the marked tickets and the half-way cut. -/
theorem central_product {n k : ℕ} (h : k ≤ n) :
    n.centralBinom * n.choose k * n.choose k =
    (2*n).choose (2*k) * k.centralBinom * (n-k).centralBinom := by
  simp only [Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.choose_mul h,
      Nat.choose_mul (by omega : k ≤ 2*k), show 2*k-k=k by omega]
  have hv := Nat.choose_mul (n := 2*n-k) h
  rw [show 2*n-k-k=2*(n-k) by omega] at hv
  have hs := Nat.choose_symm (by omega : n ≤ 2*n-k)
  rw [show 2*n-k-n=n-k by omega] at hs
  rw [mul_assoc, mul_assoc _ ((2*n-k).choose k), hs, hv]

theorem countProb_center {n k : ℕ} (h : k ≤ n) :
    countProb n k k =
      (k.centralBinom:ℝ) * (n-k).centralBinom / n.centralBinom := by
  have hn : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hk : (0:ℝ) < (2*n).choose (2*k) :=
    by exact_mod_cast Nat.choose_pos (by omega : 2*k ≤ 2*n)
  have hc : (n.centralBinom:ℝ) * n.choose k * n.choose k =
      (2*n).choose (2*k) * (k.centralBinom:ℝ) * (n-k).centralBinom :=
    by exact_mod_cast central_product h
  unfold countProb
  rw [show 2*k-k=k by omega, div_eq_div_iff hk.ne' hn.ne']
  linear_combination hc

/-- Square of the normalized central coefficient, without the π factor. -/
def centralWeight (j : ℕ) : ℝ :=
  (j:ℝ) * (j.centralBinom:ℝ)^2 / 16^j

theorem centralWeight_nonneg (j : ℕ) : 0 ≤ centralWeight j := by
  unfold centralWeight
  positivity

theorem centralWeight_pos {j : ℕ} (h : 0 < j) : 0 < centralWeight j := by
  unfold centralWeight
  have := Nat.centralBinom_pos j
  positivity

theorem centralWeight_mono : Monotone centralWeight := by
  apply monotone_nat_of_le_succ
  intro j
  have hj : ((j:ℝ)+1) * (j+1).centralBinom =
      2 * (2*(j:ℝ)+1) * j.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold centralWeight
  rw [Nat.cast_add, Nat.cast_one, pow_succ (16:ℝ)]
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < j+1)
  calc
    _ ≤ (2 * (2*(j:ℝ)+1) * j.centralBinom)^2 := by
      have hs := sq_nonneg (j.centralBinom:ℝ)
      linarith only [hs]
    _ = _ := by rw [← hj]; ring

theorem centralWeight_pi (j : ℕ) : π * centralWeight j ≤ 1 := by
  have h := Real.Wallis.le_W j
  have hf : ((2*j).factorial:ℝ) = j.centralBinom * (j.factorial:ℝ) * j.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hf := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2*j)
    rw [show 2*j-j=j by omega] at hf
    exact_mod_cast hf.symm
  have hp := Nat.factorial_pos j
  have hc := Nat.centralBinom_pos j
  rw [Real.Wallis.W_eq_factorial_ratio, hf, pow_mul, show (2:ℝ)^4=16 by norm_num] at h
  field_simp at h
  unfold centralWeight
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4 * ((j:ℝ)+1))
  have hpos : 0 ≤ π * (j.centralBinom:ℝ)^2 := by positivity
  linarith only [hpos, h]

end SelectionUrn
