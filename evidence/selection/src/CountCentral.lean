import CountMaximum
import CountRobbins

/-!
# Exact central ratios
-/
open Real Stirling
noncomputable section
namespace SelectionCounts

def spread (n k : ℕ) : ℝ := √(1-frac n k ^ 2)

theorem spread_pos {n k : ℕ} (hk : 0 < k) (h : k < n) :
    0 < spread n k := by
  have hp := frac_pos hk h
  have hf := frac_lt h
  exact Real.sqrt_pos_of_pos (by nlinarith)

theorem spread_sq {n k : ℕ} (hk : 0 < k) (h : k < n) :
    spread n k ^ 2 = 1-frac n k ^ 2 := by
  have hp := frac_pos hk h
  have hf := frac_lt h
  exact Real.sq_sqrt (by nlinarith)

theorem spread_lt {n k : ℕ} (hk : 0 < k) (h : k < n) : spread n k < 1 := by
  nlinarith only [spread_sq hk h,sq_pos_of_pos (frac_pos hk h)]

theorem spread_formula {n k : ℕ} (hk : 0 < k) (h : k < n) :
    spread n k ^ 2 = 4 * (↑(n-k):ℝ)*n / width n k ^ 2 := by
  have hm := width_pos h
  rw [spread_sq hk h, frac, Nat.cast_sub h.le]
  field_simp
  unfold width
  ring

theorem spread_mul {n k : ℕ} (hk : 0 < k) (h : k < n) :
    spread n k * √(2*↑(n-k):ℝ) = (1-frac n k)*√(2*n:ℝ) := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hs := spread_pos hk h
  have ha := sub_pos.mpr (frac_lt h)
  have hm := width_pos h
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,spread_formula hk h,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),frac,Nat.cast_sub h.le]
  field_simp
  unfold width
  ring

theorem rate_center {n k : ℕ} (h : k < n) :
    rate n k k = (k:ℝ)/n := by
  have hn : 0 < n := by omega
  rw [rate,width,sub_add_cancel]; field_simp

private theorem central_mass {n k : ℕ} (h : k < n) :
    mass n k (rate n k k) =
      n.choose k * ((k:ℝ)^k * (↑(n-k):ℝ)^(n-k)) / (n:ℝ)^n := by
  have hn : 0 < n := by omega
  have he : (1:ℝ)-(k:ℝ)/n = (↑(n-k):ℝ)/n := by rw [Nat.cast_sub h.le]; field_simp
  have hs : (n:ℝ)^k * (n:ℝ)^(n-k) = (n:ℝ)^n := by rw [← pow_add, Nat.add_sub_of_le h.le]
  rw [rate_center h,mass,he,div_pow,div_pow,← hs]
  field_simp

theorem pm_central {k : ℕ} (hk : 0 < k) :
    pm k k = 1/(√(2*k:ℝ)*stirlingSeq k) := by
  have hf := Nat.factorial_pos k
  have he : exp (-(k:ℝ)) = ((exp 1)^k)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul,mul_one]
  rw [pm,he,stirlingSeq,div_pow]
  field_simp

private theorem stir_form {j : ℕ} (hj : 0 < j) :
    stirlingSeq j = (j.factorial:ℝ) * (exp 1)^j / (√(2*j:ℝ)*(j:ℝ)^j) := by
  rw [stirlingSeq, div_pow]
  field_simp

theorem H_central {n k : ℕ} (hk : 0 < k) (h : k < n) :
    H n k k = spread n k * exp (corr n-corr (n-k)) := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hf : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h.le
  have he : (exp 1)^k * (exp 1)^(n-k) = (exp 1)^n := by
    rw [← pow_add, Nat.add_sub_of_le h.le]
  have hfr := Nat.factorial_pos (n-k)
  have hfk := Nat.factorial_pos k
  rw [H,scaled,central_mass h,pm_central hk,Real.exp_sub,corr_exp hn,corr_exp hr,
      stir_form hn,stir_form hk,stir_form hr]
  field_simp
  rw [← hf,← he]
  linear_combination -(n.choose k:ℝ) * k.factorial * (n-k).factorial *
    (exp 1)^k * (exp 1)^(n-k) * spread_mul hk h

end SelectionCounts
