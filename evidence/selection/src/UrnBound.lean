import UrnCentral

/-!
# Explicit exhaustion estimates

The estimates here hold for every 1 ≤ k ≤ n. The proof uses the
finite Wallis inequality and no numerical approximation to the urn law.
-/

open Real
noncomputable section
namespace SelectionUrn

theorem scaleSq_nonneg {n k : ℕ} (h : k ≤ n) : 0 ≤ scaleSq n k := by
  have hr : (0:ℝ) ≤ (n-k:ℝ) := sub_nonneg.mpr (by exact_mod_cast h)
  unfold scaleSq
  positivity

theorem central_scale {n k : ℕ} (h : k ≤ n) :
    scaleSq n k * countProb n k k ^ 2 * centralWeight n =
      centralWeight k * centralWeight (n-k) := by
  by_cases hn : 0 < n
  · have hn' : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
    rw [countProb_center h]
    unfold scaleSq centralWeight
    rw [Nat.cast_sub h]
    have ht : (16:ℝ)^n = 16^k * 16^(n-k) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [ht]
    field_simp
  · have hz : n = 0 := by omega
    subst n
    have hz : k = 0 := by omega
    subst k
    simp [scaleSq, centralWeight]

theorem central_bound {n k : ℕ} (hn : 0 < n) (h : k ≤ n) :
    π * (scaleSq n k * countProb n k k ^ 2) ≤ 1 := by
  apply le_of_mul_le_mul_right _ (centralWeight_pos hn)
  rw [mul_assoc, central_scale h, mul_left_comm, one_mul]
  exact (mul_le_of_le_one_right (centralWeight_nonneg k)
    (centralWeight_pi (n-k))).trans (centralWeight_mono h)

/-- The exact manuscript constant from the finite hypergeometric law. -/
theorem excess_bound {n k : ℕ} (hn : 0 < n) (h : k ≤ n) :
    excess n k ≤ √(scaleSq n k) / (2*√π) := by
  rw [le_div_iff₀ (by positivity)]
  apply (Real.le_sqrt (mul_nonneg (excess_nonneg n k) (by positivity))
    (scaleSq_nonneg h)).mpr
  rw [excess_exact hn h, mul_pow, mul_pow 2, Real.sq_sqrt Real.pi_pos.le]
  have hs := mul_le_mul_of_nonneg_left (central_bound hn h) (scaleSq_nonneg h)
  linarith only [hs]

theorem pi_constant : 1 / (2*√π) ≤ (0.2821:ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have hr : (5000:ℝ) / 2821 ≤ √π :=
    (Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr (by linarith [Real.pi_gt_d6])
  linarith

/-- The cost entered into the scaled-loss estimate, before normalizing
by the benchmark. -/
theorem unused_bound {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    k/(n:ℝ) * unused n k ≤
      0.2821 * √(scaleSq n k) + scaleSq n k / (4*k:ℝ) := by
  rw [timing_U1 hk h]
  apply add_le_add
  · refine (excess_bound (by omega) h).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right pi_constant (Real.sqrt_nonneg _)
  · apply div_le_div_of_nonneg_left (scaleSq_nonneg h) (by positivity)
    linarith

end SelectionUrn
