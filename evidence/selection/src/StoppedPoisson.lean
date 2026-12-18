import StoppedMidpoint
import StoppedChords

/-!
# The unfinished paths

Normalize the Poisson mass at k using Stirling. Each backward step
contributes the exact factor 1-j/k, dominated by exp(-j/k). Translating
the centers by half a step permits a finite midpoint comparison.
-/

open Real Finset
noncomputable section
namespace SelectionStop

def normalizer : ℝ := √(2*π)

theorem normalizer_pos : 0 < normalizer := by unfold normalizer; positivity

theorem poisson_central {k : ℕ} (_hk : 0 < k) :
    normalizer * √k * poisson k k ≤ 1 := by
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he : exp (-(k:ℝ)) = ((exp 1)^k)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one]
  unfold poisson normalizer
  rw [← Real.sqrt_mul (by positivity), he, ← mul_div_assoc, div_le_one hf]
  refine le_trans (le_of_eq ?_) (Stirling.le_factorial_stirling k)
  rw [div_pow,div_eq_mul_inv]
  ring

theorem poisson_scale {k : ℕ} (hk : 0 < k) :
    normalizer * poisson k k ≤ mesh k := by
  rw [mesh, le_div_iff₀ (by positivity)]
  linarith only [poisson_central hk]

private theorem backward {k j : ℕ} (hj : j < k) :
    poisson k (k-(j+1)) = (1-(j:ℝ)/k) * poisson k (k-j) := by
  have hk : 0 < k := by omega
  have hx : 0 < (k:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have hf := Nat.factorial_pos (k-(j+1))
  have he : 1-(j:ℝ)/k = ((k:ℝ)-j)/k := by field_simp
  have hp : (k:ℝ)^(k-j) = (k:ℝ)^(k-(j+1))*k := by
    rw [← pow_succ,show k-(j+1)+1=k-j by omega]
  have ha : ((k-j).factorial:ℝ) = ((k:ℝ)-j) * (k-(j+1)).factorial := by
    have hs := Nat.factorial_succ (k-(j+1))
    rw [show k-(j+1)+1=k-j by omega] at hs
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast hs
  unfold poisson
  rw [hp,ha,he]
  field_simp

theorem poisson_tail {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    normalizer * poisson k (k-j) ≤
      mesh k * exp (-(j:ℝ)*((j:ℝ)-1)*(mesh k)^2/2) := by
  induction j with
  | zero => simpa using poisson_scale hk
  | succ j ih =>
    have hv : (j:ℝ) * (mesh k)^2 = (j:ℝ)/k := by rw [mesh_sq hk]; ring
    have hstep : 1-(j:ℝ)/k ≤ exp (-(j:ℝ)*(mesh k)^2) := by
      rw [neg_mul, hv]
      linarith only [Real.add_one_le_exp (-((j:ℝ)/k))]
    have hn : 0 ≤ normalizer * poisson k (k-j) :=
      mul_nonneg normalizer_pos.le (poisson_nonneg _ _)
    rw [backward (show j < k by omega), mul_left_comm]
    refine le_trans (mul_le_mul hstep (ih (by omega)) hn (Real.exp_pos _).le) (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 2
    ring

private theorem translated {k : ℕ} (hk : 0 < k) {j : ℕ} (hj : j < k) :
    normalizer * (exp (-tilt k*((j:ℝ)+1)) * poisson k (k-(j+1))) ≤
      shift (mesh k) * (mesh k * bell 2.7 1 (((j:ℝ)+1/2)*mesh k)) := by
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (poisson_tail hk (show j+1 ≤ k by omega))
    (Real.exp_pos _).le) (le_of_eq ?_)
  unfold shift bell tilt
  rw [mul_left_comm, mul_left_comm (exp _) (mesh k), ← Real.exp_add, ← Real.exp_add,
      Nat.cast_add, Nat.cast_one]
  congr 2
  ring

theorem missing_bound {k : ℕ} (hk : 4 ≤ k) :
    normalizer * missing k (tilt k) ≤ (1-0.94*mesh k)*0.332697 := by
  have hp : 0 < k := by omega
  have hx := (mesh_pos hp).le
  have he := shift_est hx (mesh_le_half hk)
  rw [missing,mul_sum]
  refine le_trans (sum_le_sum (fun j hj => translated hp (mem_range.mp hj))) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (midpoint_bound k hx) (by unfold shift; positivity)).trans
    (mul_le_mul_of_nonneg_right he (by norm_num))

end SelectionStop
