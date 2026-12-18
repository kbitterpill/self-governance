import HighStatic

/-!
# The central binomial mass decreases at fixed rejection capacity

The comparison uses Bernoulli's inequality on the ratio of two
successive terms of (1+1/j)^j. All powers have natural exponents.
-/

open Real SelectionUrn
noncomputable section
namespace SelectionHigh

def expansion (j : ℕ) : ℝ := (((j:ℝ)+1)/j)^j

theorem expansion_pos {j : ℕ} (h : 0 < j) : 0 < expansion j := by
  unfold expansion
  positivity

private theorem expansion_step {j : ℕ} (hj : 0 < j) :
    expansion j ≤ expansion (j+1) := by
  have hh : -2 ≤ -(1/((j:ℝ)+1)^2) := by
    have hv : 1/((j:ℝ)+1)^2 ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have hb := one_add_mul_le_pow hh j
  have he : ((j:ℝ)+1+1)/((j:ℝ)+1) =
      (((j:ℝ)+1)/j)*(1+ -(1/((j:ℝ)+1)^2)) := by field_simp; ring
  have hq : 1 ≤ (1+(j:ℝ)* -(1/((j:ℝ)+1)^2))*(((j:ℝ)+1+1)/((j:ℝ)+1)) := by
    field_simp
    linarith
  have hr := hq.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold expansion
  rw [Nat.cast_add,Nat.cast_one,pow_succ _ j]
  calc
    _ ≤ (((j:ℝ)+1)/j)^j * ((1+ -(1/((j:ℝ)+1)^2))^j *
          (((j:ℝ)+1+1)/((j:ℝ)+1))) :=
      le_mul_of_one_le_right (by positivity) hr
    _ = _ := by rw [← mul_assoc,← mul_pow,← he]

theorem expansion_mono {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    expansion k ≤ expansion n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (expansion_step (by omega))

def central (n k : ℕ) := Beta.mass n k ((k:ℝ)/n)

theorem central_nonneg {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    0 ≤ central n k := by
  have hn : 0 < n := by omega
  have hv : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  have hu := sub_nonneg.mpr hv
  unfold central Beta.mass
  positivity

private theorem central_formula {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    central n k = (n.choose k:ℝ)*(k:ℝ)^k*(n-k:ℝ)^(n-k)/(n:ℝ)^n := by
  have hn : 0 < n := by omega
  have ht : (n:ℝ)^k*(n:ℝ)^(n-k)=(n:ℝ)^n := by rw [← pow_add,Nat.add_sub_of_le h]
  unfold central Beta.mass
  rw [show 1-(k:ℝ)/n=(n-k:ℝ)/n by field_simp,div_pow,div_pow,← ht]
  field_simp

theorem central_ratio {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    central (n+1) (k+1) * expansion n = central n k * expansion k := by
  have hn : 0 < n := by omega
  have hc : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [central_formula (by omega : 0 < k+1) (by omega),central_formula hk h,
    expansion,expansion,Nat.cast_add,Nat.cast_add,Nat.cast_one, Nat.add_sub_add_right,
    add_sub_add_right_eq_sub,pow_succ ((k:ℝ)+1),pow_succ ((n:ℝ)+1),
    div_pow,div_pow]
  field_simp
  linear_combination -(n-k:ℝ)^(n-k)*hc

theorem central_step {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    central (n+1) (k+1) ≤ central n k := by
  apply le_of_mul_le_mul_right _ (expansion_pos (hk.trans_le h))
  rw [central_ratio hk h]
  exact mul_le_mul_of_nonneg_left (expansion_mono hk h) (central_nonneg hk h)

theorem central_anti {k K : ℕ} (hk : 0 < k) (h : k ≤ K) (r : ℕ) :
    central (K+r) K ≤ central (k+r) k := by
  induction K,h using Nat.le_induction with
  | base => exact le_rfl
  | succ K _ ih =>
    rw [show K+1+r=K+r+1 by omega]
    exact (central_step (by omega) (by omega)).trans ih

theorem central_one {k : ℕ} (hk : 4 ≤ k) : central (k+1) k ≤ 0.4096 := by
  refine (central_anti (by norm_num : 0 < 4) hk 1).trans ?_
  norm_num [central,Beta.mass,Nat.choose]

theorem central_two {k : ℕ} (hk : 8 ≤ k) : central (k+2) k ≤ 0.301989888 := by
  refine (central_anti (by norm_num : 0 < 8) hk 2).trans ?_
  norm_num [central,Beta.mass,Nat.choose]

end SelectionHigh
