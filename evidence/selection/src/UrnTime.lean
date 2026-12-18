import UrnExcess

/-!
Unused time, computed by locating the k-th mark in all 2n positions,
and by conditioning on the number of marks in the first half.
-/

open Finset
noncomputable section
namespace SelectionUrn

/-- The index t denotes the (one-based) position t+1. The maximum
implements the positive part, including marks in the second half. -/
def unused (n k : ℕ) : ℝ :=
  ∑ t ∈ range (2*n), max ((n:ℝ)-((t:ℝ)+1)) 0 * orderProb (2*n) (k-1) k t

theorem unused_nonneg (n k : ℕ) : 0 ≤ unused n k :=
  sum_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) (orderProb_nonneg _ _ _ _))

theorem kth_total {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    ∑ t ∈ range (2*n), orderProb (2*n) (k-1) k t = 1 :=
  orderProb_total (by omega)

theorem kth_mean {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    ∑ t ∈ range (2*n), ((t:ℝ)+1) * orderProb (2*n) (k-1) k t =
      k * (2*n+1:ℝ) / (2*k+1:ℝ) := by
  rw [orderProb_mean (by omega), Nat.cast_sub hk, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For t<n, split the positions after the k-th mark into those
before and after the half-time cut. Terms with k+d>n vanish. -/
theorem kth_mix {n k t : ℕ} (hk : 0 < k) (ht : t < n) :
    orderProb (2*n) (k-1) k t =
      ∑ d ∈ range (k+1), orderProb n (k-1) d t * tailMass n k d := by
  have aux := split_choose (n-1-t) n k
  rw [show n-1-t+n=2*n-1-t by omega] at aux
  unfold orderProb
  simp only [orderCount, show k-1+k+1=2*k by omega, ← aux, Nat.cast_mul,
             Nat.cast_sum, mul_sum, sum_div]
  apply sum_congr rfl
  intro d hd
  rw [tailMass_def (Nat.le_of_lt_succ (mem_range.mp hd)),
      show k-1+d+1=k+d by omega]
  by_cases h : k+d ≤ n
  · have hp : (0:ℝ) < n.choose (k+d) := by exact_mod_cast Nat.choose_pos h
    field_simp
  · by_cases htk : k-1 ≤ t
    · simp [Nat.choose_eq_zero_of_lt (by omega : n-1-t < d)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : t < k-1)]

theorem unused_truncate (n k : ℕ) :
    unused n k =
      ∑ t ∈ range n, ((n:ℝ)-((t:ℝ)+1)) * orderProb (2*n) (k-1) k t := by
  unfold unused
  rw [show 2*n = n+n by omega, sum_range_add]
  have hz : ∀ t : ℕ, max ((n:ℝ)-((↑(n+t):ℝ)+1)) 0 = 0 := by
    intro t
    rw [Nat.cast_add]
    exact max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) t])
  simp only [hz, zero_mul, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro t ht
  rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp ht : t+1 ≤ n)))]

/-- The full conditional expression on S=k+d, with its residual term
still present when d=0. -/
theorem unused_conditional {n k : ℕ} (hk : 0 < k) :
    unused n k =
      ∑ d ∈ range (k+1),
        ((n:ℝ) - k * (n+1:ℝ) / (k+d+1:ℝ)) * tailMass n k d := by
  rw [unused_truncate]
  have hmix : ∀ t ∈ range n,
      ((n:ℝ)-((t:ℝ)+1)) * orderProb (2*n) (k-1) k t =
      ∑ d ∈ range (k+1), ((n:ℝ)-((t:ℝ)+1)) * orderProb n (k-1) d t *
        tailMass n k d := by
    intro t ht
    rw [kth_mix hk (mem_range.mp ht), mul_sum]
    simp only [mul_assoc]
  rw [sum_congr rfl hmix, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_mul]
  by_cases h : k+d ≤ n
  · simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [orderProb_total (by omega), orderProb_mean (by omega),
        Nat.cast_sub hk, Nat.cast_one]
    ring
  · have hz : tailMass n k d = 0 := by
      unfold tailMass
      split
      · exact countProb_zero (by omega)
      · rfl
    rw [hz, mul_zero, mul_zero]

end SelectionUrn
