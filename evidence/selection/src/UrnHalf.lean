import UrnCore

/-!
A uniform 2k-subset of 2n ticket positions. The mass function is
written with the two groups of n positions kept separate.
-/
open Finset

noncomputable section

namespace SelectionUrn

/-- Mass of the event that j marks occur in the first n positions.
The domain of summation is j = 0,...,2k. -/
def countProb (n k j : ℕ) : ℝ :=
  (n.choose j : ℝ) * n.choose (2*k-j) / (2*n).choose (2*k)

theorem countProb_nonneg (n k j : ℕ) : 0 ≤ countProb n k j := by
  unfold countProb
  positivity

theorem countProb_total {n k : ℕ} (h : k ≤ n) :
    ∑ j ∈ range (2*k+1), countProb n k j = 1 := by
  simp only [countProb, ← sum_div, ← Nat.cast_mul, ← Nat.cast_sum,
      split_choose, ← two_mul]
  exact div_self (by exact_mod_cast (Nat.choose_pos (by omega : 2*k ≤ 2*n)).ne')

theorem countProb_reflect {n k j : ℕ} (h : j ≤ 2*k) :
    countProb n k (2*k-j) = countProb n k j := by
  unfold countProb
  rw [Nat.sub_sub_self h, mul_comm]

theorem countProb_zero {n k j : ℕ} (h : n < j) :
    countProb n k j = 0 := by
  simp [countProb, Nat.choose_eq_zero_of_lt h]

/-- Right half of the distribution, extended by zero after all marks. -/
def tailMass (n k d : ℕ) : ℝ :=
  if d ≤ k then countProb n k (k+d) else 0

theorem tailMass_def {n k d : ℕ} (h : d ≤ k) :
    tailMass n k d =
    (n.choose (k+d) : ℝ) * n.choose (k-d) / (2*n).choose (2*k) := by
  simp [tailMass, h, countProb, show 2*k-(k+d) = k-d by omega]

@[simp] theorem tailMass_center (n k : ℕ) :
    tailMass n k 0 = countProb n k k := by simp [tailMass]

@[simp] theorem tailMass_end (n k : ℕ) :
    tailMass n k (k+1) = 0 := by simp [tailMass]

theorem upper_sum {n k : ℕ} (v : ℕ → ℝ) (h : ∀ j < k, v j = 0) :
    (∑ j ∈ range (2*k+1), v j * countProb n k j) =
        ∑ d ∈ range (k+1), v (k+d) * tailMass n k d := by
  rw [show 2*k+1 = k+(k+1) by omega, sum_range_add]
  have hz : (∑ j ∈ range k, v j * countProb n k j) = 0 :=
    sum_eq_zero (fun j hj => by rw [h j (mem_range.mp hj), zero_mul])
  rw [hz, zero_add]
  apply sum_congr rfl
  intro d hd
  simp [tailMass, show d ≤ k from Nat.le_of_lt_succ (mem_range.mp hd)]

theorem tailMass_sum {n k : ℕ} (h : k ≤ n) :
    2 * ∑ d ∈ range (k+1), tailMass n k d = 1 + countProb n k k := by
  have hn := countProb_total h
  rw [show 2*k+1 = k+(k+1) by omega, sum_range_add] at hn
  have hr : ∑ j ∈ range k, countProb n k j =
      ∑ d ∈ range k, countProb n k (k+(d+1)) := by
    rw [← sum_range_reflect (countProb n k) k]
    apply sum_congr rfl
    intro d hd
    have : d < k := mem_range.mp hd
    rw [show k-1-d=2*k-(k+(d+1)) by omega, countProb_reflect (by omega)]
  have ht : (∑ d ∈ range (k+1), tailMass n k d) =
      ∑ d ∈ range (k+1), countProb n k (k+d) := by
    apply sum_congr rfl
    intro d hd
    simp [tailMass, show d ≤ k from Nat.le_of_lt_succ (mem_range.mp hd)]
  rw [ht]
  rw [hr, sum_range_succ' (fun d => countProb n k (k+d)), Nat.add_zero] at hn
  rw [sum_range_succ' (fun d => countProb n k (k+d)), Nat.add_zero]
  linarith

/-- Includes the zero at the edge of support. -/
theorem step_choose (n j : ℕ) :
    ((j : ℝ)+1) * n.choose (j+1) = ((n : ℝ)-j) * n.choose j := by
  by_cases h : j ≤ n
  · rw [mul_comm, mul_comm ((n:ℝ)-j), ← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq n j
  · simp [Nat.choose_eq_zero_of_lt (show n < j by omega),
          Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]

/-- Successive probabilities at deviations d and d+1. -/
theorem tailMass_step {n k : ℕ} (_h : k ≤ n) (d : ℕ) :
    ((k:ℝ)+d+1) * (n-k+d+1 : ℝ) * tailMass n k (d+1) =
        ((k:ℝ)-d) * (n-k-d : ℝ) * tailMass n k d := by
  by_cases hd : d < k
  · have hu := step_choose n (k+d)
    have hv := step_choose n (k-d-1)
    rw [show k-d-1+1=k-d by omega, Nat.cast_sub (by omega : 1 ≤ k-d),
        Nat.cast_sub (by omega : d ≤ k), Nat.cast_one] at hv
    rw [show (k:ℝ) - d - 1 + 1 = (k:ℝ) - d by ring,
        show (n:ℝ) - ((k:ℝ) - d - 1) = (n-k+d+1 : ℝ) by ring] at hv
    rw [Nat.cast_add, show (n:ℝ)-((k:ℝ)+d) = (n-k-d : ℝ) by ring] at hu
    rw [tailMass_def (by omega : d+1 ≤ k), tailMass_def hd.le,
        show k+(d+1)=k+d+1 by omega, show k-(d+1)=k-d-1 by omega]
    calc
      _ = (((k:ℝ)+d+1) * n.choose (k+d+1)) *
          ((n-k+d+1 : ℝ) * n.choose (k-d-1)) / (2*n).choose (2*k) := by ring
      _ = _ := by rw [hu, ← hv]; ring
  · by_cases he : d=k
    · subst d
      simp
    · simp [tailMass, show ¬ d ≤ k by omega, show ¬ d+1 ≤ k by omega]

end SelectionUrn

