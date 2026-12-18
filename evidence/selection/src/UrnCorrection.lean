import UrnTime

/-!
# The correction for unused time

An independent count replaces the manuscript's pairing argument.
The part of the conditional mean omitted by counting only excess
successes is a half-sum for a subset with one additional mark.
-/

open Finset
noncomputable section
namespace SelectionUrn

/-- With an odd total, swapping the two halves exchanges the two
strict majorities. There is no tie. -/
theorem odd_split (n k : ℕ) :
    2 * (∑ d ∈ range (k+1), n.choose (k+d+1) * n.choose (k-d)) =
      (2*n).choose (2*k+1) := by
  have hv := split_choose n n (2*k+1)
  rw [← two_mul, show 2*k+1+1 = k+1+(k+1) by omega, sum_range_add] at hv
  let u := fun d : ℕ => n.choose (k+d+1) * n.choose (k-d)
  have hl : (∑ j ∈ range (k+1), n.choose j * n.choose (2*k+1-j)) =
      ∑ d ∈ range (k+1), u d := by
    rw [← sum_range_reflect (fun j => n.choose j * n.choose (2*k+1-j)) (k+1)]
    apply sum_congr rfl
    intro d hd
    have : d ≤ k := Nat.le_of_lt_succ (mem_range.mp hd)
    dsimp only [u]
    rw [show k+1-1-d=k-d by omega, show 2*k+1-(k-d)=k+d+1 by omega, mul_comm]
  have hr : (∑ j ∈ range (k+1), n.choose (k+1+j) * n.choose (2*k+1-(k+1+j))) =
      ∑ d ∈ range (k+1), u d := by
    apply sum_congr rfl
    intro d _
    dsimp only [u]
    rw [show k+1+d=k+d+1 by omega, show 2*k+1-(k+d+1)=k-d by omega]
  rw [hl, hr, ← two_mul] at hv
  exact hv

/-- The term (n-j)/(j+1) on S=j≥k has a strictly positive expectation
when k<n. -/
theorem omitted_exact {n k : ℕ} (h : k ≤ n) :
    ∑ d ∈ range (k+1), ((n:ℝ)-k-d) / (k+d+1:ℝ) * tailMass n k d =
      (n-k:ℝ)/(2*k+1:ℝ) := by
  have hs : ∀ d ∈ range (k+1),
      ((n:ℝ)-k-d) / (k+d+1:ℝ) * tailMass n k d =
      (n.choose (k+d+1):ℝ) * n.choose (k-d) / (2*n).choose (2*k) := by
    intro d hd
    have hc := step_choose n (k+d)
    rw [Nat.cast_add, ← sub_sub] at hc
    rw [tailMass_def (Nat.le_of_lt_succ (mem_range.mp hd))]
    calc
      _ = (((n:ℝ)-k-d) * n.choose (k+d)) * n.choose (k-d) /
          ((k+d+1:ℝ) * (2*n).choose (2*k)) := by rw [div_mul_div_comm]; ring
      _ = _ := by rw [← hc]; field_simp
  have ho : 2 * (∑ d ∈ range (k+1), (n.choose (k+d+1):ℝ) * n.choose (k-d)) =
      ((2*n).choose (2*k+1):ℝ) := by exact_mod_cast odd_split n k
  have hc := step_choose (2*n) (2*k)
  push_cast at hc
  rw [← ho] at hc
  have hp : (0:ℝ) < (2*n).choose (2*k) :=
    by exact_mod_cast Nat.choose_pos (by omega : 2*k ≤ 2*n)
  rw [sum_congr rfl hs, ← sum_div]
  field_simp
  linear_combination hc / 2

/-- This is the exact difference between unused time and the erroneous
formula that counted only excess marks divided by j+1. -/
theorem conditional_gap {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    unused n k -
      (∑ d ∈ range (k+1), ((n:ℝ)+1) * d / (k+d+1:ℝ) * tailMass n k d) =
      (n-k:ℝ)/(2*k+1:ℝ) := by
  rw [unused_conditional hk, ← omitted_exact h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  field_simp
  ring

theorem unused_exact {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    unused n k = (n-k:ℝ) * (countProb n k k + 1/(2*k+1:ℝ)) / 2 := by
  have hu : unused n k =
      (n-k:ℝ) * (∑ d ∈ range (k+1), tailMass n k d) -
      k * ((n-k:ℝ)/(2*k+1:ℝ)) := by
    rw [unused_conditional hk, ← omitted_exact h, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    field_simp
    ring
  have ht := tailMass_sum h
  rw [hu, show (∑ d ∈ range (k+1), tailMass n k d) =
      (1 + countProb n k k) / 2 by linarith]
  field_simp
  ring

/-- (U1). The expectation D is taken on the full position law, and
U is the positive part on the hypergeometric count law. -/
theorem timing_U1 {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    (k:ℝ)/n * unused n k =
      excess n k + scaleSq n k / (2 * (2*k+1:ℝ)) := by
  rw [excess_exact (by omega) h, unused_exact hk h]
  have hn : 0 < n := by omega
  unfold scaleSq
  field_simp

/-- Even if S=k, the last success need not be at time n. -/
theorem timing_strict {n k : ℕ} (hk : 0 < k) (h : k < n) :
    excess n k < (k:ℝ)/n * unused n k := by
  rw [timing_U1 hk h.le]
  have h' : (0:ℝ) < (n-k:ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have hn : 0 < n := by omega
  unfold scaleSq
  exact lt_add_of_pos_right _ (by positivity)

end SelectionUrn
