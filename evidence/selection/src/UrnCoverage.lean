import UrnSpending
import UrnBound

/-!
# Coverage at a reward layer

Given the current count, an independent uniform rank falls in both
the top p and top cutoff fractions with probability min p cutoff.
The expectations below take this one-step formula as the layer payoff.
-/

open Finset Real
noncomputable section
namespace SelectionUrn

def fullCoverage (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ s ∈ range n, urnAvg n k s (fun j => min (urnCut n k s j) p)

def actualCoverage (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ s ∈ range n, urnAvg n k s (fun j => if k ≤ j then 0 else min (urnCut n k s j) p)

theorem cost_eq (n k : ℕ) (p : ℝ) :
    fullCoverage n k p - actualCoverage n k p =
      ∑ s ∈ range n, urnAvg n k s (fun j => if k ≤ j then min (urnCut n k s j) p else 0) := by
  rw [fullCoverage, actualCoverage, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  unfold urnAvg
  rw [← avg_sub]
  congr 1
  funext j
  split <;> simp

theorem cost_le_excess {n k : ℕ} (h : k ≤ n) (p : ℝ) :
    fullCoverage n k p - actualCoverage n k p ≤ excess n k := by
  rw [cost_eq, ← extra_hits_total h]
  apply sum_le_sum
  intro s _
  apply avg_le
  intro j _ _
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem cost_le_time {n k : ℕ} (hk : 0 < k) (h : k ≤ n) (p : ℝ) :
    fullCoverage n k p - actualCoverage n k p ≤ p * unused n k := by
  rw [cost_eq, ← spent_total hk h, mul_sum]
  apply sum_le_sum
  intro s _
  unfold spent urnAvg
  rw [← avg_mul]
  apply avg_le
  intro j _ _
  split
  · simpa only [mul_one] using min_le_right (urnCut n k s j) p
  · simp

theorem cost_le_scaled_time {n k : ℕ} (hk : 0 < k) (h : k ≤ n) (p : ℝ) :
    fullCoverage n k p - actualCoverage n k p ≤
      (k:ℝ)/n * unused n k * min 1 (p / ((k:ℝ)/n)) := by
  have hn : 0 < n := by omega
  rcases le_total 1 (p / ((k:ℝ)/n)) with hp | hp
  · rw [min_eq_left hp, mul_one, timing_U1 hk h]
    exact (cost_le_excess h p).trans (le_add_of_nonneg_right
      (div_nonneg (scaleSq_nonneg h) (by positivity)))
  · rw [min_eq_right hp]
    convert cost_le_time hk h p using 1
    field_simp

/-- The policy's loss due to exhaustion only. Both count and timing
bounds matter because p ranges over the whole unit interval. -/
theorem exhaustion_cost {n k : ℕ} (hk : 0 < k) (h : k ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    fullCoverage n k p - actualCoverage n k p ≤
      (0.2821 * √(scaleSq n k) + scaleSq n k / (4*k:ℝ)) *
        min 1 (p / ((k:ℝ)/n)) := by
  refine (cost_le_scaled_time hk h p).trans (mul_le_mul_of_nonneg_right
    (unused_bound hk h) ?_)
  exact le_min zero_le_one (by positivity)

/-- Even the path with all earlier ranks successful respects this floor. -/
theorem cutoff_floor {n k s j : ℕ} (h : k ≤ n) (hs : s < n) (hj : j ≤ s) :
    2 * ((k:ℝ)/n) - 1 ≤ urnCut n k s j := by
  have hn : 0 < n := by omega
  have hs' : (s:ℝ) ≤ n := by exact_mod_cast hs.le
  have hj' : (j:ℝ) ≤ s := by exact_mod_cast hj
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast h
  have hd : (0:ℝ) < 2*n-(s:ℝ) := by linarith [show (0:ℝ) < n by positivity]
  unfold urnCut cutoff
  push_cast
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hk'),
    mul_nonneg (sub_nonneg.mpr hj') (Nat.cast_nonneg (α := ℝ) n)]

theorem coverage_floor {n k : ℕ} (h : k ≤ n) {p : ℝ} (hp : p ≤ 2 * ((k:ℝ)/n) - 1) :
    fullCoverage n k p = (n:ℝ)*p := by
  have hs : ∀ s ∈ range n, urnAvg n k s (fun j => min (urnCut n k s j) p) = p := by
    intro s hs
    have ht : s < n := mem_range.mp hs
    calc
      _ = urnAvg n k s (fun _ => p) := by
        apply sum_congr rfl
        intro j hj
        by_cases hz : prefixMass (2*n) (2*k) s j = 0
        · simp [hz]
        · have hjs := (cutoff_support (by omega : s < 2*n)
            (Nat.le_of_lt_succ (mem_range.mp hj)) hz).1
          simp only [min_eq_right (hp.trans (cutoff_floor h ht hjs))]
      _ = p := avg_const (by omega) (by omega) p
  unfold fullCoverage
  rw [sum_congr rfl hs, sum_const, card_range, nsmul_eq_mul]

end SelectionUrn
