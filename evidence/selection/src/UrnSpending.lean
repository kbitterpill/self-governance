import UrnProcess

/-!
# Exhaustion on the finite process

Starting from the one-step law, compute the cumulative probability of
prior exhaustion and the expected number of further successes after it.
-/

open Finset
noncomputable section
namespace SelectionUrn

/-- Count law for the rule in the paper after s of the 2n draws. -/
abbrev urnAvg (n k s : ℕ) (f : ℕ → ℝ) := avg (2*n) (2*k) s f

abbrev urnCut (n k s : ℕ) := cutoff (2*n) (2*k) s

/-- Probability that all slots have been used by time s. -/
def spent (n k s : ℕ) : ℝ := urnAvg n k s (fun j => if k ≤ j then 1 else 0)

theorem spent_zero {n k : ℕ} (hk : 0 < k) (h : k ≤ n) : spent n k 0 = 0 := by
  unfold spent urnAvg
  rw [avg_zero (by omega)]
  simp [hk.ne']

/-- The first passage probability is the order statistic law at s+1. -/
theorem spent_step {n k s : ℕ} (hk : 0 < k) (hs : s < 2*n) :
    spent n k (s+1) - spent n k s = orderProb (2*n) (k-1) k s := by
  unfold spent urnAvg
  rw [avg_step hs, avg, sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
  · rw [if_pos (show k ≤ k-1+1 by omega), if_neg (show ¬k ≤ k-1 by omega),
        sub_zero, one_mul, hit_mass hs (by omega : k-1 < 2*k)]
    unfold orderProb orderCount
    rw [show 2*k-(k-1+1)=k by omega, show 2*n-(s+1)=2*n-1-s by omega,
        show k-1+k+1=2*k by omega, Nat.cast_mul]
  · intro j _ hj
    by_cases h : k ≤ j
    · simp [h, show k ≤ j+1 by omega]
    · simp [h, show ¬k ≤ j+1 by omega]

theorem spent_total {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    ∑ s ∈ range n, spent n k s = unused n k := by
  let g := fun s : ℕ => ((n:ℝ)-s) * spent n k s
  have hs : ∀ s ∈ range n, spent n k s =
      ((n:ℝ)-((s:ℝ)+1)) * orderProb (2*n) (k-1) k s + (g s - g (s+1)) := by
    intro s hs
    have hs' : s < n := mem_range.mp hs
    rw [← spent_step hk (by omega)]
    dsimp only [g]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [sum_congr rfl hs, sum_add_distrib, sum_range_sub', ← unused_truncate]
  simp [g, spent_zero hk h]

/-- Expected successes after all slots have gone, among the first n draws. -/
theorem extra_hits_total {n k : ℕ} (h : k ≤ n) :
    (∑ s ∈ range n, urnAvg n k s (fun j => if k ≤ j then urnCut n k s j else 0)) =
      excess n k := by
  let f := fun j : ℕ => max ((j:ℝ)-k) 0
  let g := fun s : ℕ => urnAvg n k s f
  have hs : ∀ s ∈ range n, urnAvg n k s (fun j => if k ≤ j then urnCut n k s j else 0) =
      g (s+1) - g s := by
    intro s hs
    have hs' : s < n := mem_range.mp hs
    unfold g urnAvg
    rw [avg_step (by omega : s < 2*n)]
    congr 1
    funext j
    dsimp only [f]
    by_cases hj : k ≤ j
    · rw [if_pos hj, max_eq_left (sub_nonneg.mpr (by exact_mod_cast (show k ≤ j+1 by omega))),
          max_eq_left (sub_nonneg.mpr (by exact_mod_cast hj)), Nat.cast_add, Nat.cast_one]
      unfold urnCut
      ring
    · rw [if_neg hj, max_eq_right (sub_nonpos.mpr (by exact_mod_cast (show j+1 ≤ k by omega))),
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast (show j ≤ k by omega)))]
      ring
  have hz : g 0 = 0 := by
    unfold g urnAvg
    rw [avg_zero (by omega)]
    simp [f]
  rw [sum_congr rfl hs, sum_range_sub, hz, sub_zero]
  simp only [g, urnAvg, avg, prefixMass_half, f, excess]

end SelectionUrn
