import UrnHalf

/-!
The mean positive excess in the first half. The telescoping proof is
valid right up to the support boundary, including the case k = n.
-/

open Finset
noncomputable section
namespace SelectionUrn

/-- The expected number of marked tickets above the available capacity. -/
def excess (n k : ℕ) : ℝ :=
  ∑ j ∈ range (2*k+1), max ((j:ℝ)-k) 0 * countProb n k j

/-- The manuscript's σ². -/
def scaleSq (n k : ℕ) : ℝ := (k:ℝ)*(n-k:ℝ)/n

theorem excess_nonneg (n k : ℕ) : 0 ≤ excess n k :=
  sum_nonneg (fun j _ => mul_nonneg (le_max_right _ _) (countProb_nonneg n k j))

theorem excess_sum (n k : ℕ) :
    excess n k = ∑ d ∈ range (k+1), (d:ℝ) * tailMass n k d := by
  unfold excess
  rw [upper_sum (fun j => max ((j:ℝ)-k) 0)]
  · apply sum_congr rfl
    intro d _
    simp
  · intro j hj
    exact max_eq_right (sub_nonpos.mpr (by exact_mod_cast hj.le))

/-- The hypergeometric positive first moment is σ² times half the
central probability. This starts from the finite count distribution. -/
theorem excess_exact {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    excess n k = scaleSq n k / 2 * countProb n k k := by
  let g := fun d : ℕ => ((k:ℝ)+d) * (n-k+d:ℝ) * tailMass n k d
  have step (d : ℕ) : 2 * n * ((d:ℝ) * tailMass n k d) = g d - g (d+1) := by
    dsimp only [g]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc ((n:ℝ)-k),
        tailMass_step hk]
    ring
  have h : 2 * n * excess n k = (k:ℝ) * (n-k:ℝ) * countProb n k k := by
    rw [excess_sum, mul_sum, sum_congr rfl (fun d _ => step d), sum_range_sub']
    simp [g]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold scaleSq
  field_simp
  linear_combination h

end SelectionUrn
