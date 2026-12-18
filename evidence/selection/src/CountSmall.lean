import CountConstants

/-!
# Explicit comparison for the first three capacities
-/
open Real
noncomputable section
namespace SelectionCounts

private theorem small_constants {n k : ℕ} (hk : 0 < k) (h : k < n) {S : ℝ}
    (hs : 0 < S) (he : S^2 ≤ 1-((k:ℝ)/(k+2))^2) :
    low n k ≤ ((k:ℝ)/(k+2))/((1+S)*2.506) *
      (1+((1+S)/S * inset k 1)*(1/k))/(1+gain k*(1/k)) := by
  have hp := gain_pos hk
  have ha : frac n k ≤ (k:ℝ)/(k+2) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (width_lt h)
  obtain ⟨hc,hz⟩ := constants hk h ha hs he (by positivity) (le_refl (k:ℝ))
    le_rfl (show 1 ≤ (↑(n-k):ℝ) by exact_mod_cast (by omega : 1 ≤ n-k))
  have hn := extra_pos hk h
  rw [low,mesh_sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul hc (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (by positivity)))
    (by positivity) (by positivity)

theorem first_three {n k : ℕ} (hk : 0 < k) (hk' : k < 4) (h : k < n) :
    low n k < 0.190 := by
  rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
  · refine (small_constants hk h (by norm_num : 0 < (0.942:ℝ)) (by norm_num)).trans_lt ?_
    norm_num [inset,gain]
  · refine (small_constants hk h (by norm_num : 0 < (0.866:ℝ)) (by norm_num)).trans_lt ?_
    norm_num [inset,gain]
  · refine (small_constants hk h (by norm_num : 0 < (0.800:ℝ)) (by norm_num)).trans_lt ?_
    norm_num [inset,gain]

theorem mesh_large {k : ℕ} (hk : 4 ≤ k) : mesh k ≤ 1/2 := by
  have hp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (2:ℝ) ≤ √k :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hp])
  exact one_div_le_one_div_of_le (by norm_num) hs

theorem mesh_le_one {k : ℕ} (hk : 0 < k) : mesh k ≤ 1 := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (1:ℝ) ≤ √k :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hp])
  exact (div_le_one (by positivity)).mpr hs

theorem mesh_small {k : ℕ} (hk : 0 < k) (hk' : k < 4) : 0.577 < mesh k := by
  have hp : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)
  rw [mesh,lt_div_iff₀ (by positivity)]
  nlinarith only [hp,hs]

end SelectionCounts
