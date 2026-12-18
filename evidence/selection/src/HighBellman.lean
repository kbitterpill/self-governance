import FiniteGuarantee
import UrnAnalytic

/-!
# A threshold step for arbitrary finite reward layers

A layer of probability p contributes min(q,p) to a top-q rule. The
Bellman marginal splits every layer into a lower part priced at q and
an upper part priced at p. This gives a direct upper bound on the
payoff of the rule plus its two continuation values, including ties.
-/

open Finset Real Selection.Midpoint
noncomputable section
namespace SelectionHigh

def reward (D : Layers) (q : ℝ) : ℝ :=
  D.layerSum (fun p => min q p)

theorem threshold_field (D : Layers) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) D.top)
    (q : ℝ) : reward D q ≤ q*d + D.field d := by
  have he : q*d = ∑ i ∈ range D.size, q * D.below i d := by
    rw [← mul_sum,D.below_sum hd]
  rw [reward,Layers.layerSum,he,Layers.field,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := D.below_mem (mem_range.mp hi) d
  have h1 := mul_le_mul_of_nonneg_right (min_le_left q (D.prob i)) hl
  have h2 := mul_le_mul_of_nonneg_right (min_le_right q (D.prob i)) (sub_nonneg.mpr hu)
  linarith only [h1,h2]

theorem threshold_step (D : Layers) (m j : ℕ) (q : ℝ) :
    reward D q + q*D.value m j + (1-q)*D.value m (j+1) ≤ D.value (m+1) (j+1) := by
  have hh := threshold_field D ((D.reservation_order m).1 j) q
  rw [D.update]
  unfold Layers.marginal at hh ⊢
  linarith only [hh]

/-- The rank-wise comparison transfers to the original label law,
without division by an expected payoff. -/
theorem weighted_compare {ι : Type*} [Fintype ι] (D : Law ι)
    {k n : ℕ} {c : ℝ} {C : ℝ → ℝ}
    (h : ∀ p ∈ Set.Icc (0:ℝ) 1, c * SelectionUrn.Beta.benchmark n k p ≤ C p)
    (hv : D.layers.layerSum C ≤ D.layers.value n k) :
    c * D.prophet n k ≤ D.online n k := by
  rw [D.prophet_layers,D.online_eq]
  refine le_trans ?_ hv
  rw [Layers.layerSum,Layers.layerSum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ (D.layers.rank i (mem_range.mp hi)))
    (D.layers.nonneg i (mem_range.mp hi))

end SelectionHigh
