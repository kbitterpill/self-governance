import HighBellman

/-!
# From the finite urn process to the Bellman optimum

Use the full bookkeeping urn even after the slots have run out.
The continuation value in that region is zero. Before exhaustion,
the expected decrease in the continuation value pays for the current
reward. The one-step identity for the count law telescopes the result.
-/

open Finset Real Selection.Midpoint SelectionUrn
noncomputable section
namespace SelectionHigh

private def payoff (D : Layers) (n k s j : ℕ) :=
  if k ≤ j then 0 else reward D (urnCut n k s j)

private def continuation (D : Layers) (n k s j : ℕ) :=
  D.value (n-s) (k-j)

private def remaining (D : Layers) (n k s : ℕ) :=
  urnAvg n k s (continuation D n k s)

private theorem sum_layers (D : Layers) (n k s j : ℕ) :
    (∑ i ∈ range D.size, D.height i *
      (if k ≤ j then 0 else min (urnCut n k s j) (D.prob i))) =
      payoff D n k s j := by
  by_cases h : k ≤ j
  · simp [payoff,h]
  · simp only [payoff,if_neg h,reward,Layers.layerSum]

private theorem coverage_sum (D : Layers) (n k : ℕ) :
    D.layerSum (actualCoverage n k) =
      ∑ s ∈ range n, urnAvg n k s (payoff D n k s) := by
  unfold Layers.layerSum actualCoverage urnAvg avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [← mul_assoc, ← sum_mul, sum_layers]

private theorem state_step (D : Layers) {n s : ℕ} (hs : s < n) (k j : ℕ) :
    payoff D n k s j ≤
      continuation D n k s j - continuation D n k (s+1) j -
        (continuation D n k (s+1) (j+1) - continuation D n k (s+1) j) *
          urnCut n k s j := by
  unfold payoff continuation
  by_cases h : k ≤ j
  · simp [h,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : k ≤ j+1)]
  · rw [if_neg h,show k-j=k-(j+1)+1 by omega, show n-s=n-(s+1)+1 by omega]
    linarith only [threshold_step D (n-(s+1)) (k-(j+1)) (urnCut n k s j)]

private theorem expected_step (D : Layers) {n s : ℕ} (hs : s < n) (k : ℕ) :
    urnAvg n k s (payoff D n k s) ≤ remaining D n k s - remaining D n k (s+1) := by
  let f := continuation D n k (s+1)
  have ht := avg_step (K := 2*k) (by omega : s < 2*n) f
  have hu : avg (2*n) (2*k) s (payoff D n k s) ≤
      avg (2*n) (2*k) s (fun j => continuation D n k s j - f j -
        (f (j+1)-f j)*cutoff (2*n) (2*k) s j) :=
    avg_le (fun j _ _ => state_step D hs k j)
  rw [avg_sub,avg_sub,← ht] at hu
  unfold remaining urnAvg
  unfold f at hu
  linarith only [hu]

/-- Every finite layered instance dominates the reward computed from
the actual urn probabilities. No policy-implementability premise. -/
theorem urn_value (D : Layers) {n k : ℕ} (h : k ≤ n) :
    D.layerSum (actualCoverage n k) ≤ D.value n k := by
  rw [coverage_sum]
  refine le_trans (sum_le_sum (fun s hs => expected_step D (mem_range.mp hs) k)) ?_
  rw [sum_range_sub' (remaining D n k)]
  have hz : remaining D n k 0 = D.value n k := by
    rw [remaining,urnAvg,avg_zero (by omega),continuation]
    simp
  have he : remaining D n k n = 0 := by
    unfold remaining urnAvg avg
    simp [continuation]
  rw [hz,he,sub_zero]

/-- The stronger margin for three or more rejections. -/
theorem urn_strong {ι : Type*} [Fintype ι] (D : Law ι) {n k : ℕ}
    (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) {β : ℝ}
    (hb : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β+0.006/√k)*D.prophet n k ≤ D.online n k :=
  weighted_compare D (fun _ hp => analytic_margin hm hr hp hb)
    (urn_value D.layers (by omega))

theorem urn_common {ι : Type*} [Fintype ι] (D : Law ι) {n k : ℕ}
    (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) {β : ℝ}
    (hb : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β+0.004*√k/n)*D.prophet n k ≤ D.online n k :=
  weighted_compare D (fun _ hp => analytic_common_margin hm hr hp hb)
    (urn_value D.layers (by omega))

end SelectionHigh
