import LayerTransfer
import DecisionTree

/-!
# Transfer for arbitrary finite nonnegative i.i.d. reward laws

The Bellman recursion uses the actual supplied masses and labels.
The transformation to nested rank layers is performed internally.
-/
noncomputable section
open Finset

namespace Selection.Midpoint.Law

variable {ι : Type*} [Fintype ι] (D : Law ι)

/-- The upper-rank probability on the layer with lower endpoint
`level r`. Repeated rewards are combined here automatically. -/
def fraction (r : ℕ) := ∑ x, if D.level r < D.reward x then D.weight x else 0

theorem layerSum_eq (f : ℝ → ℝ) :
    D.layers.layerSum f = ∑ r ∈ range D.count,
      (D.level (r+1) - D.level r) * f (D.fraction r) := by
  unfold Layers.layerSum
  apply sum_congr rfl
  intro r hr
  rw [D.rank_eq (mem_range.mp hr), D.base_level]
  rfl

/-- The only coverage hypothesis about the continuous policy is an
upper bound by integrated intensity and occupancy. In particular C
may be exactly that integral. -/
theorem midpoint_bellman {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (U u : ℕ → ℝ → ℝ)
    (hcont : ∀ j < k, Continuous (U j))
    (hmono : ∀ j < k, Monotone (U j))
    (hbefore : ∀ j < k, ∀ t ≤ (0:ℝ), U j t = 0)
    (hafter : ∀ j < k, ∀ t ≥ (1:ℝ), U j t = U j 1)
    (horder : ∀ j < k, ∀ t, U j t ≤ if j = 0 then 1 else U (j-1) t)
    (hint : ∀ j < k, IntervalIntegrable (u j) MeasureTheory.volume 0 1)
    (hflow : ∀ j < k, ∀ t ∈ Set.Icc (0:ℝ) 1, (∫ s in (0:ℝ)..t, u j s) = U j t)
    (C : ℝ → ℝ) (hC : ∀ z ≥ (0:ℝ), C z ≤ continuousBound k U u z) :
    (∑ r ∈ range D.count, (D.level (r+1) - D.level r) *
      (D.fraction r*(k:ℝ)/2 + (1-D.fraction r/2)*
        C (D.fraction r*((n:ℝ)-(k:ℝ)/2)/(1-D.fraction r/2)))) ≤ D.online n k := by
  have h := D.layers.layer_transfer hk hn U u hcont hmono hbefore hafter
    horder hint hflow C hC
  rw [D.layerSum_eq, ← D.online_eq] at h
  exact h

theorem midpoint_optimum {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (P : Paths k) {C : ℝ → ℝ} (hC : ∀ z ≥ (0:ℝ), C z ≤ P.coverage z) :
    IsGreatest {v | D.attainable n k v} (D.online n k) ∧
    D.layers.layerSum (transferPayoff n k C) ≤ D.online n k := by
  refine ⟨D.online_greatest n k, ?_⟩
  rw [D.online_eq]
  exact D.layers.path_transfer hk hn P hC

#print axioms Selection.Midpoint.Layers.bellman
#print axioms Selection.Midpoint.Layers.certificate
#print axioms Selection.Midpoint.Layers.compare
#print axioms Selection.Midpoint.Law.online_greatest
#print axioms Selection.Midpoint.Law.midpoint_bellman
#print axioms Selection.Midpoint.Law.midpoint_optimum

end Selection.Midpoint.Law
