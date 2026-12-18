import BinomialCash

/-!
# Conditional comparison to the actual finite prophet

The continuous value assumption is for the one transformed instance.
The scalar inequalities comparing the two count curves are hypotheses.
Neither step requires a continuous policy uniformly optimal at every rank.
-/
noncomputable section
open Finset

namespace Selection.Midpoint

theorem bin_affine (n : ℕ) (p a : ℝ) :
    binExpectation n p (fun i => a + (i:ℝ)) = a + (n:ℝ)*p := by
  induction n generalizing a with
  | zero => simp [binExpectation, binMass]
  | succ n ih =>
    rw [bin_rec, ih, show (fun i : ℕ => a + ((i+1:ℕ):ℝ)) =
                          (fun i : ℕ => (a+1) + (i:ℝ)) by funext; push_cast; ring,
        ih]
    push_cast
    ring

theorem bin_le_mean (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    binCount n k p ≤ (n:ℝ)*p := by
  have h := bin_affine n p 0
  rw [zero_add] at h
  rw [← h]
  unfold binCount binExpectation
  apply sum_le_sum
  intro i _
  have hu : 0 ≤ binMass n i p := by
    have h₁ := hp.1
    have h₂ := sub_nonneg.mpr hp.2
    unfold binMass
    positivity
  apply mul_le_mul_of_nonneg_left _ hu
  change (↑(min k i) : ℝ) ≤ 0 + i
  rw [zero_add]
  exact Nat.cast_le.mpr (min_le_right _ _)

namespace Layers

variable (D : Layers)

/-- The transformed layers have nonnegative heights and nested rates. -/
theorem transformed_valid {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (∀ r < D.size, 0 ≤ D.height r*(1-D.prob r/2) ∧
      0 ≤ adjusted n k (D.prob r)) ∧
    (∀ r, r+1 < D.size →
      adjusted n k (D.prob (r+1)) ≤ adjusted n k (D.prob r)) := by
  have hL := scale_pos hk hn
  constructor
  · intro r hr
    have hp := D.rank r hr
    have hc : 0 < 1-D.prob r/2 := by linarith [hp.2]
    exact ⟨mul_nonneg (D.nonneg _ hr) hc.le, div_nonneg (mul_nonneg hp.1 hL.le) hc.le⟩
  · intro r hr
    have h₁ := D.rank r (by omega)
    have h₂ := D.rank (r+1) hr
    have hc₁ : 0 < 1-D.prob r/2 := by linarith [h₁.2]
    have hc₂ : 0 < 1-D.prob (r+1)/2 := by linarith [h₂.2]
    unfold adjusted
    apply (div_le_div_iff₀ hc₂ hc₁).mpr
    linarith only [mul_le_mul_of_nonneg_right (D.nested r hr) hL.le]

end Layers

namespace Law

variable {ι : Type*} [Fintype ι] (D : Law ι)

/-- The shape and the rates of the law on the continuous side. -/
theorem transformed_sum (n k : ℕ) (Q : ℝ → ℝ) :
    D.layers.transformed n k Q =
      ∑ r ∈ range D.count, (D.level (r+1) - D.level r) *
        (1-D.fraction r/2) * Q (adjusted n k (D.fraction r)) := by
  unfold Layers.transformed
  rw [D.layerSum_eq]
  apply sum_congr rfl
  intro r _
  ring

/-- An aggregate continuous comparison and a scalar count inequality
imply a lower bound against the actual finite expected maximum. -/
theorem finite_compare {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (P : Paths k) {C Q : ℝ → ℝ} {β η : ℝ}
    (hC : ∀ z ≥ (0:ℝ), C z ≤ P.coverage z)
    (hagg : β * D.layers.transformed n k Q ≤ D.layers.transformed n k C)
    (hcounts : ∀ p ∈ Set.Icc (0:ℝ) 1, η * binCount n k p ≤
       p*(k:ℝ)/2 + (1-p/2)*β*Q (adjusted n k p)) :
    η * D.prophet n k ≤ D.online n k := by
  rw [D.prophet_layers, D.online_eq]
  exact D.layers.compare hk hn P hC hagg hcounts

/-- A gain of δ p at every rank gives a gain of δ/n in the ratio.
The first two conclusions identify both optimization problems. The last
uses the product weights of the original i.i.d. law, with no division
by a potentially zero benchmark. -/
theorem finite_guarantee {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (P : Paths k) {C Q : ℝ → ℝ} {β δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ z ≥ (0:ℝ), C z ≤ P.coverage z)
    (hagg : β * D.layers.transformed n k Q ≤ D.layers.transformed n k C)
    (hcounts : ∀ p ∈ Set.Icc (0:ℝ) 1, β * binCount n k p + δ*p ≤
       p*(k:ℝ)/2 + (1-p/2)*β*Q (adjusted n k p)) :
    IsGreatest {v | D.attainable n k v} (D.online n k) ∧
    (∀ sample : Fin n → ι, IsGreatest
      {v | ∃ s : Finset (Fin n), s.card ≤ k ∧
         (∑ i ∈ s, D.reward (sample i)) = v} (D.bestSum k sample)) ∧
    (β+δ/(n:ℝ)) * (∑ sample : Fin n → ι,
      (∏ i, D.weight (sample i)) * D.bestSum k sample) ≤ D.online n k := by
  refine ⟨D.online_greatest n k, fun sample => D.bestSum_greatest sample hn, ?_⟩
  change (β+δ/(n:ℝ)) * D.prophet n k ≤ D.online n k
  apply D.finite_compare hk hn P hC hagg
  intro p hp
  apply le_trans _ (hcounts p hp)
  rw [add_mul]
  apply add_le_add le_rfl
  have hnpos : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  calc
    _ ≤ δ/(n:ℝ)*((n:ℝ)*p) :=
      mul_le_mul_of_nonneg_left (bin_le_mean n k hp) (div_nonneg hδ hnpos.le)
    _ = δ*p := by rw [← mul_assoc, div_mul_cancel₀ _ hnpos.ne']

#print axioms Selection.Midpoint.Layers.transformed_valid
#print axioms Selection.Midpoint.Law.bestSum_greatest
#print axioms Selection.Midpoint.Law.prophet_layers
#print axioms Selection.Midpoint.Law.finite_compare
#print axioms Selection.Midpoint.Law.finite_guarantee

end Law
end Selection.Midpoint
