import LayerDynamics
import SwitchMix

/-!
# Signed inventory accounting

The balance identity here holds for arbitrary real array entries.
At each step it accounts for all slot marginals by telescoping the
values in the inventory coordinate. It then telescopes over time.
-/

noncomputable section
open Finset

namespace Selection.Midpoint.Layers

variable (D : Layers)

/-- Threshold for a new draw after i observations and j acceptances. -/
def decision (n k i j : ℕ) := D.marginal (n-1-i) (k-1-j)

/-- Height of one layer below the reservation threshold. -/
def splitAt (n k r i j : ℕ) := D.below r (D.decision n k i j)

theorem layer_stair {n k r : ℕ} (hn : k ≤ n) (hr : r < D.size) :
    Stair n k (D.height r) (D.splitAt n k r) where
  bound := fun i j _ => D.below_mem hr (D.decision n k i j)
  time := by
    intro j _ i i' hii
    unfold splitAt decision
    exact D.below_mono hr (D.marginal_time _ (show n-1-i' ≤ n-1-i by omega))
  column := by
    intro j _ i
    unfold splitAt decision
    exact D.below_mono hr (D.marginal_slots _ (show k-1-(j+1) ≤ k-1-j by omega))
  vanishes := by
    intro j hj
    unfold splitAt decision
    rw [D.marginal_excess (by omega : n-1-(n-k+j) ≤ k-1-j), D.below_zero hr]

/-- Signed integration by parts in the inventory index. -/
theorem by_slots (A : ℕ → ℕ → ℝ) (k m i : ℕ) :
    (∑ j ∈ range k, occupancy A i j * D.value m (k-j)) +
    (∑ j ∈ range k, A i j * D.marginal m (k-1-j)) =
    D.value m k := by
  let f (j : ℕ) := (if j = 0 then 1 else A i (j-1)) * D.value m (k-j)
  rw [← sum_add_distrib]
  calc
    _ = ∑ j ∈ range k, (f j - f (j+1)) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      unfold occupancy marginal f
      rw [show k-1-j+1=k-j by omega, show k-(j+1)=k-1-j by omega]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      ring
    _ = _ := by rw [sum_range_sub']; simp [f]

def account (A : ℕ → ℕ → ℝ) (n k i : ℕ) :=
  ∑ j ∈ range k, occupancy A i j * D.value (n-i) (k-j)

theorem account_start {A : ℕ → ℕ → ℝ} {n k : ℕ} (hA : ∀ j < k, A 0 j = 0) :
    D.account A n k 0 = D.value n k := by
  have h := D.by_slots A k n 0
  have hz : (∑ j ∈ range k, A 0 j * D.marginal n (k-1-j)) = 0 :=
    sum_eq_zero (fun j hj => by rw [hA j (mem_range.mp hj), zero_mul])
  rw [hz, add_zero] at h
  simpa only [account, Nat.sub_zero] using h

theorem account_end (A : ℕ → ℕ → ℝ) (n k : ℕ) :
    D.account A n k n = 0 := by simp [account]

/-- The contribution at a fixed date reduces to the difference of
two signed continuation values. -/
theorem account_step (A : ℕ → ℕ → ℝ) (n k i : ℕ) (hi : i < n) :
    (∑ j ∈ range k, (D.decision n k i j * flow A i j +
         D.field (D.decision n k i j) * occupancy A i j)) =
    D.account A n k i - D.account A n k (i+1) := by
  let m := n-1-i
  have left := D.by_slots A k m i
  have right := D.by_slots A k m (i+1)
  have heq : D.account A n k i =
      (∑ j ∈ range k, occupancy A i j * D.value m (k-j)) +
      ∑ j ∈ range k, D.field (D.decision n k i j) * occupancy A i j := by
    unfold account
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have h1 := D.update m (k-1-j)
    rw [show k-1-j+1=k-j by omega] at h1
    unfold decision
    rw [show n-i=m+1 by dsimp [m]; omega, h1]
    dsimp [m]
    ring
  have hdiff : (∑ j ∈ range k, D.decision n k i j * flow A i j) =
      (∑ j ∈ range k, A (i+1) j * D.marginal m (k-1-j)) -
      (∑ j ∈ range k, A i j * D.marginal m (k-1-j)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold decision flow
    dsimp [m]
    ring
  have next : D.account A n k (i+1) =
       ∑ j ∈ range k, occupancy A (i+1) j * D.value m (k-j) := by
    unfold account
    rw [show n-(i+1)=m by dsimp [m]; omega]
  rw [sum_add_distrib, hdiff, heq, next]
  linarith only [left, right]

theorem total_account {A : ℕ → ℕ → ℝ} {n k : ℕ}
    (hA : ∀ j < k, A 0 j = 0) :
    (∑ j ∈ range k, ∑ i ∈ range n,
       (D.decision n k i j * flow A i j +
        D.field (D.decision n k i j) * occupancy A i j)) = D.value n k := by
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range n, (D.account A n k i - D.account A n k (i+1)) := by
      apply sum_congr rfl
      intro i hi
      exact D.account_step A n k i (mem_range.mp hi)
    _ = _ := by
      rw [sum_range_sub', D.account_end, D.account_start hA, sub_zero]

theorem by_layers (A : ℕ → ℕ → ℝ) (n k i j : ℕ) :
    (∑ r ∈ range D.size, (D.splitAt n k r i j * flow A i j +
      (D.height r - D.splitAt n k r i j) * (D.prob r * occupancy A i j))) =
    D.decision n k i j * flow A i j +
    D.field (D.decision n k i j) * occupancy A i j := by
  have hmem : D.decision n k i j ∈ Set.Icc (0:ℝ) D.top :=
    (D.reservation_order _).1 _
  unfold splitAt field
  rw [sum_add_distrib, ← sum_mul, D.below_sum hmem, sum_mul]
  -- Distribute the occupation weight only through the field sum.
  congr 1
  apply sum_congr rfl
  intro r _
  ring

/-- If the ordered-switch tests bound a target curve `B`,
its weighted layer sum is bounded by the actual Bellman value. -/
theorem certificate {A : ℕ → ℕ → ℝ} {n k : ℕ} {B : ℝ → ℝ}
    (hn : k ≤ n) (hA : ∀ j < k, A 0 j = 0)
    (H : ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ l, Switches n k l → B p ≤ test n k A p l) :
    (∑ r ∈ range D.size, D.height r * B (D.prob r)) ≤ D.value n k := by
  have hh := sum_le_sum (s := range D.size) (fun r hr =>
    (D.layer_stair hn (mem_range.mp hr)).mix hn (D.nonneg _ (mem_range.mp hr))
      hA (H (D.prob r) (D.rank _ (mem_range.mp hr))))
  apply le_trans hh
  apply le_of_eq
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range k, ∑ i ∈ range n,
        (D.decision n k i j * flow A i j +
         D.field (D.decision n k i j) * occupancy A i j) := by
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact D.by_layers A n k i j
    _ = _ := D.total_account hA

end Selection.Midpoint.Layers
