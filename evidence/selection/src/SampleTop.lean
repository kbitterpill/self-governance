import FiniteMidpoint

/-!
# The actual best subset of a realized sample

The clipped layer sum is attained simultaneously by a single subset.
This avoids changing the prophet's choice across the layers.
-/
noncomputable section
open Finset
namespace Selection.Midpoint.Law

variable {ι : Type*} [Fintype ι] (D : Law ι) {n k : ℕ}

def hits (sample : Fin n → ι) (r : ℕ) (s : Finset (Fin n)) :=
  s.filter fun i => r < D.index (sample i)

def bestSum (k : ℕ) (sample : Fin n → ι) : ℝ :=
  ∑ r ∈ range D.count, D.layers.height r * (min k (D.hits sample r univ).card : ℕ)

private theorem reward_sum (x : ι) :
    D.reward x = ∑ r ∈ range D.count,
      (if r < D.index x then (1:ℝ) else 0) * D.layers.height r := by
  rw [← sum_range_add_sum_Ico _ (D.index_le x)]
  have hz : (∑ r ∈ Ico (D.index x) D.count,
      (if r < D.index x then (1:ℝ) else 0) * D.layers.height r) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [if_neg (not_lt.mpr (mem_Ico.mp hr).1), zero_mul]
  rw [hz, add_zero, ← D.level_index x, ← D.base_level]
  apply sum_congr rfl
  intro r hr
  rw [if_pos (mem_range.mp hr), one_mul]

theorem subset_value (sample : Fin n → ι) (s : Finset (Fin n)) :
    (∑ i ∈ s, D.reward (sample i)) =
      ∑ r ∈ range D.count, D.layers.height r * ((D.hits sample r s).card : ℝ) := by
  simp only [D.reward_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← sum_mul, sum_boole, mul_comm]
  rfl

private theorem hits_anti (sample : Fin n → ι) {r t : ℕ} (hrt : r ≤ t) :
    D.hits sample t univ ⊆ D.hits sample r univ := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, hrt.trans_lt (mem_filter.mp hi).2⟩

private theorem hits_le (sample : Fin n → ι) {s : Finset (Fin n)}
    (hs : s.card ≤ k) (r : ℕ) :
    (D.hits sample r s).card ≤ min k (D.hits sample r univ).card :=
  le_min ((card_filter_le s _).trans hs)
    (card_le_card (filter_subset_filter _ (subset_univ s)))

/-- Fill around the highest tied group meeting the capacity. -/
theorem simultaneous (sample : Fin n → ι) (hn : k ≤ n) :
    ∃ s : Finset (Fin n), s.card = k ∧ ∀ r,
      (D.hits sample r s).card = min k (D.hits sample r univ).card := by
  let high (b : ℕ) := D.hits sample b univ
  have htop : high D.count = ∅ := filter_eq_empty_iff.mpr
    (fun i _ => not_lt.mpr (D.index_le (sample i)))
  have h : ∃ b, (high b).card ≤ k := ⟨D.count, by simp [htop]⟩
  let b := Nat.find h
  have small : (high b).card ≤ k := Nat.find_spec h
  let pool := univ.filter (fun i => b ≤ D.index (sample i))
  have incl : high b ⊆ pool :=
    fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.le⟩
  have big : k ≤ pool.card := by
    by_cases hb : b = 0
    · simpa [pool, hb] using hn
    have hp : pool = high (b-1) := by
      ext i
      simp only [high, hits, pool, mem_filter, mem_univ, true_and]
      omega
    rw [hp]
    exact (lt_of_not_ge (Nat.find_min h (show b-1 < b by omega))).le
  obtain ⟨s, hs₁, hs₂, hs⟩ := exists_subsuperset_card_eq incl small big
  refine ⟨s, hs, ?_⟩
  intro r
  apply le_antisymm (D.hits_le sample hs.le r)
  rcases lt_or_ge r b with hlt | hge
  · have heq : D.hits sample r s = s :=
      filter_eq_self.mpr (fun i hi => hlt.trans_le (mem_filter.mp (hs₂ hi)).2)
    rw [heq, hs]
    exact min_le_left _ _
  · have hsub : D.hits sample r univ ⊆ D.hits sample r s := by
      intro i hi
      have inS : i ∈ s := hs₁ (D.hits_anti sample hge hi)
      exact mem_filter.mpr ⟨inS, (mem_filter.mp hi).2⟩
    exact (min_le_right _ _).trans (card_le_card hsub)

/-- This is an ordinary maximum over subsets with at most k dates. -/
theorem bestSum_greatest (sample : Fin n → ι) (hn : k ≤ n) :
    IsGreatest {v | ∃ s : Finset (Fin n), s.card ≤ k ∧
         (∑ i ∈ s, D.reward (sample i)) = v} (D.bestSum k sample) := by
  constructor
  · obtain ⟨s, hs, h⟩ := D.simultaneous sample hn
    refine ⟨s, hs.le, ?_⟩
    rw [D.subset_value]
    unfold bestSum
    apply sum_congr rfl
    intro r _
    rw [h r]
  · rintro v ⟨s, hs, rfl⟩
    rw [D.subset_value]
    apply sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.hits_le sample hs r))
      (D.layers.nonneg r (mem_range.mp hr))

end Selection.Midpoint.Law
