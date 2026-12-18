import LayerDynamics
import Mathlib.Data.Finset.Sort

/-!
# Arbitrary categorical laws

This representation needs no sorting assumption on the original
outcomes. It includes a zero boundary and sorts the distinct reward
levels internally. It also connects the layered field to the true
expectation of a positive part under the supplied atom weights.
-/
noncomputable section
open Finset

namespace Selection.Midpoint

structure Law (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  reward : ι → ℝ
  weight_nn : ∀ x, 0 ≤ weight x
  reward_nn : ∀ x, 0 ≤ reward x
  total : ∑ x, weight x = 1

namespace Law

variable {ι : Type*} [Fintype ι] (D : Law ι)

def levels : Finset ℝ := insert 0 (univ.image D.reward)

def count : ℕ := D.levels.card - 1

theorem card_pos : 0 < D.levels.card := Finset.card_pos.mpr ⟨0, mem_insert_self ..⟩

theorem count_iff {i : ℕ} : i ≤ D.count ↔ i < D.levels.card := by
  unfold count
  have h := D.card_pos
  omega

def level (i : ℕ) :=
  if hi : i < D.levels.card then (D.levels.orderEmbOfFin rfl) ⟨i,hi⟩ else 0

theorem level_lt {i j : ℕ} (hij : i < j) (hj : j ≤ D.count) :
    D.level i < D.level j := by
  have hj' := D.count_iff.mp hj
  have hi' := hij.trans hj'
  rw [level, level, dif_pos hi', dif_pos hj']
  exact (D.levels.orderEmbOfFin rfl).strictMono (show (⟨i,hi'⟩ : Fin D.levels.card) <
                  ⟨j,hj'⟩ from hij)

theorem level_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.count) :
    D.level i ≤ D.level j := by
  rcases hij.eq_or_lt with rfl | ht
  · exact le_rfl
  · exact (D.level_lt ht hj).le

theorem level_zero : D.level 0 = 0 := by
  rw [level, dif_pos D.card_pos, Finset.orderEmbOfFin_zero]
  apply (Finset.min'_eq_iff _ _ _).mpr
  refine ⟨mem_insert_self .., ?_⟩
  intro b hb
  rcases mem_insert.mp hb with h | h
  · exact h.symm.le
  · obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact D.reward_nn x

theorem has_index (x : ι) : ∃ j, j ≤ D.count ∧ D.level j = D.reward x := by
  have hx : D.reward x ∈ D.levels := mem_insert_of_mem (mem_image_of_mem D.reward (mem_univ x))
  have him : D.reward x ∈ Set.range (D.levels.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨j,hj⟩ := him
  refine ⟨j.val, D.count_iff.mpr j.isLt, ?_⟩
  rw [level, dif_pos j.isLt]
  exact hj

def index (x : ι) := Classical.choose (D.has_index x)

theorem index_le (x : ι) : D.index x ≤ D.count :=
  (Classical.choose_spec (D.has_index x)).1

theorem level_index (x : ι) : D.level (D.index x) = D.reward x :=
  (Classical.choose_spec (D.has_index x)).2

def tailProb (r : ℕ) := ∑ x, if r < D.index x then D.weight x else 0

theorem tailProb_mem (r : ℕ) : D.tailProb r ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · apply sum_nonneg
    intro x _
    split
    · exact D.weight_nn x
    · exact le_rfl
  · rw [← D.total]
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    · exact D.weight_nn x

theorem tailProb_anti : Antitone D.tailProb := by
  intro r s hrs
  apply sum_le_sum
  intro x _
  split_ifs with hx hy <;> first | exact le_rfl | exact D.weight_nn x | omega

def layers : Layers where
  size := D.count
  height := fun r => D.level (r+1) - D.level r
  prob := D.tailProb
  nonneg := fun r hr => sub_nonneg.mpr (D.level_le (Nat.le_succ r) hr)
  rank := fun r _ => D.tailProb_mem r
  nested := fun _ _ => D.tailProb_anti (Nat.le_succ _)

theorem base_level (i : ℕ) : D.layers.base i = D.level i := by
  change (∑ r ∈ range i, (D.level (r+1) - D.level r)) = _
  rw [sum_range_sub, D.level_zero, sub_zero]

/-- Each rank is the total mass above the bottom of its layer. -/
theorem rank_eq {r : ℕ} (hr : r < D.layers.size) :
    D.layers.prob r = ∑ x, if D.layers.base r < D.reward x then D.weight x else 0 := by
  change D.tailProb r = _
  rw [D.base_level]
  apply sum_congr rfl
  intro x _
  rw [← D.level_index x]
  have hiff : D.level r < D.level (D.index x) ↔ r < D.index x := by
    constructor
    · intro h
      by_contra h'
      exact (not_lt.mpr (D.level_le (le_of_not_gt h') (show r ≤ D.count from hr.le))) h
    · exact fun h => D.level_lt h (D.index_le x)
  simp only [hiff]

theorem excess_prefix (i : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ r ∈ range i, (D.layers.height r - D.layers.below r d)) =
      max (D.level i - d) 0 := by
  rw [sum_sub_distrib]
  change D.layers.base i - (∑ r ∈ range i, D.layers.below r d) = _
  unfold Layers.below
  rw [sum_range_sub (fun r => min (D.layers.base r) d), D.layers.base_zero,
      min_eq_left hd, D.base_level]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem one_outcome (x : ι) {d : ℝ} (hd : 0 ≤ d) :
    (∑ r ∈ range D.count,
      (if r < D.index x then D.weight x else 0) *
        (D.layers.height r - D.layers.below r d)) =
    D.weight x * max (D.reward x - d) 0 := by
  rw [← sum_range_add_sum_Ico _ (D.index_le x)]
  have hzero : (∑ r ∈ Ico (D.index x) D.count,
      (if r < D.index x then D.weight x else 0) *
        (D.layers.height r - D.layers.below r d)) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [if_neg (not_lt.mpr (mem_Ico.mp hr).1), zero_mul]
  rw [hzero, add_zero, ← D.level_index x, ← D.excess_prefix _ hd, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [if_pos (mem_range.mp hr)]

theorem field_eq {d : ℝ} (hd : 0 ≤ d) :
    D.layers.field d = ∑ x, D.weight x * max (D.reward x - d) 0 := by
  change (∑ r ∈ range D.count, D.tailProb r *
           (D.layers.height r - D.layers.below r d)) = _
  unfold tailProb
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact D.one_outcome x hd

/-- Direct, finite i.i.d. Bellman recursion on the original labels. -/
def online : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 0
  | m+1, j+1 => ∑ x, D.weight x * max (online m (j+1)) (D.reward x + online m j)

/-- The reduction to layers preserves the Bellman value exactly. -/
theorem online_eq (m j : ℕ) : D.online m j = D.layers.value m j := by
  induction m generalizing j with
  | zero => simp [online]
  | succ m ih =>
    cases j with
    | zero => simp [online]
    | succ j =>
      rw [online, D.layers.update, D.field_eq ((D.layers.reservation_order m).1 j).1]
      simp only [ih]
      let v := D.layers.value m (j+1)
      have hc : (∑ x, D.weight x * v) = v := by rw [← sum_mul, D.total, one_mul]
      symm
      calc
        _ = (∑ x, D.weight x * v) +
            ∑ x, D.weight x * max (D.reward x - D.layers.marginal m j) 0 :=
          congrArg (fun z => z + ∑ x, D.weight x *
            max (D.reward x - D.layers.marginal m j) 0) hc.symm
        _ = _ := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro x _
          rw [← mul_add]
          congr 1
          unfold v Layers.marginal
          simp only [max_def]
          split_ifs <;> linarith

end Law
end Selection.Midpoint
