import LayerLaw

/-!
# Bellman values and reservation order

All properties of the switches follow from the recursion below.
`marginal m j` is the marginal from slot j to slot j+1 with m offers
remaining. The discrete Bellman equation on the actual reward atoms is
proved at the end of this module.
-/
noncomputable section
open Finset

namespace Selection.Midpoint.Layers

variable (D : Layers)

def value : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 0
  | m+1, j+1 => value m (j+1) + D.field (value m (j+1) - value m j)

def marginal (m j : ℕ) := D.value m (j+1) - D.value m j

@[simp] theorem value_zero (j : ℕ) : D.value 0 j = 0 := by simp [value]

@[simp] theorem value_no_slots (m : ℕ) : D.value m 0 = 0 := by cases m <;> simp [value]

@[simp] theorem marginal_zero (j : ℕ) : D.marginal 0 j = 0 := by simp [marginal]

theorem update (m j : ℕ) : D.value (m+1) (j+1) = D.value m (j+1) + D.field (D.marginal m j) := by
  simp only [value, marginal]

theorem marginal_first (m : ℕ) :
    D.marginal (m+1) 0 = D.marginal m 0 + D.field (D.marginal m 0) := by
  simp [marginal, D.update]

theorem marginal_succ (m j : ℕ) :
    D.marginal (m+1) (j+1) = D.marginal m (j+1)
      + (D.field (D.marginal m (j+1)) - D.field (D.marginal m j)) := by
  unfold marginal
  rw [D.update m (j+1), D.update m j]
  unfold marginal
  ring

/-- An updated marginal lies above its own old value and below the
old value of the preceding slot (or the reward cap at the first slot). -/
private theorem step_bounds (m : ℕ)
    (hb : ∀ j, D.marginal m j ∈ Set.Icc (0:ℝ) D.top)
    (ho : ∀ j, D.marginal m (j+1) ≤ D.marginal m j) :
    (∀ j, D.marginal m j ≤ D.marginal (m+1) j) ∧
    (D.marginal (m+1) 0 ≤ D.top) ∧
    (∀ j, D.marginal (m+1) (j+1) ≤ D.marginal m j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    cases j with
    | zero =>
      rw [D.marginal_first]
      exact le_add_of_nonneg_right (D.field_nonneg _)
    | succ j =>
      rw [D.marginal_succ]
      exact le_add_of_nonneg_right (sub_nonneg.mpr (D.field_anti (ho j)))
  · rw [D.marginal_first]
    exact D.field_upper (hb 0)
  · intro j
    rw [D.marginal_succ]
    linarith only [D.field_drop (hb (j+1)) (hb j) (ho j)]

theorem reservation_order (m : ℕ) :
    (∀ j, D.marginal m j ∈ Set.Icc (0:ℝ) D.top) ∧
    ∀ j, D.marginal m (j+1) ≤ D.marginal m j := by
  induction m with
  | zero =>
    simp [D.top_nonneg]
  | succ m ih =>
    obtain ⟨lo,hi,prev⟩ := D.step_bounds m ih.1 ih.2
    constructor
    · intro j
      refine ⟨(ih.1 j).1.trans (lo j), ?_⟩
      cases j with
      | zero => exact hi
      | succ j => exact (prev j).trans (ih.1 j).2
    · intro j
      exact (prev j).trans (lo j)

theorem marginal_time (j : ℕ) : Monotone (fun m => D.marginal m j) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := D.reservation_order m
  exact (D.step_bounds m h.1 h.2).1 j

theorem marginal_slots (m : ℕ) : Antitone (D.marginal m) :=
  antitone_nat_of_succ_le (D.reservation_order m).2

theorem marginal_excess {m j : ℕ} (h : m ≤ j) : D.marginal m j = 0 := by
  induction m generalizing j with
  | zero => exact D.marginal_zero j
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [D.marginal_succ, ih (by omega : m ≤ j+1), ih (by omega : m ≤ j)]
      ring

/-- This is the optimum-on-revelation Bellman equation. Every branch
compares declining now to taking the realized atom with one fewer slot. -/
theorem bellman (m j : ℕ) :
    D.value (m+1) (j+1) =
      ∑ r ∈ range (D.size+1), D.mass r *
        max (D.value m (j+1)) (D.base r + D.value m j) := by
  rw [D.update, D.field_eq ((D.reservation_order m).1 j).1]
  have hc : D.value m (j+1) = ∑ r ∈ range (D.size+1), D.mass r * D.value m (j+1) := by
    rw [← sum_mul, D.mass_sum, one_mul]
  calc
    _ = (∑ r ∈ range (D.size+1), D.mass r * D.value m (j+1)) +
        ∑ r ∈ range (D.size+1), D.mass r * max (D.base r - D.marginal m j) 0 :=
      congrArg (fun x => x + ∑ r ∈ range (D.size+1), D.mass r *
        max (D.base r - D.marginal m j) 0) hc
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      rw [← mul_add]
      congr 1
      unfold marginal
      simp only [max_def]
      split_ifs <;> linarith

end Selection.Midpoint.Layers
