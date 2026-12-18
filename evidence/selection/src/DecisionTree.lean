import Categorical

/-!
# Recursive attainable values

After each realized label, a decision can use a fresh random choice.
The decline and take branches can then use unrelated continuation
trees. In particular no date-only or common-threshold restriction is
placed on these trees.
-/

noncomputable section
open Finset

namespace Selection.Midpoint.Law

variable {ι : Type*} [Fintype ι] (D : Law ι)

def attainable : ℕ → ℕ → ℝ → Prop
  | 0, _, v => v = 0
  | _+1, 0, v => v = 0
  | m+1, j+1, v =>
    ∃ q no yes : ι → ℝ,
       (∀ x, q x ∈ Set.Icc (0:ℝ) 1) ∧
       (∀ x, attainable m (j+1) (no x)) ∧
       (∀ x, attainable m j (yes x)) ∧
       v = ∑ x, D.weight x * ((1-q x)*no x + q x*(D.reward x + yes x))

theorem online_attained (m j : ℕ) : D.attainable m j (D.online m j) := by
  induction m generalizing j with
  | zero => simp [online, attainable]
  | succ m ih =>
    cases j with
    | zero => simp [online, attainable]
    | succ j =>
      rw [attainable]
      let q (x : ι) : ℝ := if D.online m (j+1) ≤ D.reward x + D.online m j then 1 else 0
      refine ⟨q, fun _ => D.online m (j+1), fun _ => D.online m j, ?_,
              fun _ => ih _, fun _ => ih _, ?_⟩
      · intro x
        unfold q
        split <;> simp
      · rw [online]
        apply sum_congr rfl
        intro x _
        unfold q
        split
        next h => simp [max_eq_right h]
        next h => simp [max_eq_left (le_of_not_ge h)]

theorem online_dominates {m j : ℕ} {v : ℝ} (hv : D.attainable m j v) :
    v ≤ D.online m j := by
  induction m generalizing j v with
  | zero =>
    simp only [attainable] at hv
    simp [online, hv]
  | succ m ih =>
    cases j with
    | zero =>
      simp only [attainable] at hv
      simp [online, hv]
    | succ j =>
      rw [attainable] at hv
      obtain ⟨q, no, yes, hq, hn, hy, rfl⟩ := hv
      rw [online]
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (D.weight_nn x)
      let M := max (D.online m (j+1)) (D.reward x + D.online m j)
      have h₁ : no x ≤ M := (ih (hn x)).trans (le_max_left _ _)
      have h₂ : D.reward x + yes x ≤ M :=
        (add_le_add le_rfl (ih (hy x))).trans (le_max_right _ _)
      calc
        _ ≤ (1-q x)*M + q x*M := add_le_add
          (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hq x).2))
          (mul_le_mul_of_nonneg_left h₂ (hq x).1)
        _ = M := by ring

theorem online_greatest (m j : ℕ) :
    IsGreatest {v | D.attainable m j v} (D.online m j) :=
  ⟨D.online_attained m j, fun _ hv => D.online_dominates hv⟩

end Selection.Midpoint.Law
