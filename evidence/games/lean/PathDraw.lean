import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real-valued finite lotteries, including zero probability entries. -/
noncomputable section
namespace PublicPath
open Finset

structure Draw (S : Type) [Fintype S] where
  w : S → ℝ
  nonneg : ∀ s, 0 ≤ w s
  total : ∑ s, w s = 1

namespace Draw
variable {S I : Type} [Fintype S] [Fintype I] (d : Draw S)

def mean (u : S → ℝ) : ℝ := ∑ s, d.w s * u s

def pay (v : S → I → ℝ) (i : I) : ℝ := d.mean (fun s => v s i)

theorem mean_const (c : ℝ) : d.mean (fun _ => c) = c := by
  simp [mean, ← sum_mul, d.total]

theorem le_mean {u : S → ℝ} {c : ℝ} (hu : ∀ s, c ≤ u s) : c ≤ d.mean u := by
  calc
    c = d.mean (fun _ => c) := (d.mean_const _).symm
    _ ≤ d.mean u := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hu s) (d.nonneg s)

theorem mean_le {u : S → ℝ} {c : ℝ} (hu : ∀ s, u s ≤ c) : d.mean u ≤ c := by
  calc
    d.mean u ≤ d.mean (fun _ => c) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hu s) (d.nonneg s)
    _ = c := d.mean_const _

theorem exists_positive : ∃ s, 0 < d.w s := by
  by_contra! hn
  have h : ∀ s, d.w s = 0 := fun s => le_antisymm (hn s) (d.nonneg s)
  have ht := d.total
  simp [h] at ht

theorem on_top {u : S → ℝ} {c : ℝ} (hu : ∀ s, 0 < d.w s → u s ≤ c)
    (h : d.mean u = c) {j : S} (hj : 0 < d.w j) : u j = c := by
  refine le_antisymm (hu j hj) ?_
  by_contra! lt
  have weak : ∀ i ∈ univ, d.w i * u i ≤ d.w i * c := by
    intro i _
    rcases (d.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    · exact mul_le_mul_of_nonneg_left (hu i hi) hi.le
  have hh : d.mean u < d.mean (fun _ => c) :=
    sum_lt_sum weak ⟨j,mem_univ _,mul_lt_mul_of_pos_left lt hj⟩
  rw [d.mean_const,h] at hh
  exact lt_irrefl _ hh

theorem pay_sum (v : S → I → ℝ) :
    ∑ i, d.pay v i = d.mean (fun s => ∑ i, v s i) := by
  simp only [pay, mean, mul_sum]
  exact sum_comm

theorem linear (v : S → I → ℝ) (l : I → ℝ) :
    ∑ i, l i * d.pay v i = d.mean (fun s => ∑ i, l i * v s i) := by
  simp only [pay,mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Draw

theorem component_eq {I : Type} [Fintype I] {v w : I → ℝ}
    (hv : ∀ i, v i ≤ w i) (he : ∑ i, v i = ∑ i, w i) : v = w := by
  funext i
  refine le_antisymm (hv i) ?_
  by_contra! h
  exact (not_lt_of_ge he.ge) (sum_lt_sum (fun j _ => hv j) ⟨i,mem_univ _,h⟩)

end PublicPath
