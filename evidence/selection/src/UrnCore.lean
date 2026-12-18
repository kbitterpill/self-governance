import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
The marked positions are chosen uniformly among subsets of the given
size. All probabilities are explicit finite masses over the reals.
-/
open Finset

noncomputable section

namespace SelectionUrn

/-- Split a subset at a fixed cut, then count the two parts. -/
theorem split_choose (a b j : ℕ) :
    ∑ i ∈ range (j + 1), a.choose i * b.choose (j-i) = (a+b).choose j := by
  rw [Nat.add_choose_eq]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => a.choose i * b.choose l) j).symm

/-- Count subsets containing an order statistic at a particular position.
The position of the (a+1)-th mark is t+1, with b more marks to follow. -/
def orderCount (n a b t : ℕ) : ℕ :=
  t.choose a * (n - 1 - t).choose b

theorem orderCount_total (n a b : ℕ) :
    ∑ t ∈ range n, orderCount n a b t = n.choose (a + b + 1) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    cases b with
    | zero =>
      simp only [orderCount, Nat.choose_zero_right, mul_one, Nat.add_zero]
      have hi := ih 0
      simp only [orderCount, Nat.choose_zero_right, mul_one, Nat.add_zero] at hi
      rw [hi, Nat.choose_succ_succ]
      exact Nat.add_comm _ _
    | succ b =>
      have split : ∀ t ∈ range n,
          orderCount (n+1) a (b+1) t =
          orderCount n a b t + orderCount n a (b+1) t := by
        intro t ht
        simp only [mem_range] at ht
        unfold orderCount
        rw [show n + 1 - 1 - t = (n - 1 - t) + 1 by omega,
            Nat.choose_succ_succ, mul_add]
      rw [sum_congr rfl split, sum_add_distrib, ih b, ih (b+1)]
      simp only [orderCount, Nat.add_sub_cancel, Nat.sub_self,
        Nat.choose_zero_succ, mul_zero, Nat.add_zero]
      rw [show a + (b+1) = (a+b)+1 by omega, Nat.choose_succ_succ]

/-- Adding one to each index gives the first moment of the position. -/
theorem orderCount_weight (n a b : ℕ) :
    ∑ t ∈ range n, (t+1) * orderCount n a b t =
      (a+1) * (n+1).choose (a+b+2) := by
  have hh := orderCount_total (n+1) (a+1) b
  rw [sum_range_succ', show orderCount (n+1) (a+1) b 0 = 0 by
        simp [orderCount], Nat.add_zero,
      show a + 1 + b + 1 = a + b + 2 by omega] at hh
  rw [← hh, mul_sum]
  apply sum_congr rfl
  intro t ht
  unfold orderCount
  rw [← mul_assoc, Nat.add_one_mul_choose_eq,
      show n+1-1-(t+1) = n-1-t by omega]
  ring

/-- Conditional distribution of the (a+1)-th marked position minus one
when a+b+1 marked positions in n draws are uniform. -/
def orderProb (n a b t : ℕ) : ℝ :=
  (orderCount n a b t : ℝ) / n.choose (a+b+1)

theorem orderProb_nonneg (n a b t : ℕ) : 0 ≤ orderProb n a b t := by
  unfold orderProb
  positivity

theorem orderProb_total {n a b : ℕ} (h : a+b+1 ≤ n) :
    ∑ t ∈ range n, orderProb n a b t = 1 := by
  simp only [orderProb, ← sum_div, ← Nat.cast_sum, orderCount_total]
  exact div_self (by exact_mod_cast (Nat.choose_pos h).ne')

theorem orderProb_mean {n a b : ℕ} (h : a+b+1 ≤ n) :
    ∑ t ∈ range n, ((t : ℝ)+1) * orderProb n a b t =
      ((a : ℝ)+1) * (n+1) / (a+b+2 : ℝ) := by
  have hp : (0 : ℝ) < n.choose (a+b+1) := by exact_mod_cast Nat.choose_pos h
  have h1 : ∑ t ∈ range n, ((t : ℝ)+1) * orderCount n a b t =
        ((a : ℝ)+1) * (n+1).choose (a+b+2) := by
    exact_mod_cast orderCount_weight n a b
  have h2 : ((n : ℝ)+1) * n.choose (a+b+1) =
        ((n+1).choose (a+b+2) : ℝ) * (a+b+2 : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n (a+b+1)
  simp only [orderProb, ← mul_div_assoc, ← sum_div, h1]
  field_simp
  linear_combination -h2

end SelectionUrn

