import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Exact upper bound at every positive separation on every finite grid.
U k i and V k i are gains over the two outside shares when the reports
are i+k and i. The only incentive constraints used are outward steps.
-/
open Finset
noncomputable section
namespace ConsentBound
abbrev Table := ℕ → ℕ → ℝ

def LeftStep (U V : Table) (e : ℝ) (k i : ℕ) :=
  U k i + V k i ≤ (k:ℝ) * (U (k+1) i - U k i + e)

def RightStep (U V : Table) (e : ℝ) (k i : ℕ) :=
  U k (i+1) + V k (i+1) ≤ (k:ℝ) * (V (k+1) i - V k (i+1) + e)

/-- At a given profile the two unassigned fractions have nonnegative
value for both types. The report distance is k steps of length h. -/
theorem two_steps (k h U V u v x y e : ℝ) (hk : 0 ≤ k)
    (freeA : U + V ≤ k*h*x) (freeB : U + V ≤ k*h*y)
    (icA : U + h*x ≤ u + e) (icB : V + h*y ≤ v + e) :
    U + V ≤ k * (u - U + e) ∧ U + V ≤ k * (v - V + e) := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left icA hk,
    mul_le_mul_of_nonneg_left icB hk]

def J (U V : Table) (k m : ℕ) :=
  (∑ i ∈ range (m+1), U k i) + (∑ i ∈ range (m+1), V k i) +
    (k:ℝ)*(U k 0 + V k m)

theorem step (U V : Table) (e : ℝ) (k m : ℕ)
    (a : ∀ i ≤ m, LeftStep U V e k i)
    (b : ∀ i ≤ m, RightStep U V e k i) :
    ((k:ℝ)+2) * J U V k (m+1) ≤
    (k:ℝ)*J U V (k+1) m + 2*k*(k+(m:ℝ)+2)*e := by
  unfold LeftStep at a
  unfold RightStep at b
  have bulk := sum_le_sum (s := range (m+1))
    (fun i hi => add_le_add (a i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (b i (Nat.le_of_lt_succ (mem_range.mp hi))))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at bulk
  have edge := mul_le_mul_of_nonneg_left
    (add_le_add (a 0 (Nat.zero_le m)) (b m le_rfl))
      (show (0:ℝ) ≤ k+1 by positivity)
  have u0 := sum_range_succ' (U k) (m+1)
  have v0 := sum_range_succ' (V k) (m+1)
  have u1 := sum_range_succ (U k) (m+1)
  have v1 := sum_range_succ (V k) (m+1)
  unfold J
  push_cast
  linarith only [bulk, edge, u0, v0, u1, v1, congrArg (fun t : ℝ => (k:ℝ)*t) u1,
    congrArg (fun t : ℝ => (k:ℝ)*t) v0]

theorem total (U V : Table) (e W : ℝ) (k m : ℕ) (hk : 0 < k)
    (cap : U (k+m) 0 + V (k+m) 0 ≤ W)
    (a : ∀ l i, k ≤ l → l+i < k+m → LeftStep U V e l i)
    (b : ∀ l i, k ≤ l → l+i < k+m → RightStep U V e l i) :
    ((k:ℝ)+m)*J U V k m ≤ (k:ℝ)*(k+1)*W + 2*(k+m:ℝ)*k*m*e := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.add_zero] at cap
    simp [J]
    nlinarith [mul_le_mul_of_nonneg_left cap
      (show (0:ℝ) ≤ (k:ℝ)*(k+1) by positivity)]
  | succ m ih =>
    have c := ih (k+1) (by omega) (by rwa [show k+1+m=k+(m+1) by omega])
      (fun l i hl hi => a l i (by omega) (by omega))
      (fun l i hl hi => b l i (by omega) (by omega))
    have d := step U V e k m (fun i hi => a k i le_rfl (by omega))
      (fun i hi => b k i le_rfl (by omega))
    push_cast at c ⊢
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)+2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ k by positivity),
      mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ (k:ℝ)+m+1 by positivity)]

theorem bound (U V : Table) (e W f : ℝ) (k m : ℕ) (hk : 0 < k)
    (cap : U (k+m) 0 + V (k+m) 0 ≤ W)
    (a : ∀ l i, k ≤ l → l+i < k+m → LeftStep U V e l i)
    (b : ∀ l i, k ≤ l → l+i < k+m → RightStep U V e l i)
    (u : ∀ i ≤ m, f ≤ U k i) (v : ∀ i ≤ m, f ≤ V k i) :
    2*(k+m:ℝ)*(k+m+1:ℝ)*f ≤ (k:ℝ)*(k+1)*W + 2*(k+m:ℝ)*k*m*e := by
  have mass := sum_le_sum (s := range (m+1))
    (fun i hi => add_le_add (u i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (v i (Nat.le_of_lt_succ (mem_range.mp hi))))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at mass
  have edge := mul_le_mul_of_nonneg_left
    (add_le_add (u 0 (Nat.zero_le m)) (v m le_rfl)) (Nat.cast_nonneg (α := ℝ) k)
  apply le_trans _ (total U V e W k m hk cap a b)
  have hw : 2*((k:ℝ)+m+1)*f ≤ J U V k m := by
    unfold J
    linarith only [mass, edge]
  linarith only [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (k:ℝ)+m by positivity)]

#print axioms ConsentBound.two_steps
#print axioms ConsentBound.bound
end ConsentBound
