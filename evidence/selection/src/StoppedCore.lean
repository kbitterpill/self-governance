import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# The stopped comparison

All analytic quantities in the limiting stopped-process inequality
are given by finite sums or ordinary integrals on bounded intervals.
-/

open Real Finset Set intervalIntegral
noncomputable section
namespace SelectionStop

/-- Poisson mass at i, with integer mean k. -/
def poisson (k i : ℕ) : ℝ := exp (-(k:ℝ)) * (k:ℝ)^i / i.factorial

/-- Contribution of a positive shortfall j+1, for 0 ≤ j < k. -/
def missing (k : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range k, exp (-a*((j:ℝ)+1)) * poisson k (k-(j+1))

/-- Contribution of a k-th arrival at time s before the cutoff k. -/
def arrival (k : ℕ) (a s : ℝ) : ℝ :=
  exp (-a*((k:ℝ)-s)) * exp (-s) * s^(k-1) / (k-1).factorial

def early (k : ℕ) (a : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..(k:ℝ), arrival k a s

def M (k : ℕ) (a : ℝ) := missing k a + early k a

def mesh (k : ℕ) : ℝ := 1 / √(k:ℝ)
def tilt (k : ℕ) : ℝ := 2.7 * mesh k

/-- The input preceding the analytic estimate, written in the paper's
normalization. No Poisson or gamma tail estimates are assumed. -/
def stopped (k : ℕ) (β : ℝ) : Prop :=
  -1/2 - log (M k (tilt k)) ≤ (5.4-mesh k/2) * (√k * (1-β))

theorem mesh_pos {k : ℕ} (hk : 0 < k) : 0 < mesh k := by
  unfold mesh
  positivity

theorem mesh_le_one {k : ℕ} (hk : 0 < k) : mesh k ≤ 1 := by
  rw [mesh, div_le_one (by positivity), Real.le_sqrt (by norm_num) (by positivity)]
  simpa using (show (1:ℝ) ≤ k by exact_mod_cast hk)

theorem mesh_le_half {k : ℕ} (hk : 4 ≤ k) : mesh k ≤ 1/2 := by
  have hp : 0 < k := by omega
  rw [mesh,one_div_le (by positivity) (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast hk

theorem mesh_root {k : ℕ} (hk : 0 < k) : mesh k * √(k:ℝ) = 1 := by
  unfold mesh
  field_simp

theorem mesh_sq {k : ℕ} (hk : 0 < k) : (mesh k)^2 = 1/(k:ℝ) := by
  rw [mesh, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem mesh_times {k : ℕ} (hk : 0 < k) : mesh k * k = √(k:ℝ) := by
  have he := mesh_root hk
  calc
    _ = mesh k * (√(k:ℝ) * √(k:ℝ)) := by rw [Real.mul_self_sqrt (by positivity)]
    _ = _ := by rw [← mul_assoc, he, one_mul]

theorem poisson_nonneg (k i : ℕ) : 0 ≤ poisson k i := by unfold poisson; positivity

theorem poisson_pos {k : ℕ} (hk : 0 < k) (i : ℕ) : 0 < poisson k i := by
  have := Nat.factorial_pos i
  unfold poisson
  positivity

theorem arrival_cont (k : ℕ) (a : ℝ) : Continuous (arrival k a) := by
  unfold arrival
  fun_prop

theorem M_pos {k : ℕ} (hk : 0 < k) (a : ℝ) : 0 < M k a := by
  apply add_pos_of_pos_of_nonneg
  · exact sum_pos (fun j _ => mul_pos (Real.exp_pos _) (poisson_pos hk _))
      (Finset.nonempty_range_iff.mpr hk.ne')
  · apply intervalIntegral.integral_nonneg (Nat.cast_nonneg _)
    intro s hs
    have hs' := hs.1
    unfold arrival
    positivity

theorem M_anti {k : ℕ} {u a : ℝ} (h : u ≤ a) : M k a ≤ M k u := by
  apply add_le_add
  · apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (poisson_nonneg _ _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  · apply integral_mono_on (Nat.cast_nonneg _)
      ((arrival_cont k a).intervalIntegrable _ _) ((arrival_cont k u).intervalIntegrable _ _)
    intro s hs
    have hp := hs.1
    unfold arrival
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (sub_nonneg.mpr hs.2))

end SelectionStop
