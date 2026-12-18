import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Symmetric averages of occupancy paths

The only convexity needed below is the two-point comparison for
primitives of monotone paths. We prove it by comparing equal-length
intervals on opposite sides of a center. The resulting inequalities
are valid even for cells meeting the beginning of time.
-/

noncomputable section

open MeasureTheory Set

namespace Selection.Midpoint

def tail (F : ℝ → ℝ) (a : ℝ) : ℝ := ∫ x in a..1, F x

theorem tail_sub {F : ℝ → ℝ} (hf : Continuous F) (a b : ℝ) :
    tail F a - tail F b = ∫ x in a..b, F x := by
  unfold tail
  exact sub_eq_iff_eq_add.mpr
    (intervalIntegral.integral_add_adjacent_intervals
       (hf.intervalIntegrable a b) (hf.intervalIntegrable b 1)).symm

/-- Concavity of the tail integral in the exact symmetric form needed. -/
theorem tail_pair {F : ℝ → ℝ} (hf : Continuous F) (hm : Monotone F)
    (c : ℝ) {v h : ℝ} (hv : 0 ≤ v) (hvh : v ≤ h) :
    tail F (c - h) + tail F (c + h) ≤ tail F (c - v) + tail F (c + v) := by
  have h₁ : (∫ x in (c-h)..(c-v), F x) ≤ ∫ _ in (c-h)..(c-v), F c :=
    intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable _ _) intervalIntegrable_const
      (fun x hx => hm (by linarith [hx.2]))
  have h₂ : (∫ _ in (c+v)..(c+h), F c) ≤ ∫ x in (c+v)..(c+h), F x :=
    intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hf.intervalIntegrable _ _)
      (fun x hx => hm (by linarith [hx.1]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  rw [← tail_sub hf (c-h) (c-v)] at h₁
  rw [← tail_sub hf (c+v) (c+h)] at h₂
  linarith

theorem tail_midpoint {F : ℝ → ℝ} (hf : Continuous F) (hm : Monotone F)
    (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    tail F (c - v) + tail F (c + v) ≤ 2 * tail F c := by
  simpa [two_mul] using tail_pair hf hm c (le_refl (0:ℝ)) hv

/-- Integrate a pointwise bound on a pair, with both arguments in the
same symmetric cell. -/
theorem integrate_pair {F : ℝ → ℝ} (hf : Continuous F)
    {c h q B : ℝ} (hh : 0 ≤ h)
    (hpair : ∀ v ∈ Icc (0:ℝ) h, B ≤ q * (F (c-v) + F (c+v))) :
    h * B ≤ q * (∫ x in (c-h)..(c+h), F x) := by
  have leftC : Continuous (fun u : ℝ => F (c-u)) :=
    hf.comp (continuous_const.sub continuous_id)
  have rightC : Continuous (fun u : ℝ => F (c+u)) :=
    hf.comp (continuous_const.add continuous_id)
  have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => B)
    (g := fun v => q * (F (c-v)+F (c+v))) hh intervalIntegrable_const
    (((leftC.add rightC).intervalIntegrable _ _).const_mul q) hpair
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (leftC.intervalIntegrable _ _) (rightC.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_left,
      sub_zero, add_zero,
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)] at hle
  exact hle

/-- The half-step identity forces the coefficient of the cell average
to be exactly one after the paired comparison. -/
theorem cell_comparison {U V : ℝ → ℝ}
    (hu : Continuous U) (mu : Monotone U)
    (hv : Continuous V) (mv : Monotone V)
    {L h p c C : ℝ} (hL : 0 < L) (hh : 0 ≤ h) (hsize : 2 * h * L = 1)
    (hp : 0 ≤ p) (hc : c+h ≤ 1)
    (hcut : ∀ t ≤ (1:ℝ),
      C ≤ (1-p/2) * U t + p*L*(tail V t - tail U t)) :
    C ≤ L * (∫ x in (c-h)..(c+h), U x) +
      p*L*(tail V c - tail U (c-h)) := by
  let B := 2*C - p*L*(2*tail V c - (tail U (c-h) + tail U (c+h)))
  have hpL : 0 ≤ p*L := mul_nonneg hp hL.le
  have bound : h*B ≤ (1-p/2) * (∫ x in (c-h)..(c+h), U x) := by
    apply integrate_pair hu hh
    intro v ht
    have minus := hcut (c-v) (by linarith [ht.1])
    have plus := hcut (c+v) (by linarith [ht.2])
    have top := mul_le_mul_of_nonneg_left (tail_midpoint hv mv c ht.1) hpL
    have bot := mul_le_mul_of_nonneg_left (tail_pair hu mu c ht.1 ht.2) hpL
    dsimp [B]
    linarith only [minus, plus, top, bot]
  have bound' := mul_le_mul_of_nonneg_left bound hL.le
  have half : L * (h*B) = B/2 := by linear_combination B/2 * hsize
  rw [half] at bound'
  rw [← tail_sub hu (c-h) (c+h)] at bound' ⊢
  dsimp [B] at bound'
  linarith only [bound']

end Selection.Midpoint
