import ClockPaths
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Interpolation costs at most half a time step per accepted slot

The active occupancy on a cell is bounded below by the initial occupancy
minus the outgoing mass times the fraction elapsed. Reflection integrates
that fraction exactly. All assertions are uniform in the intensity z.
-/

noncomputable section
open MeasureTheory Set Finset
open Selection.Midpoint

namespace Selection.Clock

variable {N k : ℕ}

theorem mark_gap (N i : ℕ) :
    mark N (i+1) - mark N i = 1 / (N:ℝ) := by
  unfold mark
  push_cast
  ring

theorem elapsed_cont (N i : ℕ) : Continuous (elapsed N i) :=
  (continuous_const.mul continuous_id).sub continuous_const

theorem elapsed_integral (h : 0 < N) (i : ℕ) :
    (∫ t in mark N i..mark N (i+1), elapsed N i t) = 1 / (2*(N:ℝ)) := by
  let a := mark N i
  let b := mark N (i+1)
  have hc := elapsed_cont N i
  have hd : Continuous (fun t : ℝ => elapsed N i (a+b-t)) :=
    hc.comp (continuous_const.sub continuous_id)
  have e := intervalIntegral.integral_add (μ := volume)
    (hc.intervalIntegrable a b) (hd.intervalIntegrable a b)
  have mirror (t : ℝ) : elapsed N i t + elapsed N i (a+b-t) = 1 := by
    unfold elapsed
    have e₁ : (N:ℝ)*a = i := mark_mul h i
    have e₂ : (N:ℝ)*b = ((i+1:ℕ):ℝ) := mark_mul h (i+1)
    push_cast at e₂
    linarith only [e₁,e₂]
  simp only [mirror] at e
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_comp_sub_left (elapsed N i),
    add_sub_cancel_right, add_sub_cancel_left] at e
  have hg : b-a = 1 / (N:ℝ) := mark_gap N i
  change (∫ t in a..b, elapsed N i t) = _
  rw [hg] at e
  rw [show 1 / (2*(N:ℝ)) = (1 / (N:ℝ))/2 by ring]
  linarith only [e]

namespace Schedule

variable (G : Schedule N k)

/-- Original finite coverage at a per-offer rank fraction p. -/
def finite (p : ℝ) := ∑ j ∈ range k, ∑ i ∈ range N,
  min (G.X i j) (p * occupancy G.A i j)

/-- A lower curve in intensity units, ready for the midpoint theorem. -/
def lower (z : ℝ) := G.finite (z / N) - z * (k:ℝ) / (2*N)

theorem paths_on {i j : ℕ} (hi : i < N) (hj : j < k) {t : ℝ}
    (ht : t ∈ Set.Icc (mark N i) (mark N (i+1))) :
    G.paths.U (j+1) t = G.A i j + elapsed N i t * G.X i j :=
  G.height_on hi hj ht

theorem paths_deriv {i j : ℕ} (hi : i < N) (hj : j < k) {t : ℝ}
    (ht : t ∈ Set.Ioo (mark N i) (mark N (i+1))) :
    HasDerivAt (G.paths.U (j+1)) ((N:ℝ) * G.X i j) t := by
  have hd := (((((hasDerivAt_id' t).const_mul (N:ℝ)).sub_const (i:ℝ)).mul_const
    (G.X i j)).const_add (G.A i j))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact G.paths_on hi hj ⟨hx.1.le, hx.2.le⟩

theorem branch_cell {i j : ℕ} (hi : i < N) (hj : j < k) {z : ℝ} (hz : 0 ≤ z)
    {t : ℝ} (ht : t ∈ Set.Ioc (mark N i) (mark N (i+1))) :
    (N:ℝ) * min (G.X i j) (z / N * occupancy G.A i j)
      - z * G.X i j * elapsed N i t ≤ G.paths.branch j z t := by
  have hN := posCast G.positive
  have htc : t ∈ Set.Icc (mark N i) (mark N (i+1)) := ⟨ht.1.le, ht.2⟩
  change _ ≤ min (G.rate j t) (z * (G.path j t - G.path (j+1) t))
  rw [G.rate_on hi j ht]
  apply le_min
  · have e := (elapsed_mem G.positive htc).1
    exact (sub_le_self _ (mul_nonneg (mul_nonneg hz (G.nonneg i hi j hj)) e)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hN.le)
  · have d := mul_le_mul_of_nonneg_left
      (min_le_right (G.X i j) (z / N * occupancy G.A i j)) hN.le
    rw [← mul_assoc, mul_div_cancel₀ _ hN.ne'] at d
    have h := mul_le_mul_of_nonneg_left (G.reserve hi hj htc) hz
    linarith only [d,h]

theorem branch_interval {j i : ℕ} (hj : j < k) (hi : i < N) (z : ℝ) :
    IntervalIntegrable (G.paths.branch j z) volume (mark N i) (mark N (i+1)) := by
  apply (G.paths.branch_int hj z).mono_set
  rw [Set.uIcc_of_le (mark_mono N (Nat.le_succ i)), Set.uIcc_of_le zero_le_one]
  have hl := mark_mono N (Nat.zero_le i)
  have hr : mark N (i+1) ≤ mark N N := mark_mono N hi
  rw [mark_zero] at hl
  rw [mark_end G.positive] at hr
  exact Set.Icc_subset_Icc hl hr

theorem cell_lower {i j : ℕ} (hi : i < N) (hj : j < k) {z : ℝ} (hz : 0 ≤ z) :
    min (G.X i j) (z / N * occupancy G.A i j) - (z / (2*N)) * G.X i j ≤
      ∫ t in mark N i..mark N (i+1), G.paths.branch j z t := by
  let B := min (G.X i j) (z / N * occupancy G.A i j)
  have h₁ : IntervalIntegrable (fun _ => (N:ℝ)*B) volume (mark N i) (mark N (i+1)) :=
    intervalIntegrable_const
  have h₂ := ((elapsed_cont N i).intervalIntegrable (mark N i)
    (mark N (i+1)) (μ := volume)).const_mul (z*G.X i j)
  have h := intervalIntegral.integral_mono_on_of_le_Ioo
    (mark_mono N (Nat.le_succ i)) (h₁.sub h₂) (G.branch_interval hj hi z)
    (fun _ ht => G.branch_cell hi hj hz ⟨ht.1, ht.2.le⟩)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const,
    smul_eq_mul, mark_gap N, intervalIntegral.integral_const_mul,
    elapsed_integral G.positive] at h
  apply le_trans _ h
  change B - _ ≤ _
  rw [← mul_assoc, one_div, inv_mul_cancel₀ (posCast G.positive).ne', one_mul]
  exact le_of_eq (by ring)

theorem column_lower {j : ℕ} (hj : j < k) {z : ℝ} (hz : 0 ≤ z) :
    (∑ i ∈ range N, min (G.X i j) (z / N * occupancy G.A i j)) -
      z / (2*N) * (∑ i ∈ range N, G.X i j) ≤ G.paths.part j z := by
  have e := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := mark N) (n := N) (f := G.paths.branch j z)
    (fun i hi => G.branch_interval hj hi z)
  rw [mark_zero, mark_end G.positive] at e
  rw [Paths.part, ← e, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum (fun _ hi => G.cell_lower (mem_range.mp hi) hj hz)

/-- A refinement using the actual expected number of acceptances. -/
theorem coverage_actual {z : ℝ} (hz : 0 ≤ z) :
    G.finite (z / N) - z / (2*N) * (∑ j ∈ range k, G.A N j) ≤
      G.paths.coverage z := by
  rw [finite, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  rw [← G.accepted le_rfl h]
  exact G.column_lower h hz

/-- Uniform half-cell bound at every nonnegative intensity, even above N. -/
theorem coverage_lower (z : ℝ) (hz : 0 ≤ z) : G.lower z ≤ G.paths.coverage z := by
  apply le_trans _ (G.coverage_actual hz)
  have tot : (∑ j ∈ range k, G.A N j) ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range k, (1:ℝ) := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        rw [← G.accepted le_rfl h]
        exact G.accepted_le h
      _ = _ := by simp
  unfold lower
  apply sub_le_sub_left
  calc
    _ ≤ z / (2*N) * (k:ℝ) := mul_le_mul_of_nonneg_left tot (by positivity)
    _ = _ := by ring

end Schedule
end Selection.Clock
