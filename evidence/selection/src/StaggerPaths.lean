import StaggerAnalysis

/-!
# Continuous occupancy and layer coverage

Index zero is the constant predecessor path. The process enters
positive column j + 1 after accepting more than j offers. We specify
the flow by its integral, allowing arbitrary breakpoints.
-/
noncomputable section
open MeasureTheory Set

namespace Selection.Midpoint

structure Paths (k : ℕ) where
  U : ℕ → ℝ → ℝ
  u : ℕ → ℝ → ℝ
  source : ∀ t, U 0 t = 1
  cont : ∀ j ≤ k, Continuous (U j)
  mono : ∀ j ≤ k, Monotone (U j)
  before : ∀ j < k, ∀ t ≤ (0 : ℝ), U (j+1) t = 0
  after : ∀ j ≤ k, ∀ t ≥ (1 : ℝ), U j t = U j 1
  ordered : ∀ j < k, ∀ t, U (j+1) t ≤ U j t
  integrable : ∀ j < k, IntervalIntegrable (u j) volume 0 1
  primitive : ∀ j < k, ∀ t ∈ Icc (0:ℝ) 1,
    (∫ s in (0:ℝ)..t, u j s) = U (j+1) t

namespace Paths

variable {k : ℕ} (P : Paths k)

def branch (j : ℕ) (z t : ℝ) := min (P.u j t) (z * (P.U j t - P.U (j+1) t))

def part (j : ℕ) (z : ℝ) := ∫ t in (0:ℝ)..1, P.branch j z t

def coverage (z : ℝ) := ∑ j ∈ Finset.range k, P.part j z

theorem branch_int {j : ℕ} (hj : j < k) (z : ℝ) :
    IntervalIntegrable (P.branch j z) volume 0 1 := by
  have f := P.integrable j hj
  have g := (((P.cont j hj.le).intervalIntegrable 0 1 (μ := volume)).sub
              ((P.cont (j+1) hj).intervalIntegrable 0 1)).const_mul z
  exact ⟨f.1.inf g.1, f.2.inf g.2⟩

private theorem restrict_i {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

private theorem cut_unit {j : ℕ} (hj : j < k) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    P.part j z ≤ P.U (j+1) t + z * (tail (P.U j) t - tail (P.U (j+1)) t) := by
  have bi := P.branch_int hj z
  have b₁ := restrict_i bi le_rfl ht.1 ht.2
  have b₂ := restrict_i bi ht.1 ht.2 le_rfl
  have iu : IntervalIntegrable (P.U (j+1)) volume t 1 :=
    (P.cont (j+1) hj).intervalIntegrable _ _
  have iv : IntervalIntegrable (P.U j) volume t 1 :=
    (P.cont j hj.le).intervalIntegrable _ _
  have before : (∫ x in (0:ℝ)..t, P.branch j z x) ≤ ∫ x in (0:ℝ)..t, P.u j x :=
    intervalIntegral.integral_mono_on ht.1 b₁
      (restrict_i (P.integrable j hj) le_rfl ht.1 ht.2) (fun _ _ => min_le_left _ _)
  have after : (∫ x in t..1, P.branch j z x) ≤
                 ∫ x in t..1, z * (P.U j x - P.U (j+1) x) :=
    intervalIntegral.integral_mono_on ht.2 b₂ ((iv.sub iu).const_mul z)
      (fun _ _ => min_le_right _ _)
  rw [P.primitive j hj t ht] at before
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub iv iu] at after
  unfold part
  rw [← intervalIntegral.integral_add_adjacent_intervals b₁ b₂]
  exact add_le_add before after

/-- Each switch can occur at a different date, even before zero
when the column being sampled has a negative center. -/
theorem cut {j : ℕ} (hj : j < k) {z : ℝ} (hz : 0 ≤ z) (t : ℝ) (ht : t ≤ 1) :
    P.part j z ≤ P.U (j+1) t + z * (tail (P.U j) t - tail (P.U (j+1)) t) := by
  rcases le_total 0 t with h | h
  · exact P.cut_unit hj z ⟨h, ht⟩
  have hsub : tail (P.U j) 0 - tail (P.U (j+1)) 0 ≤
              tail (P.U j) t - tail (P.U (j+1)) t := by
    have jle : (∫ x in t..0, P.U (j+1) x) ≤ ∫ x in t..0, P.U j x :=
      intervalIntegral.integral_mono_on h
        ((P.cont _ hj).intervalIntegrable _ _)
        ((P.cont _ hj.le).intervalIntegrable _ _)
        (fun x _ => P.ordered j hj x)
    rw [← tail_sub (P.cont _ hj), ← tail_sub (P.cont _ hj.le)] at jle
    linarith
  have main := P.cut_unit hj z (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [P.before j hj t h]
  rw [P.before j hj 0 le_rfl] at main
  exact main.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub hz))

theorem scaled_cut {j : ℕ} (hj : j < k)
    {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (ht : t ≤ 1) :
    (1-p/2)*P.part j (p*L/(1-p/2)) ≤
      (1-p/2)*P.U (j+1) t + p*L*(tail (P.U j) t - tail (P.U (j+1)) t) := by
  have hq : 0 < 1-p/2 := by linarith
  have hz : 0 ≤ p*L/(1-p/2) := div_nonneg (mul_nonneg hp hL.le) hq.le
  have bound := mul_le_mul_of_nonneg_left (P.cut hj hz t ht) hq.le
  rw [mul_add, ← mul_assoc (1-p/2) (p*L/(1-p/2)), mul_div_cancel₀ _ hq.ne'] at bound
  exact bound

end Paths
end Selection.Midpoint
