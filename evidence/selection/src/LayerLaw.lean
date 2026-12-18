import StaggerAnalysis

/-!
# A finite law specified by its reward layers

Layers of heights a₀,...,aₛ₋₁ are stacked from the bottom up.
Layer r is present on the best pᵣ fraction of the ranks. Fractions
are weakly decreasing. Zero heights, ties and endpoint fractions
are all permitted, including an empty list.
-/

noncomputable section
open Finset

namespace Selection.Midpoint

structure Layers where
  size : ℕ
  height : ℕ → ℝ
  prob : ℕ → ℝ
  nonneg : ∀ r < size, 0 ≤ height r
  rank : ∀ r < size, prob r ∈ Set.Icc (0:ℝ) 1
  nested : ∀ r, r+1 < size → prob (r+1) ≤ prob r

namespace Layers

variable (D : Layers)

def base (r : ℕ) := ∑ a ∈ range r, D.height a

def top : ℝ := D.base D.size

/-- The part of layer r below a reservation value. -/
def below (r : ℕ) (d : ℝ) : ℝ := min (D.base (r+1)) d - min (D.base r) d

def field (d : ℝ) := ∑ r ∈ range D.size, D.prob r * (D.height r - D.below r d)

@[simp] theorem base_zero : D.base 0 = 0 := by simp [base]

theorem base_succ (r : ℕ) : D.base (r+1) = D.base r + D.height r := by
  simp [base, sum_range_succ]

theorem base_nonneg {r : ℕ} (hr : r ≤ D.size) : 0 ≤ D.base r :=
  sum_nonneg (fun _ hi => D.nonneg _ ((mem_range.mp hi).trans_le hr))

theorem top_nonneg : 0 ≤ D.top := D.base_nonneg le_rfl

theorem below_mem {r : ℕ} (hr : r < D.size) (d : ℝ) :
    D.below r d ∈ Set.Icc (0:ℝ) (D.height r) := by
  have h := D.nonneg r hr
  unfold below
  rw [D.base_succ]
  constructor <;> simp only [min_def] <;> split_ifs <;> linarith

theorem below_mono {r : ℕ} (hr : r < D.size) : Monotone (D.below r) := by
  intro x y hxy
  have h := D.nonneg r hr
  unfold below
  rw [D.base_succ]
  simp only [min_def]
  split_ifs <;> linarith

theorem below_zero {r : ℕ} (hr : r < D.size) : D.below r 0 = 0 := by
  rw [below, min_eq_right (D.base_nonneg hr), min_eq_right (D.base_nonneg hr.le),
    sub_zero]

theorem below_sum {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) D.top) :
    ∑ r ∈ range D.size, D.below r d = d := by
  unfold below
  rw [sum_range_sub (fun r => min (D.base r) d), D.base_zero, min_eq_left hd.1,
    min_eq_right (show d ≤ D.base D.size from hd.2), sub_zero]

theorem field_nonneg (d : ℝ) : 0 ≤ D.field d :=
  sum_nonneg (fun _ hr =>
    mul_nonneg (D.rank _ (mem_range.mp hr)).1
      (sub_nonneg.mpr (D.below_mem (mem_range.mp hr) d).2))

theorem field_anti : Antitone D.field := by
  intro x y hxy
  apply sum_le_sum
  intro r hr
  have h := mem_range.mp hr
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (D.below_mono h hxy) _) (D.rank r h).1

/-- Nonnegativity and the unit Lipschitz estimate on the relevant range. -/
theorem field_drop {d e : ℝ} (hd : d ∈ Set.Icc (0:ℝ) D.top)
    (he : e ∈ Set.Icc (0:ℝ) D.top) (h : d ≤ e) :
    D.field d - D.field e ≤ e - d := by
  calc
    _ ≤ ∑ r ∈ range D.size, (D.below r e - D.below r d) := by
      unfold field
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      have hle := mul_nonneg (sub_nonneg.mpr (D.rank r hr').2)
        (sub_nonneg.mpr (D.below_mono hr' h))
      linarith only [hle]
    _ = _ := by rw [sum_sub_distrib, D.below_sum he, D.below_sum hd]

theorem field_upper {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) D.top) :
    d + D.field d ≤ D.top := by
  have h : D.field d ≤ ∑ r ∈ range D.size, (D.height r - D.below r d) := by
    apply sum_le_sum
    intro r hr
    exact mul_le_of_le_one_left (sub_nonneg.mpr (D.below_mem (mem_range.mp hr) d).2)
      (D.rank _ (mem_range.mp hr)).2
  rw [sum_sub_distrib, D.below_sum hd] at h
  change D.field d ≤ D.top - d at h
  linarith only [h]

/-- Probability of reaching reward level r or higher. -/
def tailMass : ℕ → ℝ
  | 0 => 1
  | r+1 => if r < D.size then D.prob r else 0

/-- Atom at base r, r from zero through size. -/
def mass (r : ℕ) := D.tailMass r - D.tailMass (r+1)

theorem mass_nonneg {r : ℕ} (hr : r ≤ D.size) : 0 ≤ D.mass r := by
  unfold mass
  cases r with
  | zero =>
    simp only [tailMass]
    split
    · exact sub_nonneg.mpr (D.rank _ (by assumption)).2
    · exact sub_nonneg.mpr zero_le_one
  | succ r =>
    rw [tailMass, tailMass, if_pos (show r < D.size from hr)]
    split
    · exact sub_nonneg.mpr (D.nested _ (by assumption))
    · simpa using (D.rank _ (show r < D.size from hr)).1

theorem mass_sum : ∑ r ∈ range (D.size+1), D.mass r = 1 := by
  unfold mass
  rw [sum_range_sub' D.tailMass]
  simp [tailMass]

theorem field_eq {d : ℝ} (hd : 0 ≤ d) :
    D.field d = ∑ r ∈ range (D.size+1), D.mass r * max (D.base r - d) 0 := by
  let H (r : ℕ) := max (D.base r - d) 0
  have identity : ∀ r < D.size,
      D.prob r * (D.height r - D.below r d) =
        D.mass r * H r -
        (D.tailMass r * H r - D.tailMass (r+1) * H (r+1)) := by
    intro r hr
    have hsplit : D.height r - D.below r d = H (r+1) - H r := by
      unfold H below
      rw [D.base_succ]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    rw [hsplit, mass, show D.tailMass (r+1) = D.prob r by simp [tailMass, hr]]
    ring
  unfold field
  rw [sum_congr rfl (fun r hr => identity r (mem_range.mp hr)), sum_sub_distrib,
      sum_range_sub' (fun r => D.tailMass r * H r), sum_range_succ]
  have hz : H 0 = 0 := by simp [H, hd]
  change _ = _ + D.mass D.size * H D.size
  rw [hz, show D.mass D.size = D.tailMass D.size by simp [mass, tailMass]]
  ring

end Layers
end Selection.Midpoint
