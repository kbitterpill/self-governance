import UrnMixture

/-!
# The scaled exhaustion budget

Equation (U2) and the upper column of the capacity table. All constants
below are real rational literals. Bounds on the square roots are checked
by squaring in the ordered field.
-/

open Real
noncomputable section
namespace SelectionUrn

def scaledBudget (n k : ℕ) : ℝ :=
  let m := (k:ℝ)/n
  let z := √((1-m)/k)
  ((0.2821 + 0.010*m/(2*m-1) + z/4) * √(1-m)) / (1-0.399*z)

def budgetCap (k : ℕ) : ℝ :=
  if k < 17 then 0.1648 else if k < 28 then 0.1595 else
  if k < 46 then 0.1548 else if k < 60 then 0.1512 else 0.1496

/-- The separate Poisson lower bound required from the manuscript. -/
def poissonFloor (k : ℕ) : ℝ :=
  if k < 17 then 0.1674 else if k < 28 then 0.1611 else
  if k < 46 then 0.1557 else if k < 60 then 0.1528 else 0.1500

theorem budget_gap (k : ℕ) : budgetCap k + 0.0004 ≤ poissonFloor k := by
  unfold budgetCap poissonFloor
  split_ifs <;> norm_num

theorem share_bounds {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    0.78 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 1 := by
  have hn : 0 < n := by omega
  have h' : (39:ℝ)*n ≤ 50*k := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity), div_le_one (by positivity)]
  exact ⟨by linarith only [h'], by exact_mod_cast (show k ≤ n by omega)⟩

private theorem root_upper {m k c : ℝ} (hm : 0.78 ≤ m) (hk : 0 < k)
    (hc : 0 ≤ c) (hc' : 0.22 ≤ k*c^2) :
    √((1-m)/k) ≤ c := by
  rw [Real.sqrt_le_iff, div_le_iff₀ hk]
  exact ⟨hc, by linarith⟩

theorem normalizer_pos {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    0 < 1-0.399*√((1-(k:ℝ)/n)/k) := by
  have hk : (11:ℝ) ≤ k := by exact_mod_cast (show 11 ≤ k by omega)
  have hz := root_upper (share_bounds hm hr).1 (show (0:ℝ) < k by linarith)
    (show (0:ℝ) ≤ 0.142 by norm_num) (by linarith)
  linarith

theorem budget_nonneg {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    0 ≤ scaledBudget n k := by
  have h := (share_bounds hm hr).1
  have hp : 0 < 2*((k:ℝ)/n)-1 := by linarith
  have hd := normalizer_pos hm hr
  unfold scaledBudget
  dsimp only
  positivity

private theorem budget_row {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (hzz : 0.22 ≤ k*z^2)
    (hs : (0.2821+0.010*(39/28)+z/4)*0.46905 < c*(1-0.399*z)) :
    scaledBudget n k < c := by
  let m := (k:ℝ)/n
  have h : 0.78 ≤ m := (share_bounds hm hr).1
  have hh : 0 < 2*m-1 := by linarith
  have hx : 0.010*m/(2*m-1) ≤ 0.010*(39/28) := (div_le_iff₀ hh).mpr (by linarith)
  have hw : √(1-m) ≤ 0.46905 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hk : 0 < k := by omega
  have hz' := root_upper h (by positivity) hz hzz
  unfold scaledBudget
  dsimp only
  rw [div_lt_iff₀ (normalizer_pos hm hr)]
  refine lt_of_le_of_lt ?_ (hs.trans_le (mul_le_mul_of_nonneg_left
    (by linarith : 1-0.399*z ≤ 1-0.399*√((1-m)/k)) hc))
  exact mul_le_mul (by change 0.2821 + 0.010*m/(2*m-1) + √((1-m)/k)/4 ≤ _; linarith)
    hw (Real.sqrt_nonneg _) (by positivity)

theorem budget_table {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    scaledBudget n k < budgetCap k := by
  unfold budgetCap
  split_ifs
  · have hk : (11:ℝ) ≤ k := by exact_mod_cast (show 11 ≤ k by omega)
    exact budget_row hm hr (show (0:ℝ) ≤ 0.14143 by norm_num) (by norm_num)
      (by linarith only [hk]) (by norm_num)
  · have hk : (17:ℝ) ≤ k := by exact_mod_cast (show 17 ≤ k by omega)
    exact budget_row hm hr (show (0:ℝ) ≤ 0.11376 by norm_num) (by norm_num)
      (by linarith only [hk]) (by norm_num)
  · have hk : (28:ℝ) ≤ k := by exact_mod_cast (show 28 ≤ k by omega)
    exact budget_row hm hr (show (0:ℝ) ≤ 0.08865 by norm_num) (by norm_num)
      (by linarith only [hk]) (by norm_num)
  · have hk : (46:ℝ) ≤ k := by exact_mod_cast (show 46 ≤ k by omega)
    exact budget_row hm hr (show (0:ℝ) ≤ 0.06916 by norm_num) (by norm_num)
      (by linarith only [hk]) (by norm_num)
  · have hk : (60:ℝ) ≤ k := by exact_mod_cast (show 60 ≤ k by omega)
    exact budget_row hm hr (show (0:ℝ) ≤ 0.06056 by norm_num) (by norm_num)
      (by linarith only [hk]) (by norm_num)

end SelectionUrn
