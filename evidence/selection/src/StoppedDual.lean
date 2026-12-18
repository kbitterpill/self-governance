import StoppedTilt

/-!
# The stopped potential as a reward certificate

Exponentiating the negative value gives a positive linear recursion.
It increases in both resources. Thus the negative drift at each open
state is affine, increasing in the acceptance probability, and has
a nonnegative intercept. These facts permit a direct finite witness.
-/

open Real
noncomputable section
namespace SelectionStop

def growth (p a : ℝ) (j n : ℕ) := exp (-value p a j n)

theorem growth_slots (p a : ℝ) (n : ℕ) : growth p a 0 n = 1 := by
  rw [growth,value_zero_slots,neg_zero,Real.exp_zero]

theorem growth_end (p a : ℝ) (j : ℕ) : growth p a j 0 = 1 := by
  rw [growth,value_zero_time,neg_zero,Real.exp_zero]

theorem growth_step {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (a : ℝ) (j r : ℕ) :
    growth p a (j+1) (r+1) =
      (p*exp (a*(1+p))) * growth p a j r +
      ((1-p)*exp (a*p)) * growth p a (j+1) r := by
  have hg (i t : ℕ) :
      growth p a i t = reference p a i t * exp (a*((i:ℝ)+p*t)) := by
    rw [growth,value, neg_sub,sub_neg_eq_add,Real.exp_add,Real.exp_log (ref_pos hp hu a i t)]
    ring
  rw [hg,hg,hg,ref_step,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have h1 : exp (a*(1+p))*exp (a*((j:ℝ)+p*r)) =
      exp (a*((j:ℝ)+1+p*((r:ℝ)+1))) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : exp (a*p)*exp (a*((j:ℝ)+1+p*r)) =
      exp (a*((j:ℝ)+1+p*((r:ℝ)+1))) := by rw [← Real.exp_add]; congr 1; ring
  linear_combination -p*reference p a j r*h1 - (1-p)*reference p a (j+1) r*h2

private theorem growth_compare {p a : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    {j r j' r' : ℕ} (hl : growth p a j r ≤ growth p a j' r')
    (hr : growth p a (j+1) r ≤ growth p a (j'+1) r') :
    growth p a (j+1) (r+1) ≤ growth p a (j'+1) (r'+1) := by
  have hv := sub_nonneg.mpr hu
  rw [growth_step hp hu,growth_step hp hu]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
    (mul_le_mul_of_nonneg_left hr (by positivity))

theorem growth_one {p a : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (ha : 0 ≤ a) (j r : ℕ) : 1 ≤ growth p a j r := by
  induction r generalizing j with
  | zero => rw [growth_end]
  | succ r ih =>
    cases j with
    | zero => rw [growth_slots]
    | succ j =>
      have hv := sub_nonneg.mpr hu
      rw [growth_step hp hu]
      have h1 := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ a*(1+p))
      have h2 := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ a*p)
      have h3 := mul_le_mul ((le_mul_of_one_le_right hp.le h1)) (ih j) zero_le_one (by positivity)
      have h4 := mul_le_mul ((le_mul_of_one_le_right hv h2)) (ih (j+1)) zero_le_one (by positivity)
      linarith only [h3,h4]

theorem slots_anti {p a : ℝ} (hp : 0 < p) (hu : p ≤ 1) (ha : 0 ≤ a) (j r : ℕ) :
    value p a (j+1) r ≤ value p a j r := by
  suffices growth p a j r ≤ growth p a (j+1) r from neg_le_neg_iff.mp (Real.exp_le_exp.mp this)
  induction r generalizing j with
  | zero => rw [growth_end,growth_end]
  | succ r ih =>
    cases j with
    | zero => rw [growth_slots]; exact growth_one hp hu ha 1 _
    | succ j => exact growth_compare hp hu (ih j) (ih (j+1))

theorem time_anti {p a : ℝ} (hp : 0 < p) (hu : p ≤ 1) (ha : 0 ≤ a) (j r : ℕ) :
    value p a j (r+1) ≤ value p a j r := by
  suffices growth p a j r ≤ growth p a j (r+1) from neg_le_neg_iff.mp (Real.exp_le_exp.mp this)
  induction r generalizing j with
  | zero => rw [growth_end]; exact growth_one hp hu ha _ _
  | succ r ih =>
    cases j with
    | zero => rw [growth_slots,growth_slots]
    | succ j => exact growth_compare hp hu (ih j) (ih (j+1))

/-- An upper certificate for the expected value of online selection.
Its sign is opposite to the cost potential used in the entropy test. -/
structure Potential where
  V : ℕ → ℕ → ℝ
  slots : ∀ j r, V j r ≤ V (j+1) r
  time : ∀ j r, V j r ≤ V j (r+1)
  zero_slots : ∀ r, V 0 r = 0
  zero_time : ∀ j, V j 0 = 0

def stoppedPotential {p a : ℝ} (hp : 0 < p) (hu : p ≤ 1) (ha : 0 ≤ a) : Potential where
  V := fun j r => -value p a j r
  slots := fun j r => neg_le_neg (slots_anti hp hu ha j r)
  time := fun j r => neg_le_neg (time_anti hp hu ha j r)
  zero_slots := fun r => by rw [value_zero_slots, neg_zero]
  zero_time := fun j => by rw [value_zero_time, neg_zero]

end SelectionStop
