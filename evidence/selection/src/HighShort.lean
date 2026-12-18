import HighCentral

/-!
# Zero, one or two rejections

The exact central mass falls as k increases at fixed r=n-k. A tangent
to the cubic at a rational upper bound for 1/√k controls its entire
interval. The tightest endpoint occurs with two rejections.
-/

open Real Selection.Midpoint SelectionUrn
noncomputable section
namespace SelectionHigh

def budget (r b z : ℝ) := (1+r*z^2)*(0.153+0.060*z) - r*b*z

private theorem budget_tangent {r b z u : ℝ} (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hu : z ≤ u)
    (hs : 0.060-r*b + 0.306*r*u + 0.180*r*u^2 ≤ 0) :
    budget r b u ≤ budget r b z := by
  have hp : 0 ≤ u := hz.trans hu
  have h1 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) hs
  have h2 : 0 ≤ r*(0.153+0.060*(z+2*u))*(z-u)^2 := by positivity
  unfold budget
  linarith only [h1,h2]

private theorem budget_one {z b : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.5)
    (hb : b ≤ 0.4096) : 0.023 < budget 1 b z := by
  have h := budget_tangent (r := 1) (b := 0.4096) (by norm_num) hz hu (by norm_num)
  unfold budget at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right hb hz]

private theorem budget_two {z b : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.353554)
    (hb : b ≤ 0.301989888) : 0.0042 < budget 2 b z := by
  have h := budget_tangent (r := 2) (b := 0.301989888) (by norm_num) hz hu (by norm_num)
  unfold budget at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right hb hz]

private theorem budget_short {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hm : 39*n ≤ 50*k) (hr : n ≤ k+2) :
    0.004 < budget (n-k:ℝ) (central n k) (1/√(k:ℝ)) := by
  have hz : 0 ≤ 1/√(k:ℝ) := by positivity
  rcases (show n=k ∨ n=k+1 ∨ n=k+2 by omega) with rfl|rfl|rfl
  · unfold budget
    linarith
  · have h4 : 4 ≤ k := by omega
    have hu : 1/√(k:ℝ) ≤ 0.5 := by
      rw [one_div_le (by positivity) (by norm_num)]
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      norm_num
      exact_mod_cast h4
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    exact lt_trans (by norm_num) (budget_one hz hu (central_one h4))
  · have h8 : 8 ≤ k := by omega
    have hu : 1/√(k:ℝ) ≤ 0.353554 := by
      rw [one_div_le (by positivity) (by norm_num)]
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      norm_num
      linarith only [show (8:ℝ) ≤ k by exact_mod_cast h8]
    rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_left]
    exact lt_trans (by norm_num) (budget_two hz hu (central_two h8))

private theorem central_identity {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    (1-(n-k:ℝ)/n*central n k)*k = binCount n k ((k:ℝ)/n) := by
  change _ = Beta.benchmark n k ((k:ℝ)/n)
  rcases h.eq_or_lt with rfl|h
  · rw [div_self (by positivity : (k:ℝ) ≠ 0),Beta.benchmark_one le_rfl]
    ring
  · have he := Beta.central_gap hk h
    unfold scaleSq at he
    unfold central
    linear_combination he

theorem short_scalar {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hm : 39*n ≤ 50*k)
    (hr : n ≤ k+2) {β : ℝ} (hb : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β+0.004*√k/n)*k ≤ binCount n k ((k:ℝ)/n) := by
  have hn' : 0 < n := by omega
  have hs := budget_short hk hn hm hr
  unfold budget at hs
  rw [show 1+(n-k:ℝ)*(1/√(k:ℝ))^2 = n/(k:ℝ) by
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring, ← div_eq_mul_one_div (0.060:ℝ)] at hs
  have hq := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ n/(k:ℝ))
  have hd : 0.004+(n-k:ℝ)*central n k*(1/√k) ≤
      n/(k:ℝ)*(√k*(1-β)) := by linarith only [hs,hq]
  have hu := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (k:ℝ))
  rw [add_mul, mul_assoc ((n-k:ℝ)*central n k), one_div, inv_mul_cancel₀ (by positivity),
    mul_one, mul_assoc ((n:ℝ)/k), mul_right_comm (√k) (1-β),
    Real.mul_self_sqrt (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at hu
  rw [← central_identity hk hn]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  field_simp
  linarith only [hu]

theorem short_law {ι : Type*} [Fintype ι] (D : Law ι)
    {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hm : 39*n ≤ 50*k)
    (hr : n ≤ k+2) {β : ℝ} (hb : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β+0.004*√k/n)*D.prophet n k ≤ D.online n k :=
  static_compare D hk hn (short_scalar hk hn hm hr hb)

end SelectionHigh
