import UrnBetaODE
import UrnCubic

/-!
# Both signs of the beta stop loss

All expectations against the beta law below are integrals of its
explicit normalized density. The cubic comparison holds at every
nonnegative strike, including those beyond the support.
-/

open Real Set intervalIntegral
noncomputable section
namespace SelectionUrn.Beta

def positivePart (n k : ℕ) (a t y : ℝ) : ℝ :=
  max (a * (n*y-(k:ℝ)) / sigma n k - t) 0

def betaStop (n k : ℕ) (a t : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, positivePart n k a t y * density n k y

def base (a p y : ℝ) : ℝ := if a=1 then y else p

theorem positivePart_scale {n k : ℕ} (hk : 0 < k) (h : k < n)
    {a : ℝ} (ha : a^2=1) (t y : ℝ) :
    sigma n k * positivePart n k a t y =
      n * (base a (atStrike n k a t) y - min y (atStrike n k a t)) := by
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  have hp := atStrike_scale hn k a t
  rw [positivePart, mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_div_cancel₀ _ hs.ne']
  unfold base
  rcases sign_cases ha with rfl|rfl
  · rw [if_pos rfl]
    rcases le_total y (atStrike n k 1 t) with hu|hu
    · rw [min_eq_left hu, sub_self, mul_zero, max_eq_right]
      linarith only [hp, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
    · rw [min_eq_right hu, max_eq_left]
      · linarith only [hp]
      · linarith only [hp, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
  · rw [if_neg (by norm_num : (-1:ℝ) ≠ 1)]
    rcases le_total y (atStrike n k (-1) t) with hu|hu
    · rw [min_eq_left hu, max_eq_left]
      · linarith only [hp]
      · linarith only [hp, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
    · rw [min_eq_right hu, sub_self, mul_zero, max_eq_right]
      linarith only [hp, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

theorem base_mean {n k : ℕ} (hk : 0 < k) (h : k < n) (a p : ℝ) :
    (∫ y in (0:ℝ)..1, base a p y * density n k y) = base a p ((k:ℝ)/n) := by
  by_cases ha : a=1
  · simp only [base, if_pos ha, density_mean hk h]
  · simp only [base, if_neg ha, integral_const_mul, density_total hk h, mul_one]

theorem betaStop_scale {n k : ℕ} (hk : 0 < k) (h : k < n)
    {a t : ℝ} (ha : a^2=1) (hp : atStrike n k a t ∈ Icc (0:ℝ) 1) :
    sigma n k * betaStop n k a t =
      n * base a (atStrike n k a t) ((k:ℝ)/n) - benchmark n k (atStrike n k a t) := by
  let p := atStrike n k a t
  have hd := density_cont n k
  have hc : Continuous (fun y => base a p y * density n k y) := by
    by_cases hu : a=1 <;> simp only [base, hu, if_true, if_false] <;> fun_prop
  have he : Continuous (fun y => min y p * density n k y) := by fun_prop
  calc
    _ = ∫ y in (0:ℝ)..1, n * (base a p y * density n k y - min y p * density n k y) := by
      rw [betaStop, ← integral_const_mul]
      apply integral_congr
      intro y _
      dsimp only
      rw [← mul_assoc, positivePart_scale hk h ha, ← sub_mul, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_sub (hc.intervalIntegrable _ _) (he.intervalIntegrable _ _),
          base_mean hk h, mul_sub, ← beta_layer hk h hp]

theorem betaStop_eq {n k : ℕ} (hk : 0 < k) (h : k < n)
    {a t : ℝ} (ha : a^2=1) (hp : atStrike n k a t ∈ Icc (0:ℝ) 1) :
    betaStop n k a t = potential n k a t := by
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  apply mul_left_cancel₀ hs.ne'
  rw [betaStop_scale hk h ha hp, potential, mul_add, mul_div_cancel₀ _ hs.ne']
  have hx := atStrike_scale hn k a t
  rcases sign_cases ha with rfl|rfl
  · rw [base, if_pos rfl, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    ring
  · rw [base, if_neg (by norm_num : (-1:ℝ) ≠ 1)]
    linarith only [hx]

theorem betaStop_nonneg {n k : ℕ} (hk : 0 < k) (h : k < n) (a t : ℝ) :
    0 ≤ betaStop n k a t :=
  intervalIntegral.integral_nonneg zero_le_one
    (fun _ hy => mul_nonneg (le_max_right _ _) (density_nonneg hk h hy))

/-- The analytic lower barrier against the normalized beta law. -/
theorem beta_barrier {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a t : ℝ} (ha : a^2=1) (ht : 0 ≤ t) :
    Barrier.lower t ≤ betaStop n k a t := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  rcases le_total t 1.6 with hu|hu
  · rw [betaStop_eq hk h ha (strike_mem hm hr ha ⟨ht,hu⟩)]
    exact potential_barrier hm hr ha t ⟨ht,hu⟩
  · rw [Barrier.lower_late hu]
    exact betaStop_nonneg hk h a t

theorem stop_comparison {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a t : ℝ} (ha : a^2=1) (ht : 0 ≤ t) :
    stop n k a t - betaStop n k a t ≤ 0.010 := by
  linarith only [Barrier.urn_upper hm hr ha ht, beta_barrier hm hr ha ht]

end SelectionUrn.Beta
