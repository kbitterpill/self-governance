import StoppedBinLimit
import StoppedShortFormula

/-!
# The finite stopped moment tends to the stated Poisson-gamma moment

At fixed k the limiting transform with j slots left is determined by
a first-order recurrence in j. The integration identities from the
small-capacity proof give precisely that recurrence for the gamma law.
-/

open Real Filter Topology intervalIntegral
noncomputable section
namespace SelectionStop

def gammaHit (k : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => exp (-a*k)
  | j+1 => exp (-(k:ℝ)) * Q k a j

theorem gamma_capacity (k : ℕ) (a : ℝ) (j : ℕ) :
    gammaHit k a j = poisson k j + (1-a)*gammaHit k a (j+1) := by
  cases j with
  | zero =>
    rw [gammaHit,gammaHit,poisson,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    have hh : exp (-a*k) = exp (-(k:ℝ))*exp (-(a-1)*k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hh]
    linear_combination exp (-(k:ℝ)) * Q_zero k a
  | succ j =>
    rw [gammaHit,gammaHit,poisson]
    linear_combination exp (-(k:ℝ)) * Q_step k a j

theorem gamma_early {k : ℕ} (hk : 0 < k) (a : ℝ) :
    gammaHit k a k = early k a := by
  rw [show gammaHit k a k = exp (-(k:ℝ)) * Q k a (k-1) by
        conv_lhs => arg 3; rw [← Nat.sub_add_cancel hk]
        rw [gammaHit],
    Q,early,← integral_const_mul]
  apply integral_congr
  intro s _
  dsimp only [arrival,term]
  have hi : exp (-a*((k:ℝ)-s))*exp (-s) = exp (-(k:ℝ))*exp ((a-1)*(s-k)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [hi]
  ring

theorem hit_limit {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 1-a ≠ 0) (j : ℕ) :
    Tendsto (fun n => hit (share k n) a j n) atTop (𝓝 (gammaHit k a j)) := by
  induction j with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hit,gammaHit,mul_assoc,share_mul hn]
  | succ j ih =>
    have hd := discount_limit hk a
    have hh := (ih.sub (bin_limit k j)).div hd ha
    have hlim : (gammaHit k a j - poisson k j)/(1-a) = gammaHit k a (j+1) := by
      rw [div_eq_iff ha]
      linarith only [gamma_capacity k a j]
    rw [hlim] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1,hd.eventually_ne ha] with n hn he
    simp only [Pi.div_apply]
    rw [div_eq_iff he]
    linarith only [hit_capacity (share_pos hk hn) a j n]

theorem tilt_ne_one {k : ℕ} (hk : 0 < k) : 1-tilt k ≠ 0 := by
  intro he
  have hq : (2.7:ℝ)=√k := by
    unfold tilt mesh at he
    rw [← div_eq_mul_one_div] at he
    exact (div_eq_one_iff_eq (by positivity)).mp (sub_eq_zero.mp he).symm
  have hv := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  rw [← hq] at hv
  rcases (show k ≤ 7 ∨ 8 ≤ k by omega) with h|h
  · linarith only [hv,show (k:ℝ) ≤ 7 by exact_mod_cast h]
  · linarith only [hv,show (8:ℝ) ≤ k by exact_mod_cast h]

theorem reference_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => reference (share k n) (tilt k) k n) atTop
      (𝓝 (M k (tilt k))) := by
  rw [M, ← gamma_early hk]
  exact (unfilled_limit k (tilt k)).add (hit_limit hk (tilt_ne_one hk) k)

end SelectionStop
