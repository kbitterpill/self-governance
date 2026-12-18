import BoundarySaving
import Mathlib.Analysis.MeanInequalities

/-!
Elementary slope estimates used to prove propagation of holding at equality.
The subdivision lemma requires no continuity or differentiability of f.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market.HoldSpread

/-- An error quadratic in the length of each step disappears on repeated
bisection. The linear term is unchanged. -/
lemma subdivide (f : ℝ → ℝ) {a b L C : ℝ} (hab : a ≤ b)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b →
      f y - f x ≤ L*(y-x) + C*(y-x)^2) :
    f b - f a ≤ L*(b-a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have split (n : ℕ) : ∀ x y, a ≤ x → x < y → y ≤ b →
      f y - f x ≤ L*(y-x) + C*(y-x)^2*(1/2:ℝ)^n := by
    induction n with
    | zero =>
      intro x y hx hxy hy
      simpa only [pow_zero,mul_one] using step x y hx hxy hy
    | succ n ih =>
      intro x y hx hxy hy
      let t := (x+y)/2
      have hxt : x < t := by unfold t;linarith
      have hty : t < y := by unfold t;linarith
      have u := ih x t hx hxt (hty.le.trans hy)
      have v := ih t y (hx.trans hxt.le) hty hy
      rw [pow_succ (1/2:ℝ) n]
      unfold t at u v
      linarith only [u,v]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)
  have h := (ht.const_mul (C*(b-a)^2)).const_add (L*(b-a))
  rw [mul_zero,add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall (fun n => split n a b le_rfl hlt le_rfl))

def slopeU (P : Market) (y : ℝ) := P.d * y^(-P.γ)

lemma positive (P : Market) {y : ℝ} (hy : 0 < y) : 0 < slopeU P y :=
  mul_pos P.d_pos (Real.rpow_pos_of_pos hy _)

lemma decreasing (P : Market) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    slopeU P y ≤ slopeU P x :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr P.gamma_pos.le)) P.d_pos.le

lemma power_id (P : Market) {x : ℝ} (hx : 0 < x) :
    x * x^(-P.γ) = x^P.d := by
  calc
    _ = x^(1:ℝ) * x^(-P.γ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, ← sub_eq_add_neg];rfl

/-- The size of a change in marginal utility follows from the monotonicity
of both marginal utility and utility. -/
lemma variation (P : Market) {ρ a b : ℝ} (hr : 0 < ρ) (ha : ρ ≤ a) (hb : a ≤ b) :
    ρ*(slopeU P a - slopeU P b) ≤ slopeU P b*(b-a) := by
  have ha0 := hr.trans_le ha
  have hb0 := ha0.trans_le hb
  have h := Real.rpow_le_rpow ha0.le hb P.d_pos.le
  rw [← power_id P ha0, ← power_id P hb0] at h
  refine (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (decreasing P ha0 hb))).trans ?_
  unfold slopeU
  linarith only [mul_le_mul_of_nonneg_left h P.d_pos.le]

/-- Tangency at a positive level allows comparison even to consumption zero. -/
lemma tangent (P : Market) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ P.d ≤ a ^ P.d + slopeU P a * (b-a) := by
  have hd : P.d + P.γ = 1 := sub_add_cancel _ _
  have h₁ := Real.geom_mean_le_arith_mean2_weighted
    P.d_pos.le P.gamma_pos.le hb ha.le hd
  calc
    _ = b ^ P.d * a ^ P.γ * a ^ (-P.γ) := by
      rw [mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (P.d * b + P.γ * a) * a ^ (-P.γ) :=
      mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos ha _).le
    _ = _ := by rw [← power_id P ha, slopeU, show P.γ = 1-P.d by linarith]; ring

end GlobalStrictSaving.Market.HoldSpread
