import Bound

/-!
Secants and order of optimal saving.  The upper and lower comparisons
use strict concavity of current utility alone, even at the boundary.
-/
noncomputable section
namespace Future.ForecastFloor
variable (U : Taste) {x y z r s : ℝ}

def slope (x y : ℝ) : ℝ := (U.u y - U.u x)/(y-x)

lemma slope_eq (h : x < y) :
    (y-x) * slope U x y = U.u y - U.u x := by
  unfold slope
  have hp := sub_pos.mpr h
  field_simp

lemma slope_pos (hx : 0 ≤ x) (h : x < y) : 0 < slope U x y :=
  div_pos (sub_pos.mpr (U.mono _ _ hx h)) (sub_pos.mpr h)

private lemma strict_segment (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    (z-y) * U.u x + (y-x) * U.u z < (z-x) * U.u y := by
  have hp : 0 < z-x := sub_pos.mpr (hxy.trans hyz)
  have a := U.mix x z ((z-y)/(z-x)) hx (hxy.trans hyz)
    (div_pos (sub_pos.mpr hyz) hp)
    ((div_lt_iff₀ hp).2 (by linarith))
  rw [show (z-y)/(z-x)*x + (1-(z-y)/(z-x))*z = y by field_simp; ring] at a
  have m := mul_lt_mul_of_pos_left a hp
  field_simp at m
  linarith

lemma slope_left (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    slope U y z < slope U x z := by
  unfold slope
  apply (div_lt_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr (hxy.trans hyz))).2
  linarith only [strict_segment U hx hxy hyz]

lemma slope_right (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    slope U x z < slope U x y := by
  unfold slope
  apply (div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hyz)) (sub_pos.mpr hxy)).2
  linarith only [strict_segment U hx hxy hyz]

lemma slope_le (hx : 0 ≤ x) (hxy : x < y) (hrs : r < s)
    (hr : x ≤ r) (hs : y ≤ s) : slope U r s ≤ slope U x y := by
  apply le_trans (b := slope U x s)
  · rcases hr.eq_or_lt with e|h
    · rw [e]
    exact (slope_left U hx h hrs).le
  rcases hs.eq_or_lt with e|h
  · rw [e]
  exact (slope_right U hx hxy h).le

lemma slope_lt (hx : 0 ≤ x) (hxy : x < y) (hrs : r < s)
    (hr : x < r) (hs : y ≤ s) : slope U r s < slope U x y :=
  (slope_left U hx hr hrs).trans_le (slope_le U hx hxy (hr.trans hrs) le_rfl hs)

lemma gain_upper {b : ℝ} (h : x < y) (hs : slope U x y ≤ b) :
    U.u y - U.u x ≤ (y-x)*b :=
  (slope_eq U h).symm.le.trans (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le))

lemma gain_lower {b : ℝ} (h : x < y) (hs : b ≤ slope U x y) :
    (y-x)*b ≤ U.u y - U.u x :=
  (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)).trans (slope_eq U h).le

lemma gain_strict {b : ℝ} (h : x < y) (hs : b < slope U x y) :
    (y-x)*b < U.u y - U.u x :=
  (mul_lt_mul_of_pos_left hs (sub_pos.mpr h)).trans_eq (slope_eq U h)

variable {M : Model} {i j : ℝ}

/-- Higher wealth and a weakly larger weight on the continuation
rule out every saving lower than an observed optimizer. -/
lemma saving_order (one : Best M.U M.W M.q M.d x i)
    (two : Best M.U M.W M.q M.e y j) (h : x < y) : i ≤ j := by
  by_contra! bad
  have z := mul_lt_mul_of_pos_left bad M.price
  have x₀ := one.cash
  have hi : x-M.q*i < x-M.q*j := by linarith
  have hj : y-M.q*i < y-M.q*j := by linarith
  have hj₀ : 0 ≤ y-M.q*i := by linarith
  have a := slope_lt M.U x₀ hi hj (by linarith) (by linarith)
  have b := mul_lt_mul_of_pos_left a (sub_pos.mpr hi)
  rw [slope_eq M.U hi,show x-M.q*j-(x-M.q*i) = y-M.q*j-(y-M.q*i) by ring,
      slope_eq M.U hj] at b
  have p := one.opt j two.save (x₀.trans hi.le)
  have q := two.opt i one.save hj₀
  have v := mul_nonneg (sub_nonneg.mpr M.ordered)
    (sub_nonneg.mpr (M.strong two.save bad).le)
  linarith only [b,p,q,v]

end Future.ForecastFloor
