import FloorCases

/-!
Stationary forecast test.  The main statement uses only an observed first
optimum and a candidate forecast.  No second actual choice, smoothness, or
bounded-value assumption is part of that theorem.  The price q is 1/R.
-/
noncomputable section
namespace Future
namespace ForecastFloor

variable {q x y z : ℝ}

lemma width_pos (q0 : 0 < q) (cheap : q < 1) (x0 : 0 ≤ x) (xy : x < y) :
    0 < width q x y := by
  have a := sub_pos.mpr xy
  have b := mul_pos (sub_pos.mpr cheap) (x0.trans_lt xy)
  exact lt_min (by positivity) (div_pos b (by positivity))

lemma phi_pos (q0 : 0 < q) (cheap : q < 1) (x0 : 0 ≤ x) (xy : x < y) :
    0 < phi q x y := by
  have a := sub_pos.mpr xy
  have p := x0.trans_lt xy
  have b := mul_pos (sub_pos.mpr cheap) p
  have c := width_pos q0 cheap x0 xy
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma phi_le (q x y : ℝ) : phi q x y ≤ (y-x)/4 := min_le_left _ _

lemma phi_mono (q0 : 0 < q) (cheap : q < 1) (x0 : 0 ≤ x)
    (xy : x < y) (yz : y ≤ z) : phi q x y ≤ phi q x z := by
  have py := x0.trans_lt xy
  have pz := py.trans_le yz
  have b := mul_le_mul_of_nonneg_left yz (sub_nonneg.mpr cheap.le)
  have a : width q x y ≤ width q x z := by
    unfold width
    exact min_le_min (by linarith only [yz])
      (div_le_div_of_nonneg_right b (by positivity))
  have c : (y-x)*z ≤ (z-x)*y := by
    linarith only [mul_le_mul_of_nonneg_left yz x0]
  unfold phi
  apply min_le_min (by linarith only [yz])
  apply min_le_min (by linarith only [b])
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have r := mul_le_mul c a (width_pos q0 cheap x0 xy).le
    (mul_nonneg (sub_nonneg.mpr (xy.le.trans yz)) py.le)
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg q)]

end ForecastFloor

namespace Model
open ForecastFloor
variable (M : Model) {x y t w T : ℝ}

/-- The unrestricted stationary floor. The forecast purchase is y and
next wealth is t. Both decisions have the same price. -/
theorem forecast_floor (cheap : M.q < 1) (x0 : 0 ≤ x) (xy : x < y)
    (first : Best M.U M.W M.q M.d (x+M.q*(y+M.q*t)) (y+M.q*t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) t) :
    phi M.q x y < t := by
  by_contra! small
  exact (frameOf cheap x0 xy first pred small).impossible

/-- A direct threshold test at any proposed balance. The threshold may
be applied before a second action is observed, even at equality. -/
theorem forecast_threshold (cheap : M.q < 1) (x0 : 0 ≤ x) (xy : x < y)
    (first : Best M.U M.W M.q M.d (x+M.q*(y+M.q*t)) (y+M.q*t))
    (small : t ≤ phi M.q x y)
    (pred : Best M.U M.W M.q M.e (y+M.q*t) T) :
    t < T := by
  by_contra! bad
  let Y := y+M.q*t-M.q*T
  have ye : y ≤ Y := by
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left bad M.price.le]
  have eq : Y+M.q*T = y+M.q*t := by unfold Y; ring
  have a := M.forecast_floor cheap x0 (xy.trans_le ye)
    (t := T) (by rw [eq]; exact first) (by rw [eq]; exact pred)
  have b := phi_mono M.price cheap x0 xy ye
  exact (not_le_of_gt a) (bad.trans (small.trans b))

/-- An explicit positive lower bound depending on the observed first
purchase and resulting balance alone, with no implicit root. -/
theorem first_choice_floor (cheap : M.q < 1) (x0 : 0 ≤ x) (xw : x < w)
    (first : Best M.U M.W M.q M.d (x+M.q*w) w)
    (pred : Best M.U M.W M.q M.e w T) :
    0 < phi M.q x ((x+w)/2) ∧ phi M.q x ((x+w)/2) < T := by
  let y := (x+w)/2
  have xy : x < y := by unfold y; linarith only [xw]
  have p := phi_pos M.price cheap x0 xy
  refine ⟨p, ?_⟩
  by_contra! bad
  have q := mul_lt_mul_of_pos_right cheap p
  rw [one_mul] at q
  have h : y ≤ w-M.q*T := by
    have a := (mul_le_mul_of_nonneg_left bad M.price.le).trans q.le
    have b := a.trans (phi_le M.q x y)
    unfold y at b ⊢
    linarith only [b,xw]
  have eq : w-M.q*T+M.q*T = w := by ring
  have a := M.forecast_floor cheap x0 (xy.trans_le h)
    (t := T) (by rw [eq]; exact first) (by rw [eq]; exact pred)
  exact (not_le_of_gt a) (bad.trans (phi_mono M.price cheap x0 xy h))

variable {M}

theorem Record.stationary_mistake (D : M.Record M.q x y t)
    (small : t ≤ phi M.q x y)
    (pred : Best M.U M.W M.q M.e (y+M.q*t) T) :
    t < T :=
  M.forecast_threshold D.p₁ D.x₀ D.grew D.one small pred

theorem Record.stationary_strict (D : M.Record M.q x y t)
    (small : t ≤ phi M.q x y) : M.d < M.e := by
  rcases M.ordered.eq_or_lt with e|h
  · have b := D.two
    rw [e] at b
    exact False.elim ((lt_irrefl t) (D.stationary_mistake small b))
  exact h

end Model
end Future
