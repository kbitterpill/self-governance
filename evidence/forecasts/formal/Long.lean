import FloorSlopes
import PriceDual

/-!
A larger first transfer gives a stronger lower bound on the forecast.
All marginal comparisons below are finite secants. They allow zero saving,
a jump of utility at zero and ties among optimizing forecasts.
-/

noncomputable section

namespace Future.Model
open ForecastFloor
variable {M : Model} {p x y t z T s X Y : ℝ}

/-- A small increase in saving at either the actual or the forecast optimum
compares the secants on [X,x] and [s,Y]. Both endpoints may bind. -/
private lemma stepSlope {k : ℝ} (cheap : M.q < 1)
    (hk : M.d ≤ k) (best : Best M.U M.W M.q k (y+M.q*t) t)
    (ht : t ≤ X) (hx : X < x) (hs : 0 ≤ s) (hY : s < Y) (hy : Y ≤ y) :
    M.d * slope M.U X x < M.q * slope M.U s Y := by
  let v := min (x-X) (Y-s)
  have v0 : 0 < v := lt_min (sub_pos.mpr hx) (sub_pos.mpr hY)
  have v1 : v ≤ x-X := min_le_left _ _
  have v2 : v ≤ Y-s := min_le_right _ _
  have qv := mul_pos M.price v0
  have sep : s < y-M.q*v := by
    linarith only [hy,v2,mul_lt_mul_of_pos_right cheap v0]
  have low : t < t+v := lt_add_of_pos_right _ v0
  have high : y-M.q*v < y := sub_lt_self _ qv
  have left := slope_le M.U best.save low hx ht (by linarith only [v1,ht])
  have right := slope_lt M.U hs hY high sep hy
  have lower : v*slope M.U X x ≤ M.W (t+v) - M.W t := by
    have h := gain_lower M.U low left
    rw [add_sub_cancel_left] at h
    exact h.trans (M.rises best.save low.le)
  have cap : M.U.u y - M.U.u (y-M.q*v) < M.q*v*slope M.U s Y := by
    have h := mul_lt_mul_of_pos_left right (sub_pos.mpr high)
    rw [slope_eq M.U high, sub_sub_cancel] at h
    exact h
  have eq : y+M.q*t-M.q*(t+v)=y-M.q*v := by ring
  have dev := best.opt (t+v) (best.save.trans low.le) (by rw [eq]; exact hs.trans sep.le)
  rw [eq,add_sub_cancel_right] at dev
  have larger := mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (M.strong best.save low).le)
  apply lt_of_mul_lt_mul_left _ v0.le
  linarith only [dev,larger,cap,mul_le_mul_of_nonneg_left lower M.pos.le]

/-- Preserve the forecast carry T at the smaller budget X + qT. -/
private lemma transferCost (hp : 0 ≤ p) (one : Best M.U M.W p M.d (x+p*z) z)
    (pred : Best M.U M.W M.q M.e z T) (eq : z = Y+M.q*T)
    (low : 0 ≤ X) (high : X ≤ Y) (hs : s = X+M.q*T) :
    M.U.u (x+p*z-p*s) ≤ M.d*M.U.u Y + (1-M.d)*M.U.u s
        + (M.U.u x - M.U.u X) := by
  have qT := mul_nonneg M.price.le pred.save
  have xs : X ≤ s := by linarith only [hs,qT]
  have step := M.compare low high hs eq pred
  have u := mul_le_mul_of_nonneg_right M.allowance.le
    (sub_nonneg.mpr (M.U.inc low xs))
  have cash : 0 ≤ x+p*z-p*s := by
    have zlo : s ≤ z := by linarith only [hs,eq,high]
    have hx := one.cash
    linarith [mul_le_mul_of_nonneg_left zlo hp]
  have dev := one.opt s (low.trans xs) cash
  rw [add_sub_cancel_right] at dev
  linarith only [dev,u,mul_le_mul_of_nonneg_left step M.pos.le]

/-- The ordinary shorter transfer, retaining the actual effective discount. -/
private lemma shortStep (one : Best M.U M.W p M.d (x+p*z) z)
    (pred : Best M.U M.W M.q M.e z T) (hp : 0 ≤ p)
    (eq : z = Y+M.q*T) (hx : 0 ≤ x) (up : x < Y) :
    (p-M.d)*(Y-x) ≤ (1-M.d)*(M.q*T) := by
  let s := x+M.q*T
  have hs : 0 ≤ s := add_nonneg hx (mul_nonneg M.price.le pred.save)
  have cap := transferCost hp one pred eq hx up.le (show s = x+M.q*T from rfl)
  rw [sub_self,add_zero] at cap
  have h1 := M.ordered.trans M.el.le
  have d0 := M.pos.le
  have Y0 := hx.trans up.le
  have mix := M.U.concave Y s M.d Y0 hs d0 h1
  have first := cap.trans mix
  have low : 0 ≤ M.d*Y+(1-M.d)*s :=
    add_nonneg (mul_nonneg d0 Y0) (mul_nonneg (sub_nonneg.mpr h1) hs)
  by_contra! bad
  have larger : M.d*Y+(1-M.d)*s < x+p*z-p*s := by
    rw [eq]
    dsimp [s]
    linarith only [bad]
  exact (not_lt_of_ge first) (M.U.mono _ _ low larger)

/-- If d is below 1−q, the short transfer already suffices because the two
observed prices satisfy p(1−q) ≤ q². -/
private lemma shortRate {q d b h : ℝ} (hq : 0 < q) (hp : q ≤ p) (p1 : p < 1)
    (rate : p*(1-q) ≤ q*q) (weak : d < 1-q)
    (up : 0 < b) (small : h < b) (cap : (p-d)*b ≤ (1-d)*h) :
    (p-q)*b < p*(1-q)*h := by
  have hq1 := hp.trans_lt p1
  have improve : (p+q-1)*b < q*h := by
    linarith only [cap,mul_pos (sub_pos.mpr weak) (sub_pos.mpr small)]
  have move := mul_nonneg (sub_nonneg.mpr p1.le) (sub_nonneg.mpr rate)
  have coeff : q*(p-q) ≤ p*(1-q)*(p+q-1) := by linarith only [move]
  apply lt_of_mul_lt_mul_left _ hq.le
  linarith only [mul_le_mul_of_nonneg_right coeff up.le,
    mul_lt_mul_of_pos_left improve (mul_pos (hq.trans_le hp) (sub_pos.mpr hq1))]

/-- At large effective discounts, the long transfer and the two secants
bound the quantity sacrificed. -/
private lemma longRate (hd : M.d < M.q) (patient : 1-M.q ≤ M.d)
    (hx : X < x) (hs : 0 ≤ s) (hY : s < Y)
    (cap : (1-M.d)*(M.U.u Y - M.U.u s) ≤ M.U.u x - M.U.u X)
    (rates : M.d*slope M.U X x < M.q*slope M.U s Y) :
    (1-M.q)*(Y-s) < x-X := by
  have right := slope_pos M.U hs hY
  have mult : M.q*(1-M.q) ≤ M.d*(1-M.d) := by
    linarith only [mul_nonneg (sub_nonneg.mpr patient) (sub_nonneg.mpr hd.le)]
  have bound : M.d*(1-M.d)*(Y-s) < M.q*(x-X) := by
    apply lt_of_mul_lt_mul_left _ right.le
    have amount := mul_le_mul_of_nonneg_left cap M.pos.le
    rw [← slope_eq M.U hx,← slope_eq M.U hY] at amount
    linarith only [amount,mul_lt_mul_of_pos_left rates (sub_pos.mpr hx)]
  apply lt_of_mul_lt_mul_left _ M.price.le
  linarith only [bound,mul_le_mul_of_nonneg_right mult (sub_nonneg.mpr hY.le)]

/-- Give the first consumer the entire predicted purchase Y. This reduces
the transfer by (Y−x)/p. Only the smaller of t and T needs to lie below X. -/
private lemma longStep {k : ℝ} (hk : M.d ≤ k)
    (one : Best M.U M.W p M.d (x+p*z) z)
    (two : Best M.U M.W M.q k (y+M.q*t) t)
    (pred : Best M.U M.W M.q M.e z T) (zh : z = y+M.q*t)
    (eq : z = Y+M.q*T) (hp : M.q ≤ p) (p1 : p < 1)
    (patient : 1-M.q ≤ M.d)
    (up : x < Y) (small : M.q*T < Y-x)
    (room : (1-p)*(Y-x) ≤ p*(x-min t T)) :
    (p-M.q)*(Y-x) < p*(1-M.q)*(M.q*T) := by
  let X := Y-(Y-x)/p
  let s := X+M.q*T
  have p0 := M.price.trans_le hp
  have cheap := hp.trans_lt p1
  have pay : p*(Y-X) = Y-x := by
    dsimp [X]
    rw [sub_sub_cancel,mul_div_cancel₀ _ p0.ne']
  have hmin : min t T ≤ X := by
    apply le_of_mul_le_mul_left _ p0
    linarith only [room,pay]
  have low : 0 ≤ X := (le_min two.save pred.save).trans hmin
  have hx : X < x := by
    apply lt_of_mul_lt_mul_left _ p0.le
    linarith only [pay,mul_pos (sub_pos.mpr p1) (sub_pos.mpr up)]
  have hs : 0 ≤ s := add_nonneg low (mul_nonneg M.price.le pred.save)
  have hY : s < Y := by dsimp [s]; linarith only [small,hx]
  have slopeCost : M.d*slope M.U X x < M.q*slope M.U s Y := by
    rcases le_total t T with lower|lower
    · rw [min_eq_left lower] at hmin
      have yY : Y ≤ y := by
        linarith only [eq,zh,mul_le_mul_of_nonneg_left lower M.price.le]
      exact stepSlope cheap hk two hmin hx hs hY yY
    · rw [min_eq_right lower] at hmin
      rw [eq] at pred
      exact stepSlope cheap M.ordered pred hmin hx hs hY le_rfl
  have hd : M.d < M.q := by
    have order := slope_le M.U low hx hY
      (show X ≤ s from le_add_of_nonneg_right (mul_nonneg M.price.le pred.save)) up.le
    apply lt_of_mul_lt_mul_right _ (slope_pos M.U low hx).le
    exact slopeCost.trans_le (mul_le_mul_of_nonneg_left order M.price.le)
  have cap := transferCost p0.le one pred eq low (hx.trans up).le
    (show s = X+M.q*T from rfl)
  have purchase : x+p*z-p*s = Y := by
    rw [eq]
    dsimp [s]
    linarith only [pay]
  rw [purchase] at cap
  have loss : (1-M.d)*(M.U.u Y - M.U.u s) ≤ M.U.u x - M.U.u X := by
    linarith only [cap]
  have strict := mul_lt_mul_of_pos_left (longRate hd patient hx hs hY loss slopeCost) p0
  dsimp [s] at strict
  linarith only [strict,pay,congrArg (fun v : ℝ => M.q*v) pay]

/-- The comparison at z can come from the observed second optimizer or
from the forecast itself. The available room matters only under a putative
violation of the forecast bound. -/
private lemma improve {k : ℝ} (hk : M.d ≤ k) (hp : M.q ≤ p) (p1 : p < 1)
    (rate : p*(1-M.q) ≤ M.q*M.q) (xz : x < z)
    (one : Best M.U M.W p M.d (x+p*z) z)
    (two : Best M.U M.W M.q k (y+M.q*t) t)
    (pred : Best M.U M.W M.q M.e z T) (zh : z = y+M.q*t)
    (room : (p-M.q+p*(1-M.q))*(M.q*T) ≤ (p-M.q)*(z-x) →
      (1-p)*(z-M.q*T-x) ≤ p*(x-min t T)) :
    (p-M.q)*(z-x) < (p-M.q+p*(1-M.q))*(M.q*T) := by
  have p0 := M.price.trans_le hp
  have cheap := hp.trans_lt p1
  have qT := mul_nonneg M.price.le pred.save
  let Y := z-M.q*T
  have eq : z = Y+M.q*T := by dsimp [Y]; ring
  have x0 := one.cash
  rw [add_sub_cancel_right] at x0
  by_contra! bad
  have bound : p*(1-M.q)*(M.q*T) ≤ (p-M.q)*(Y-x) := by
    dsimp [Y]
    linarith only [bad]
  have up : x < Y := by
    by_contra! low
    have small : 0 < M.q*T := by linarith only [low,eq,xz]
    have sign := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr low)
    exact (not_lt_of_ge (bound.trans sign)) (mul_pos (mul_pos p0 (sub_pos.mpr cheap)) small)
  have small : M.q*T < Y-x := by
    have coeff : p-M.q < p*(1-M.q) := by
      linarith only [mul_pos M.price (sub_pos.mpr p1)]
    apply lt_of_mul_lt_mul_left _ (mul_pos p0 (sub_pos.mpr cheap)).le
    exact bound.trans_lt (mul_lt_mul_of_pos_right coeff (sub_pos.mpr up))
  apply not_lt_of_ge bound
  rcases lt_or_ge M.d (1-M.q) with weak|patient
  · exact shortRate M.price hp p1 rate weak (sub_pos.mpr up) small
      (shortStep one pred p0.le eq x0 up)
  · exact longStep hk one two pred zh eq hp p1 patient up small (room bad)

/-- For p = 1/r and q = 1/R, the two extra inequalities are precisely
r ≥ R(R−1) and t ≤ x−(r−1)(z−x), with z = y + qt. -/
theorem Record.long_bound (D : M.Record p x y t)
    (rate : p*(1-M.q) ≤ M.q*M.q)
    (room : (1-p)*(y+M.q*t-x) ≤ p*(x-t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) T) :
    (p-M.q)*(y+M.q*t-x) < (p-M.q+p*(1-M.q))*(M.q*T) := by
  have p0 := M.price.trans_le D.p₀
  have xz := D.grew.trans_le (le_add_of_nonneg_right (mul_nonneg M.price.le D.two.save))
  refine improve le_rfl D.p₀ D.p₁ rate xz D.one D.two pred rfl (fun _ => ?_)
  have carry := mul_nonneg (sub_nonneg.mpr D.p₁.le) (mul_nonneg M.price.le pred.save)
  have order := mul_le_mul_of_nonneg_left (min_le_left t T) p0.le
  linarith only [room,carry,order]

/-- Both conclusions in the paper, with c = (R−r)/(R−1). -/
theorem Record.long_step (D : M.Record p x y t)
    (rate : p*(1-M.q) ≤ M.q*M.q)
    (room : (1-p)*(y+M.q*t-x) ≤ p*(x-t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) T) :
    let c := (p-M.q)/(p*(1-M.q))
    M.R*c/(1+c)*(y+M.q*t-x) < T ∧
    (c*(y-x)-M.q*t)/(1+c) < y-(y+M.q*t-M.q*T) := by
  let c := (p-M.q)/(p*(1-M.q))
  have den := mul_pos (M.price.trans_le D.p₀) (sub_pos.mpr (D.p₀.trans_lt D.p₁))
  have c0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr D.p₀) den.le
  have c1 : 0 < 1+c := add_pos_of_pos_of_nonneg one_pos c0
  have diff : c*(y+M.q*t-x) < (1+c)*(M.q*T) := by
    apply lt_of_mul_lt_mul_right _ den.le
    have eq : c*(p*(1-M.q)) = p-M.q := div_mul_cancel₀ _ den.ne'
    linarith only [D.long_bound rate room pred,
      congrArg (fun v : ℝ => v*(y+M.q*t-x)) eq, congrArg (fun v : ℝ => v*(M.q*T)) eq]
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ c1).mpr
    have h := mul_lt_mul_of_pos_left diff M.Rpos
    linarith only [h,congrArg (fun v : ℝ => v*((1+c)*T)) M.Rq]
  · apply (div_lt_iff₀ c1).mpr
    linarith only [diff]

/-- The strict lower bound on predicted carry, expressed from the first
purchase and next balance alone. -/
def longFloor (M : Model) (p x z : ℝ) : ℝ :=
  (p-M.q)*(z-x)/((p-M.q+p*(1-M.q))*M.q)

/-- With enough room in the first choice, the second choice can be left
entirely unobserved. Check the room inequality at the proposed threshold.
Then at every lower T the forecast itself supplies the secant comparison. -/
theorem initial_long_step (hp : M.q ≤ p) (p1 : p < 1)
    (rate : p*(1-M.q) ≤ M.q*M.q) (xz : x < z)
    (room : (p-(1-p)*M.q)*M.longFloor p x z ≤ x-(1-p)*z)
    (one : Best M.U M.W p M.d (x+p*z) z)
    (pred : Best M.U M.W M.q M.e z T) :
    M.longFloor p x z < T := by
  have p0 := M.price.trans_le hp
  have q1 := hp.trans_lt p1
  have den := mul_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp)
    (mul_pos p0 (sub_pos.mpr q1))) M.price
  have coeff : 0 < p-(1-p)*M.q := by linarith only [hp,mul_pos p0 M.price]
  have zh : z = z-M.q*T+M.q*T := (sub_add_cancel z (M.q*T)).symm
  have two : Best M.U M.W M.q M.e (z-M.q*T+M.q*T) T := by
    rw [sub_add_cancel]
    exact pred
  apply (div_lt_iff₀ den).mpr
  rw [mul_comm T,mul_assoc]
  apply improve M.ordered hp p1 rate xz one two pred zh
  intro bad
  have th : T ≤ M.longFloor p x z := by
    apply (le_div_iff₀ den).mpr
    rw [mul_comm T,mul_assoc]
    exact bad
  rw [min_self]
  linarith only [room,mul_le_mul_of_nonneg_left th coeff.le]

/-- The example needs only the observed first decision to bound the forecast. -/
theorem strong_initial_example (M : Model) (q : M.q = 25/26)
    (one : Best M.U M.W (50/51) M.d (104+(50/51)*154) 154)
    (T : ℝ) (pred : Best M.U M.W M.q M.e 154 T) : 52/3 < T := by
  have calcFloor : M.longFloor (50/51) 104 154 = 52/3 := by
    unfold longFloor
    rw [q]
    norm_num
  rw [← calcFloor]
  exact initial_long_step (by rw [q]; norm_num) (by norm_num) (by rw [q]; norm_num)
    (by norm_num) (by rw [calcFloor,q]; norm_num) one pred

/-- The opening record of the paper. The second observation permits a
comparison between this prediction and the realized saving 26/25. -/
theorem strong_example (M : Model) (q : M.q = 25/26)
    (D : M.Record (50/51) 104 153 (26/25)) (T : ℝ)
    (pred : Best M.U M.W M.q M.e 154 T) : 52/3 < T := by
  have first := D.one
  rw [show (153:ℝ)+M.q*(26/25)=154 by rw [q]; norm_num] at first
  exact M.strong_initial_example q first T pred

end Future.Model
