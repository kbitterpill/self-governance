import Offer
import PriceContact
import FloorRoot
import Intense
import Contact
import Powers

/-!
The main theorem is Future.Model.saving_forecast. It takes one optimizing
choice at the constant price. It constrains every optimizer the consumer
forecasts at the balance chosen. A second actual decision then gives the
record theorem. The comparison covers unknown preferences and parameters.
-/
noncomputable section
namespace Future.Model
variable (M : Model) {z T x y t n : ℝ}

theorem preserve (cheap : M.q < 1) (delay : M.Delay)
    (small : M.A < 1) (hn : 1 < n) (hf : M.R < M.fn n) (hz : 0 < z)
    (policy : Best M.U M.W M.q M.e z T) :
    (M.fn n - M.R)*z ≤ n*M.A^(n-1)*(M.D-1)*T := by
  obtain ⟨d,h⟩ := growth cheap delay hn hf
  have mono : StrictMonoOn M.W (Set.Ici 0) := by
    intro i hi j _ l
    exact M.strong hi l
  obtain ⟨_,_,_,_,J⟩ := Price.witness M.zero mono hz hn h
  exact M.global_share hn hf small d J policy

theorem cash_order {p : ℝ} (q1 : M.q < 1) (hp : M.q ≤ p) (x0 : 0 ≤ x) (ts : T < z)
    (first : Best M.U M.W p M.d (x+p*z) z)
    (forecast : Best M.U M.W M.q M.e z T) : z ≤ x+M.q*z := by
  have hq := M.price
  have pos := sub_pos.mpr ts
  have gain := mul_pos hq pos
  have total := mul_le_mul_of_nonneg_right hp pos.le
  have l := first.opt T forecast.save
    (by linarith only [total,gain,x0])
  rw [add_sub_cancel_right] at l
  have z0 := first.save
  have right := sub_nonneg.mpr (mul_le_of_le_one_left z0 q1.le)
  have u := forecast.opt z z0 right
  by_contra! small
  have i : x < x+M.q*(z-T) := by linarith
  have j : z-M.q*z < z-M.q*T := by linarith
  have lo : x < z-M.q*z := by linarith
  have hi : x+M.q*(z-T) < z-M.q*T := by linarith
  have C := Future.ForecastFloor.slope_lt M.U x0 i j lo hi.le
  have K := mul_lt_mul_of_pos_left C (sub_pos.mpr i)
  rw [Future.ForecastFloor.slope_eq M.U i,
      show x+M.q*(z-T)-x=z-M.q*T-(z-M.q*z) by ring,
      Future.ForecastFloor.slope_eq M.U j] at K
  have H := M.U.inc (x0.trans i.le)
    (show x+M.q*(z-T) ≤ x+p*z-p*T by linarith only [total])
  have f := mul_nonneg (sub_nonneg.mpr M.ordered)
    (sub_nonneg.mpr (M.strong forecast.save ts).le)
  linarith only [l,u,K,H,f]

/-- Only one purchase and next balance are observed. The forecast choice
is any optimizer, with no tie-breaking assumptions or imposed shape of W. -/
theorem saving_any_intro {p : ℝ} (hp : M.q ≤ p) (p1 : p < 1) (delay : M.Delay)
    (x0 : 0 < x) (xz : x < z)
    (first : Best M.U M.W p M.d (x+p*z) z)
    (forecast : Best M.U M.W M.q M.e z T) :
    min (x/5) ((z-x)/(8+M.q)) < T := by
  have cheap := hp.trans_lt p1
  by_contra! hyp
  have ht := forecast.save
  have mp := M.price
  have den : 0 < 8+M.q := by linarith
  have tt := (le_div_iff₀ den).mp (le_min_iff.mp hyp).2
  have tx : 5*T ≤ x := by linarith only [(le_min_iff.mp hyp).1]
  have ty : 8*T ≤ (z-M.q*T)-x := by linarith only [tt]
  have xy : x < z-M.q*T := by
    rcases ht.eq_or_lt with e|e
    · simpa [← e] using xz
    · linarith
  have z0 := x0.trans xz
  have ts : T < z := by linarith only [tx,x0,xz]
  have o := M.cash_order cheap hp x0.le ts first forecast
  have first' : Best M.U M.W p M.d (x+p*(z-M.q*T+M.q*T)) (z-M.q*T+M.q*T) :=
    by simpa using first
  have next' : Best M.U M.W M.q M.e (z-M.q*T+M.q*T) T := by simpa using forecast
  obtain ⟨ha,hA,hc,hg⟩  := introductory hp p1 x0 xy first' next' tx ty
  obtain ⟨n,hn,hf,hmargin⟩ := parameter cheap ha hA hc hg
  have H := M.preserve cheap delay hA hn hf z0 forecast
  have pressure : (M.fn n-M.R)*z < (M.fn n-M.R)*(8*M.R)*T := by
    rcases ht.eq_or_lt with e|e
    · rw [← e,mul_zero] at H
      exact False.elim ((not_lt.mpr H) (mul_pos (sub_pos.mpr hf) z0))
    · exact lt_of_le_of_lt H (mul_lt_mul_of_pos_right hmargin e)
  have b : 8*T ≤ M.q*z := by linarith only [o,tt,mul_nonneg mp.le ht]
  have c := mul_le_mul_of_nonneg_left b M.Rpos.le
  rw [← mul_assoc M.R M.q z,M.Rq, one_mul] at c
  linarith only [pressure,mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hf.le)]

theorem saving_forecast (cheap : M.q < 1) (delay : M.Delay)
    (x0 : 0 < x) (xz : x < z)
    (first : Best M.U M.W M.q M.d (x+M.q*z) z)
    (forecast : Best M.U M.W M.q M.e z T) :
    min (x/5) ((z-x)/(8+M.q)) < T :=
  M.saving_any_intro le_rfl cheap delay x0 xz first forecast

theorem observed (cheap : M.q < 1) (delay : M.Delay)
    (x0 : 0 < x) (xy : x < y) (tx : 5*t ≤ x) (ty : 8*t ≤ y-x)
    (first : Best M.U M.W M.q M.d (x+M.q*(y+M.q*t)) (y+M.q*t))
    (two : Best M.U M.W M.q M.d (y+M.q*t) t) :
    M.d < M.e ∧ ¬ Concave M.W ∧
      (∀ T, Best M.U M.W M.q M.e (y+M.q*t) T → t < T) := by
  have q := M.price
  have D : M.Record M.q x y t :=
    ⟨le_rfl,cheap,x0.le,xy,by linarith,first,two⟩
  have all : ∀ T, Best M.U M.W M.q M.e (y+M.q*t) T → t < T := by
    intro h F
    have bound := M.saving_forecast cheap delay x0
      (show x < y+M.q*t by linarith [mul_nonneg q.le two.save]) first F
    apply lt_of_le_of_lt _ bound
    apply le_min
    · linarith
    · apply (le_div_iff₀ (by linarith : 0 < 8+M.q)).mpr
      linarith
  refine ⟨?_,D.bend,all⟩
  rcases M.ordered.eq_or_lt with k|k
  · rw [k] at two
    exact False.elim ((lt_irrefl _) (all t two))
  · exact k

/-- The same amounts and 4 percent interest from the start. -/
theorem same_gross_return (q : M.q = 25/26) (delay : M.Delay)
    (one : Best M.U M.W M.q M.d (104+M.q*154) 154)
    (two : Best M.U M.W M.q M.d 154 (26/25)) :
    M.d < M.e ∧ ¬ Concave M.W ∧
    (∀ T, Best M.U M.W M.q M.e 154 T → 1300/233 < T) := by
  have cheap : M.q < 1 := by rw [q]; norm_num
  have fact := M.observed (x := 104) (y := 153) (t := 26/25) cheap delay
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z : (153:ℝ)+M.q*(26/25)=154 := by rw [q]; norm_num
  rw [z] at fact
  obtain ⟨a,b,_⟩ := fact one two
  refine ⟨a,b,?_⟩
  intro r pred
  have bound := M.saving_forecast cheap delay (by norm_num : (0:ℝ)<104)
    (by norm_num : (104:ℝ)<154) one pred
  rw [q] at bound
  norm_num [min_def] at bound
  linarith

#print axioms Future.Model.preserve
#print axioms Future.Model.saving_any_intro
#print axioms Future.Model.saving_forecast
#print axioms Future.Model.observed
#print axioms Future.Model.same_gross_return
#print axioms Future.Model.forecast_floor
#print axioms Future.Model.forecast_threshold
#print axioms Future.Model.first_choice_floor
#print axioms Future.Model.Record.stationary_mistake
#print axioms Future.Model.Record.stationary_strict
#print axioms Future.ForecastFloor.root_unique
#print axioms Future.Model.forecast_above_root
end Future.Model
