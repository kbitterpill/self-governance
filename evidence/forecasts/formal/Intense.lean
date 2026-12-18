import IntenseUpper

/-!
The local intensity estimate.  Neither this result nor its stronger
finite-secant version invokes a hypothesis on discounted utility growth.
-/
noncomputable section
namespace Future.Intensity.Facts
open ForecastFloor
variable {M : Model} (B : Facts M) {h : ℝ}

/-- A fraction of the increment remains to the right of z. -/
lemma tail_width (choice : Best M.U M.W M.q M.l B.w h) :
    (3-(15/14)*M.q)*M.q*B.t < B.v-M.q*h := by
  have a := mul_lt_mul_of_pos_left (B.hBound choice) M.price
  linarith only [a,B.vd]

lemma tail_pos : 0 < (3-(15/14)*M.q)*M.q*B.t :=
  mul_pos (mul_pos (by linarith only [B.cheap]) M.price) B.tp

lemma lower_cash (choice : Best M.U M.W M.q M.l B.w h) :
    B.x ≤ B.z-M.q*h := by
  have a := B.tail_width choice
  linarith only [a,B.tail_pos,B.jd,B.ty,B.tp,B.vd,B.zd,
    mul_le_mul_of_nonneg_right B.cheap.le B.t0]

/-- The G increment straddles z. Bound the two parts by L and N. -/
lemma tempt (choice : Best M.U M.W M.q M.l B.w h) :
    M.G B.w-M.G B.z ≤ B.L*(M.q*h)+B.N*(B.v-M.q*h) := by
  have cash := B.lower_cash choice
  have a := M.tempt.offer B.z0 choice.save (B.xp.le.trans cash)
  have b := M.tempt.realized B.w0 choice
  have before : M.U.u B.z-M.U.u (B.z-M.q*h) ≤ B.L*(M.q*h) := by
    rcases choice.save.eq_or_lt with zero|pos
    · rw [← zero]
      simp
    have ord : B.z-M.q*h < B.z := by linarith only [mul_pos M.price pos]
    have g := gain_upper M.U ord
      (slope_le M.U B.t0 B.tx' ord (B.tx'.le.trans cash) (cash.trans ord.le))
    unfold L
    linarith only [g]
  have ord : B.z < B.w-M.q*h := by
    linarith only [B.wd,B.tail_pos,B.tail_width choice]
  have after := gain_upper M.U ord (slope_le M.U B.yp.le B.yz' ord B.yz ord.le)
  rw [show B.w-M.q*h-B.z=B.v-M.q*h by linarith only [B.wd]] at after
  unfold N
  linarith only [a,b,before,after]

lemma combined (choice : Best M.U M.W M.q M.l B.w h) :
    M.g*(B.L-B.N)*(B.v-M.q*h) ≤ (M.g+15/7)*B.E*B.L*B.v := by
  have b := B.tempt choice
  have rA : 1-B.E ≤ M.A := by linarith only [B.Ebound,ordered M]
  have ord := mul_le_mul_of_nonneg_right rA (mul_nonneg B.Lp.le B.vp.le)
  have g : (1-B.E)*B.L*B.v-(B.L*(M.q*h)+B.N*(B.v-M.q*h)) ≤
      (M.F B.w-M.G B.w)-(M.F B.z-M.G B.z) := by
    linarith only [b,B.Fup,ord]
  have r := mul_le_mul_of_nonneg_left g M.intensity
  linarith only [r,B.premium_bound]

include B in
lemma intensity : 6*M.R-30/7 < M.g := by
  obtain ⟨h,choice,_⟩ := M.tempt.get B.w B.w0
  have a := B.combined choice
  rw [B.vd] at a
  have b := mul_le_mul_of_nonneg_left (B.tail_width choice).le
    (mul_nonneg M.intensity B.LN.le)
  rw [B.vd] at b
  have c := mul_lt_mul_of_pos_right B.pressure8
    (mul_pos (show 0 < 3-(15/14)*M.q by linarith only [B.cheap]) B.tp)
  have k : 6 < M.q*M.g+(30/7)*M.q := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos B.Epos B.Lp) B.tp).le
    linarith only [a,b,c]
  apply lt_of_mul_lt_mul_left _ M.price.le
  linarith only [k,qR M]

end Future.Intensity.Facts

namespace Future.Model
open Intensity

/-- The full introductory-price estimate retains R*p-a, without
assuming today's price equals the continuing price. -/
theorem introductory_strong {M : Model} {x y t p : ℝ}
    (hq : M.q ≤ p) (hp : p < 1) (x0 : 0 < x) (xy : x < y)
    (first : Best M.U M.W p M.d (x+p*(y+M.q*t)) (y+M.q*t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) t)
    (tx : 5*t ≤ x) (ty : 8*t ≤ y-x) :
    7/8 < M.a ∧ M.A < 1 ∧ (M.R*p-M.a)*(8*M.R) < M.D-M.A ∧
    6*M.R-30/7 < M.g := by
  let B : Facts M := {
    x := x, y := y, t := t, z := y+M.q*t, s := x+M.q*t
    w := y+M.q*t+4*M.q*t, v := 4*M.q*t, j := y-x
    p := p, hq := hq, hp := hp, xp := x0, xy := xy
    zd := rfl, sd := rfl, wd := rfl, vd := rfl,
    jd := rfl, tx := tx, ty := ty, first := first, pred := pred }
  exact ⟨B.aLarge,B.probe.1,B.strictGap,B.intensity⟩

/-- Local input to the linear comparison, allowing any first price
weakly above the continuing price and strictly below one. -/
theorem introductory {M : Model} {x y t p : ℝ}
    (hq : M.q ≤ p) (hp : p < 1) (x0 : 0 < x) (xy : x < y)
    (first : Best M.U M.W p M.d (x+p*(y+M.q*t)) (y+M.q*t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) t)
    (tx : 5*t ≤ x) (ty : 8*t ≤ y-x) :
    7/8 < M.a ∧ M.A < 1 ∧ (1-M.a)*(8*M.R) < M.D-M.A ∧
    6*(M.R-1)-8*(1-M.a) < M.g := by
  obtain ⟨a,b,c,d⟩ := introductory_strong hq hp x0 xy first pred tx ty
  have rp : 0 < M.R := by unfold R; exact div_pos one_pos M.price
  have r : 1 ≤ M.R*p := by
    rw [← qR M, mul_comm M.q M.R]
    exact mul_le_mul_of_nonneg_left hq rp.le
  have e := mul_le_mul_of_nonneg_right (sub_le_sub_right r M.a)
    (show 0 ≤ 8*M.R by positivity)
  exact ⟨a,b,e.trans_lt c,by linarith only [d,b,Intensity.ordered M]⟩

/-- Stronger local theorem at the same price in both periods. -/
theorem intense_strong {M : Model} {x y t : ℝ}
    (cheap : M.q < 1) (x0 : 0 < x) (xy : x < y)
    (first : Best M.U M.W M.q M.d (x+M.q*(y+M.q*t)) (y+M.q*t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) t)
    (tx : 5*t ≤ x) (ty : 8*t ≤ y-x) :
    7/8 < M.a ∧ M.A < 1 ∧ (1-M.a)*(8*M.R) < M.D-M.A ∧ 6*M.R-30/7 < M.g := by
  have a := introductory_strong (M := M) le_rfl cheap x0 xy first pred tx ty
  rw [mul_comm M.R M.q,qR M] at a
  exact a

/-- Local input to the universal linear-bound comparison. -/
theorem intense {M : Model} {x y t : ℝ}
    (cheap : M.q < 1) (x0 : 0 < x) (xy : x < y)
    (first : Best M.U M.W M.q M.d (x+M.q*(y+M.q*t)) (y+M.q*t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) t)
    (tx : 5*t ≤ x) (ty : 8*t ≤ y-x) :
    7/8 < M.a ∧ M.A < 1 ∧ (1-M.a)*(8*M.R) < M.D-M.A ∧
    6*(M.R-1)-8*(1-M.a) < M.g :=
  introductory le_rfl cheap x0 xy first pred tx ty

end Future.Model
