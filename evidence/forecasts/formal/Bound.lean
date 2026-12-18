import Monotone
noncomputable section
namespace Future.Model
variable (M : Model) {x y s w Y T p : ℝ}

/-- A bound on the option to resist the future temptation. The maximizing
temptation h may differ at every budget. -/
lemma compare (hx : 0 ≤ x) (hY : x ≤ Y) (hs : s = x + M.q*T) (hw : w = Y + M.q*T)
    (hat : Best M.U M.W M.q M.e w T) :
    M.W w - M.W s ≤ M.U.u Y - M.U.u x +
      M.g * (M.e-M.l) / M.e * (M.U.u s-M.U.u x) := by
  have hT := hat.save
  have xs : x ≤ s := by linarith [mul_nonneg M.price.le hT]
  have s0 := hx.trans xs
  have w0 : 0 ≤ w := by linarith
  have ws : w - M.q*T = Y := by linarith
  have ss : s - M.q*T = x := by linarith
  have eq := M.future.realized w0 hat
  have Gw := M.tempt.offer w0 hT hat.cash
  have Fs := M.future.offer s0 hT (by linarith)
  rw [ws] at eq Gw
  rw [ss] at Fs
  obtain ⟨h,H,Gs⟩ := M.tempt.get s s0
  have Fs' := M.future.offer s0 H.save H.cash
  have Hs := M.U.inc H.cash (show s-M.q*h ≤ s by linarith [mul_nonneg M.price.le H.save])
  let P := (M.F w - M.G w) - (M.F s - M.G s)
  have b1 : P ≤ (M.e-M.l)*(M.W T-M.W h) := by dsimp [P]; linarith
  have b2 : P ≤ M.U.u s-M.U.u x-M.l*(M.W T-M.W h) := by dsimp [P]; linarith
  have hP : M.e*P ≤ (M.e-M.l)*(M.U.u s-M.U.u x) := by
    linarith [mul_le_mul_of_nonneg_left b1 M.low,
      mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr M.lower)]
  have wp : M.g * P ≤ M.g * (M.e-M.l) / M.e * (M.U.u s-M.U.u x) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ M.ep).2
    linarith [mul_le_mul_of_nonneg_left hP M.intensity]
  dsimp [P] at wp
  rw [M.recur w w0,M.recur s s0]
  linarith

lemma allowance : M.d * (M.g*(M.e-M.l)/M.e) < 1-M.d := by
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ M.ep).2
  linarith [mul_lt_mul_of_pos_left M.patient M.pos,M.ordered]

lemma priceBound (hx : 0 ≤ x) (hY : x < Y) (hq : M.q ≤ p) (hp : p < 1) (hd : M.d < M.q)
    (hw : w = Y + M.q*T) (hat : Best M.U M.W M.q M.e w T)
    (one : Best M.U M.W p M.d (x+p*w) w) :
    (p-M.q)*(Y-x) < (1-M.q)*(w-Y) := by
  have ht := hat.save
  have hq0 := M.price
  have hp0 := hq0.trans_le hq
  let s := x + M.q*T
  have xs : x ≤ s := le_add_of_nonneg_right (mul_nonneg hq0.le ht)
  have cost : x+p*w-p*s=x+p*(Y-x) := by dsimp [s]; rw [hw]; ring
  have one' := one.opt s (hx.trans xs)
    (by rw [cost]; exact add_nonneg hx (mul_nonneg hp0.le (sub_nonneg.mpr hY.le)))
  rw [cost,add_sub_cancel_right] at one'
  have bound := M.compare hx hY.le (show s=x+M.q*T from rfl) hw hat
  have goal : M.U.u (x+p*(Y-x)) ≤ M.d*M.U.u Y + (1-M.d)*M.U.u s := by
    linarith [mul_le_mul_of_nonneg_left bound M.pos.le,
      mul_le_mul_of_nonneg_right M.allowance.le (sub_nonneg.mpr (M.U.inc hx xs))]
  by_contra! bad
  rw [hw] at bad
  have sy : s < Y := by
    have pr := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hY)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-M.q by linarith)
    dsimp [s]
    linarith
  have linear : M.d*Y+(1-M.d)*s < x+p*(Y-x) := by
    have pr := mul_pos (sub_pos.mpr hd) (sub_pos.mpr sy)
    dsimp [s] at pr ⊢
    linarith
  have d1 : M.d ≤ 1 := by linarith
  have mn : 0 ≤ M.d*Y+(1-M.d)*s := add_nonneg
    (mul_nonneg M.pos.le (hx.trans hY.le)) (mul_nonneg (sub_nonneg.mpr d1) (hx.trans xs))
  exact (not_le.mpr (lt_of_le_of_lt
    (M.U.concave Y s M.d (hx.trans hY.le) (hx.trans xs) M.pos.le d1)
    (M.U.mono _ _ mn linear))) goal

variable {M} {t : ℝ}

/-- What was expected at the exact wealth reached the following period. -/
theorem Record.gap (D : M.Record p x y t)
    (B : Best M.U M.W M.q M.e (y+M.q*t) T) :
    (p-M.q)*(y-x) - (1-M.q)*M.q*t <
    (1+p-2*M.q)*(y-(y+M.q*t-M.q*T)) := by
  have q1 : M.q < 1 := D.p₀.trans_lt D.p₁
  have hd := M.discount q1 D.two D.tail
  rcases lt_or_ge x (y+M.q*t-M.q*T) with l|l
  · have b := M.priceBound D.x₀ l D.p₀ D.p₁ hd
      (show y+M.q*t=(y+M.q*t-M.q*T)+M.q*T by ring) B D.one
    linarith
  · have w : y+M.q*t-M.q*T < y+M.q*t := by
      linarith [D.grew, mul_nonneg M.price.le D.two.save]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr D.p₀)
      (sub_nonpos.mpr l),mul_pos (sub_pos.mpr q1) (sub_pos.mpr w)]

/-- The observed inequality is weak. The conclusion holds for every
optimizing forecast, irrespective of tie breaking. -/
theorem Record.mistake (D : M.Record p x y t)
    (signal : (1-M.q)*M.q*t ≤ (p-M.q)*(y-x))
    (B : Best M.U M.W M.q M.e (y+M.q*t) T) : t < T := by
  have d := D.gap B
  have h : 0 < 1+p-2*M.q := by linarith [D.p₀,D.p₁]
  have s : 0 < y-(y+M.q*t-M.q*T) := pos_of_mul_pos_right (by linarith : 0 <
    (1+p-2*M.q)*(y-(y+M.q*t-M.q*T))) h.le
  apply lt_of_mul_lt_mul_left _ M.price.le
  linarith

theorem Record.strict (D : M.Record p x y t)
    (signal : (1-M.q)*M.q*t ≤ (p-M.q)*(y-x)) : M.d < M.e := by
  rcases M.ordered.eq_or_lt with k|k
  · have h := D.two
    rw [k] at h
    exact False.elim ((lt_irrefl _) (D.mistake signal h))
  · exact k
end Future.Model
