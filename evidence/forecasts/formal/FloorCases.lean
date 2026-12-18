import FloorUpper

/-!
An optimizer of the tempting problem at the upper budget must fall into
one of two cases.  Each case forces too large a premium at that budget.
-/
noncomputable section
namespace Future.ForecastFloor.Frame
variable {M : Model} (B : Frame M)

lemma pressure :
    8*M.q*B.t*prem (M := M) B.n B.w ≤ (M.q-M.d)*B.c*B.H*B.V := by
  have a := mul_le_mul_of_nonneg_left B.upper
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) M.price.le) B.t0)
  have b := mul_le_mul_of_nonneg_right B.small (mul_nonneg B.gapPos.le B.Vpos.le)
  linarith only [a,b]

lemma pressure_two :
    2*M.q*B.t*prem (M := M) B.n B.w ≤ (M.q-M.d)*B.c*B.H*B.V := by
  have a := mul_le_mul_of_nonneg_left B.upper
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) M.price.le) B.t0)
  have b := mul_le_mul_of_nonneg_right B.small (mul_nonneg B.gapPos.le B.Vpos.le)
  have p := mul_nonneg (mul_nonneg (mul_nonneg B.gapPos.le B.cpos.le) B.Hpos.le) B.Vpos.le
  linarith only [a,b,p]

variable {h : ℝ}

/-- A substantial tempting saving values the extra future balance.
No assumption about the actual policy at the larger budget is used. -/
lemma large_value (high : B.H/2 ≤ M.q*h) :
    B.H*B.V ≤ 4*M.q*(M.W h-M.W B.t) := by
  let j := B.H/(2*M.q)
  have q := M.price
  have r : M.q*j=B.H/2 := by
    unfold j
    field_simp
  have tj : B.t < j := by
    apply lt_of_mul_lt_mul_left _ q.le
    linarith only [r,B.tH,B.Hpos]
  have jh : j ≤ h := le_of_mul_le_mul_left (r.le.trans high) q
  have jX : j ≤ B.X := by
    apply le_of_mul_le_mul_left _ q
    have v : B.y ≤ 2*B.X := by linarith only [B.yd,B.xd,B.x0]
    linarith only [r,mul_le_mul_of_nonneg_left v q.le,B.cqy,B.hc,B.Hpos]
  have a := gain_lower M.U tj (slope_le M.U B.t0 tj B.probe'
    (tj.le.trans (jX.trans B.probe)) (jX.trans B.Xy.le))
  have wj := M.rises B.t0 tj.le
  have wh := M.rises (B.t0.trans tj.le) jh
  have uh := M.U.inc (B.t0.trans tj.le) jh
  have wt : (j-B.t)*B.V ≤ M.W h-M.W B.t := by
    unfold V
    linarith only [a,wj,wh,uh]
  have step : B.H ≤ 4*M.q*(j-B.t) := by
    linarith only [r,B.tH,B.Hpos]
  linarith only [mul_le_mul_of_nonneg_left wt q.le,
    mul_le_mul_of_nonneg_right step B.Vpos.le]

lemma large_premium (choice : Best M.U M.W M.q M.l B.n h) :
    M.d*M.g*((M.e-M.l)*(M.W h-M.W B.t)) ≤ prem (M := M) B.n B.w := by
  have a := M.future.offer B.n0 choice.save choice.cash
  have b := M.tempt.realized B.n0 choice
  have c := M.tempt.offer B.w0 B.pred.save B.pred.cash
  have d := M.future.realized B.w0 B.pred
  unfold prem
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg M.pos.le M.intensity)
  linarith only [a,b,c,d]

lemma impossible_large (choice : Best M.U M.W M.q M.l B.n h)
    (high : B.H/2 ≤ M.q*h) : False := by
  have a := B.large_value high
  have b := B.large_premium choice
  have pos := mul_pos B.Hpos B.Vpos
  have p : 0 < M.W h-M.W B.t :=
    pos_of_mul_pos_right (pos.trans_le a)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) M.price.le)
  have c := mul_le_mul_of_nonneg_right B.dtwo.le p.le
  have d := mul_le_mul_of_nonneg_left
    (show B.H*B.V ≤ 8*M.d*(M.W h-M.W B.t) by linarith only [a,c])
    (mul_nonneg M.intensity (sub_nonneg.mpr M.lower))
  have e : M.g*(M.e-M.l)*B.H*B.V ≤ 8*prem (M := M) B.n B.w := by
    linarith only [b,d]
  have f := mul_le_mul_of_nonneg_left e (mul_nonneg M.price.le B.t0)
  have g := mul_lt_mul_of_pos_right B.rate pos
  linarith only [f,g,B.pressure]

/-- On the latter half of the additional budget interval, current
purchases under the forecast are low relative to the reference secant. -/
lemma small_future :
    B.H/2*B.backSlope ≤ M.F B.n-M.F B.m := by
  obtain ⟨j,J,f⟩ := M.future.get B.m B.m0
  have a := saving_order B.first J B.sm
  have b : B.m-M.q*j ≤ B.x+B.H/2 := by
    linarith only [B.md,B.sd,mul_le_mul_of_nonneg_left a M.price.le]
  have h := M.future.offer B.n0 J.save (by linarith only [J.cash,B.mn])
  have gain : B.m-M.q*j < B.n-M.q*j := by linarith only [B.mn]
  have order : B.n-M.q*j ≤ B.X := by linarith only [B.md,B.nd,b,B.xd,B.hc]
  have v := gain_lower M.U gain
    (slope_le M.U J.cash gain B.Xz (gain.le.trans order) (order.trans B.Xz.le))
  rw [show B.n-M.q*j-(B.m-M.q*j)=B.H/2 by linarith only [B.nd,B.md]] at v
  unfold backSlope
  linarith only [f,h,v]

lemma small_temptation (choice : Best M.U M.W M.q M.l B.n h)
    (low : M.q*h ≤ B.H/2) :
    M.G B.n-M.G B.m ≤ B.H/2*B.endSlope := by
  have a : B.w ≤ B.m-M.q*h := by linarith only [B.ws,B.md,low]
  have b := M.tempt.offer B.m0 choice.save (B.w0.trans a)
  have c := M.tempt.realized B.n0 choice
  have diff : B.m-M.q*h < B.n-M.q*h := by linarith only [B.mn]
  have v := gain_upper M.U diff
    (slope_le M.U B.yp.le B.yw' diff (B.yw.trans a) (a.trans diff.le))
  rw [show B.n-M.q*h-(B.m-M.q*h)=B.H/2 by linarith only [B.nd,B.md]] at v
  unfold endSlope
  linarith only [b,c,v]

lemma impossible_small (choice : Best M.U M.W M.q M.l B.n h)
    (low : M.q*h ≤ B.H/2) : False := by
  have f := B.small_future
  have t := B.small_temptation choice low
  have p := M.premium_mono B.w0 B.wm.le
  have r : M.d*M.g*(B.H/2*(B.backSlope-B.endSlope)) ≤ prem (M := M) B.n B.w := by
    unfold prem
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg M.pos.le M.intensity)
    linarith only [p,f,t]
  have c := mul_le_mul_of_nonneg_left r (mul_nonneg M.price.le B.t0)
  have d := mul_le_mul_of_nonneg_left B.transfer B.Hpos.le
  have v := mul_lt_mul_of_pos_left B.paid B.Hpos
  linarith only [c,d,v,B.pressure_two]

include B in
lemma impossible : False := by
  obtain ⟨h,choice,_⟩ := M.tempt.get B.n B.n0
  rcases le_total (B.H/2) (M.q*h) with high|low
  · exact B.impossible_large choice high
  · exact B.impossible_small choice low

end Future.ForecastFloor.Frame
