import FloorLower

/-! A single upper bound on the premium at the larger comparison budget. -/
noncomputable section
namespace Future.ForecastFloor.Frame
variable {M : Model} (B : Frame M)

lemma first_up :
    M.d*(M.W B.n-M.W B.w) ≤ M.q*(B.n-B.w)*B.U := by
  have a := B.first.opt B.n B.n0 B.cash0
  rw [B.scash] at a
  have b := gain_upper M.U B.cashx
    (slope_le M.U B.t0 B.tr B.cashx (B.tr.le.trans B.tcash)
      (B.tcash.trans B.cashx.le))
  have eq : B.x-B.cash = M.q*(B.n-B.w) := by
    unfold cash
    linarith only [B.sd]
  rw [eq] at b
  unfold U
  unfold cash at b
  linarith only [a,b]

lemma lower_t_y :
    (B.y-B.t)*B.V ≤ M.W B.y-M.W B.t := by
  have a : B.t < B.y := by linarith only [B.yp,B.ty]
  have b := gain_lower M.U a
    (slope_le M.U B.t0 a B.probe' (B.tr.trans B.separate).le le_rfl)
  exact b.trans (M.rises B.t0 a.le)

lemma lower_y_w :
    (B.w-B.y)*B.V ≤ M.W B.w-M.W B.y := by
  have h := mul_pos M.price (sub_pos.mpr B.yw')
  have k : B.x < B.x+M.q*(B.w-B.y) := by linarith only [h]
  have i : B.x+M.q*(B.w-B.y) ≤ B.X := by
    have p : B.w-B.y < B.c := by
      linarith only [B.wd,B.tc,B.cpos,mul_lt_mul_of_pos_right B.cheap B.tpos]
    linarith only [B.xd,p,mul_lt_mul_of_pos_right B.cheap (sub_pos.mpr B.yw')]
  have gain := gain_lower M.U k (slope_le M.U B.x0 k B.probe'
    (B.xX.le.trans B.probe) (i.trans B.Xy.le))
  rw [show B.x+M.q*(B.w-B.y)-B.x=M.q*(B.w-B.y) by ring] at gain
  have eq : B.s-M.q*B.y=B.x+M.q*(B.w-B.y) := by rw [B.sd]; ring
  have a := B.first.opt B.y B.yp.le (by rw [eq]; exact B.x0.trans k.le)
  rw [B.scash,eq] at a
  have z := mul_le_mul_of_nonneg_right B.cheapD.le (sub_nonneg.mpr
    (M.strong B.yp.le B.yw').le)
  apply le_of_mul_le_mul_left _ M.price
  unfold V
  linarith only [gain,a,z]

lemma lower_t_w :
    (B.w-B.t)*B.V ≤ M.W B.w-M.W B.t := by
  linarith only [B.lower_t_y,B.lower_y_w]

lemma future_up :
    -(2*B.c-B.H)*B.U+M.d*(B.w-B.t)*B.V ≤ M.F B.n-M.F B.w := by
  have a : B.n-M.q*B.w = B.x+B.H := by linarith only [B.sd,B.nd]
  have r := M.future.offer B.n0 B.w0 (by linarith only [a,B.x0,B.Hpos])
  have f := M.future.realized B.w0 B.pred
  rw [a] at r
  rw [B.wcash] at f
  have i : B.x+B.H < B.y := by linarith only [B.hc,B.xd,B.yd,B.cpos]
  have g := gain_upper M.U i
    (slope_le M.U B.t0 B.tr i
      (by linarith only [B.tcash,B.tr,B.cashx,B.Hpos])
      (by linarith only [B.tcash,B.cashx,B.Hpos,i]))
  rw [show B.y-(B.x+B.H)=2*B.c-B.H by linarith only [B.yd,B.xd]] at g
  have h := mul_le_mul_of_nonneg_left B.lower_t_w M.pos.le
  have p := mul_le_mul_of_nonneg_right M.ordered
    (sub_nonneg.mpr (M.strong B.t0 B.tw).le)
  unfold U
  linarith only [r,f,g,h,p]

lemma upper_raw :
    prem (M := M) B.n B.w ≤ (M.q^2*B.U-M.d^2*B.V)*(B.w-B.t) := by
  rw [premium_id B.n0 B.w0]
  have f := mul_le_mul_of_nonneg_left B.future_up M.pos.le
  have h := mul_le_mul_of_nonneg_right B.cheapD.le
    (mul_nonneg (show 0 ≤ 2*B.c-B.H by linarith only [B.cpos,B.hc]) B.Upos.le)
  have a : B.n-B.w+(2*B.c-B.H)=M.q*(B.w-B.t) := by
    linarith only [B.nd,B.sd,B.wd,B.yd,B.xd]
  have b := congrArg (fun r => M.q*r*B.U) a
  linarith only [f,h,B.first_up,b]

lemma upper_factor :
    M.q^2*B.U-M.d^2*B.V ≤ 4*(M.q-M.d)*M.q*B.V := by
  have u2 : B.U ≤ 2*B.V := by
    apply le_of_mul_le_mul_left _ M.price
    linarith only [B.dU,mul_le_mul_of_nonneg_right B.dtwo.le B.Upos.le]
  have a := mul_le_mul_of_nonneg_left u2 B.gapPos.le
  have b := mul_le_mul_of_nonneg_left
    (show M.q*B.U ≤ M.q*B.V+2*(M.q-M.d)*B.V by linarith only [a,B.dU]) M.price.le
  have c := mul_nonneg (sq_nonneg (M.q-M.d)) B.Vpos.le
  linarith only [b,c]

lemma upper :
    prem (M := M) B.n B.w ≤ 4*(M.q-M.d)*M.q*B.V*B.y := by
  have a := mul_le_mul_of_nonneg_right B.upper_factor (sub_nonneg.mpr B.tw.le)
  have p : 0 ≤ 4*(M.q-M.d)*M.q*B.V :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) B.gapPos.le) M.price.le) B.Vpos.le
  exact (B.upper_raw.trans a).trans (mul_le_mul_of_nonneg_left B.qtw p)

end Future.ForecastFloor.Frame
