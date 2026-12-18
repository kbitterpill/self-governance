import IntenseGap

/-!
Estimate at the larger balance. The same secant L bounds the first
purchase cut from above and the increased carry from below. This
gives the stronger coefficient 15/7 without differentiability.
-/
noncomputable section
namespace Future.Intensity.Facts
open ForecastFloor
variable {M : Model} (B : Facts M)

/-- The initial deviation to w leaves at least t for consumption. -/
lemma cash : B.t ≤ B.x-B.p*B.v := by
  have c := mul_le_mul_of_nonneg_right B.cheap.le B.t0
  have d := mul_le_mul_of_nonneg_right B.hp.le B.vp.le
  linarith only [B.vd,B.tx,c,d]

lemma cut : B.x-B.p*B.v < B.x := by linarith only [mul_pos B.pp B.vp]

lemma Wup :
    M.a*(M.W B.w-M.W B.z) ≤ (M.R*B.p)*B.L*B.v := by
  have eq : B.x+B.p*B.z-B.p*B.w=B.x-B.p*B.v := by rw [B.wd]; ring
  have a := B.first.opt B.w B.w0 (by rw [eq]; exact B.t0.trans B.cash)
  rw [eq,add_sub_cancel_right] at a
  have c := gain_upper M.U B.cut
    (slope_le M.U B.t0 B.tx' B.cut B.cash le_rfl)
  apply le_of_mul_le_mul_left _ M.price
  rw [← mul_assoc,qa]
  have rp := congrArg (fun u => u*B.L*B.v) B.qRp
  unfold L at rp ⊢
  linarith only [a,c,rp]

lemma Fup :
    M.A*B.L*B.v ≤ M.F B.w-M.F B.z := by
  have e : B.w-M.q*(5*B.t)=B.y := by linarith only [B.wd,B.zd,B.vd]
  have a := M.future.offer B.w0 (show 0 ≤ 5*B.t by linarith only [B.t0])
    (by rw [e]; exact B.yp.le)
  rw [e] at a
  have b := M.future.realized B.z0 B.pred
  rw [B.zcash] at b
  have h : B.t < 5*B.t := by linarith only [B.tp]
  have c : (5*B.t-B.t)*B.L ≤ M.W (5*B.t)-M.W B.t :=
    (gain_lower M.U h (slope_le M.U B.t0 h B.tx' le_rfl B.tx)).trans (M.rises B.t0 h.le)
  have f := mul_le_mul_of_nonneg_left c M.ep.le
  have g := congrArg (fun p => p*B.L*B.t) (qA M)
  rw [B.vd]
  linarith only [a,b,f,g]

/-- An elementary polynomial bound for the coefficient of the premium. -/
lemma coefficient :
    M.R*B.p-M.a*M.A ≤ M.a*(15/7)*B.E := by
  have r : 1+M.a ≤ M.a*(15/7) := by linarith only [B.aLarge]
  have p := mul_le_mul_of_nonneg_right r B.Epos.le
  have q := mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (ordered M) (1:ℝ)).trans B.Ebound) (aPos M).le
  have e : B.E = M.R*B.p-M.a := rfl
  linarith only [p,q,e]

lemma premium_bound :
    M.g*((M.F B.w-M.G B.w)-(M.F B.z-M.G B.z)) ≤
      (15/7)*B.E*B.L*B.v := by
  have a := B.Wup
  rw [M.recur B.w B.w0,M.recur B.z B.z0] at a
  have b := mul_le_mul_of_nonneg_left B.Fup (aPos M).le
  have c := mul_le_mul_of_nonneg_right B.coefficient (mul_nonneg B.Lp.le B.vp.le)
  apply le_of_mul_le_mul_left _ (aPos M)
  linarith only [a,b,c]

variable {h : ℝ}

lemma large_offer (choice : Best M.U M.W M.q M.l B.w h) :
    M.g*(M.e-M.l)*(M.W h-M.W B.t) ≤
      M.g*((M.F B.w-M.G B.w)-(M.F B.z-M.G B.z)) := by
  have a := M.future.offer B.w0 choice.save choice.cash
  have b := M.tempt.realized B.w0 choice
  have c := M.tempt.offer B.z0 B.pred.save B.pred.cash
  have d := M.future.realized B.z0 B.pred
  rw [mul_assoc M.g]
  apply mul_le_mul_of_nonneg_left _ M.intensity
  linarith only [a,b,c,d]

/-- No tempting choice can carry more than t+(15/14)qt. -/
lemma hBound (choice : Best M.U M.W M.q M.l B.w h) :
    h < B.t+(15/14)*M.q*B.t := by
  by_contra! big
  let i := B.t+(15/14)*M.q*B.t
  have ti : B.t < i := by
    unfold i
    linarith only [mul_pos M.price B.tp]
  have ix : i ≤ B.x := by
    unfold i
    linarith only [B.tx,B.tp,mul_le_mul_of_nonneg_right B.cheap.le B.t0]
  have ih : i ≤ h := big
  have i0 := B.t0.trans ti.le
  have step := gain_lower M.U ti (slope_le M.U B.t0 ti B.tx' le_rfl ix)
  have gain : (15/14)*M.q*B.t*B.L ≤ M.W h-M.W B.t := by
    have hi := M.rises i0 ih
    have mono := M.U.inc i0 ih
    have it := M.rises B.t0 ti.le
    unfold L
    unfold i at step hi mono it
    linarith only [step,hi,mono,it]
  have up := (B.large_offer choice).trans B.premium_bound
  rw [B.vd] at up
  have p := mul_le_mul_of_nonneg_left gain (low M)
  have a := mul_lt_mul_of_pos_right B.eight
    (mul_pos (mul_pos M.price B.tp) B.Lp)
  linarith only [up,p,a]

end Future.Intensity.Facts
