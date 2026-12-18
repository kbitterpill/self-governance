import IntenseData

/-!
The left-hand budget gives an exact restriction on the long discount.
The final secant before y serves as a supporting line for a strict
three-point Jensen comparison, including the case of zero residual.
-/
noncomputable section
namespace Future.Intensity.Facts
open ForecastFloor
variable {M : Model} (B : Facts M)

/-- The local price bound with the coefficient left unrounded. -/
lemma gap :
    B.E*B.j < M.g*(M.e-M.l)*B.t := by
  let C := B.x+B.p*B.j
  let J := slope M.U C B.y
  let h := M.d*(M.g*(M.e-M.l)/M.e)
  have xC : B.x < C := by unfold C; linarith only [mul_pos B.pp B.jp]
  have Cy : C < B.y := by
    unfold C
    linarith only [B.jd,mul_lt_mul_of_pos_right B.hp B.jp]
  have sC : B.s < C := by
    have tj : B.t < B.j := by linarith only [B.ty,B.jp]
    unfold C
    linarith only [B.sd,mul_lt_mul_of_pos_left tj M.price,mul_le_mul_of_nonneg_right B.hq B.jp.le]
  have Jp : 0 < J := slope_pos M.U (B.xp.le.trans xC.le) Cy
  have dg := low M
  have hp : 0 ≤ h := mul_nonneg M.pos.le (div_nonneg dg M.ep.le)
  have hc : h ≤ M.g*(M.e-M.l) := by
    unfold h
    rw [← mul_div_assoc]
    apply (div_le_iff₀ M.ep).2
    linarith only [mul_le_mul_of_nonneg_right M.ordered dg]
  have dh : 0 < 1-M.d-h := sub_pos.mpr M.allowance
  have L : (C-B.x)*J < M.U.u C-M.U.u B.x :=
    gain_strict M.U xC (slope_lt M.U B.xp.le xC Cy xC Cy.le)
  have K : (C-B.s)*J ≤ M.U.u C-M.U.u B.s :=
    gain_lower M.U sC (slope_le M.U B.s0 sC Cy sC.le Cy.le)
  have Y : (B.y-C)*J = M.U.u B.y-M.U.u C := slope_eq M.U Cy
  have cmp : M.U.u C-M.U.u B.x ≤
      M.d*(M.U.u B.y-M.U.u B.x)+h*(M.U.u B.s-M.U.u B.x) := by
    have r := M.compare B.xp.le B.xy.le B.sd B.zd B.pred
    have j := mul_le_mul_of_nonneg_left r M.pos.le
    unfold C h
    linarith only [j,B.first_smaller]
  have a : (C-B.x)*J < (M.d*(B.y-B.x)+h*(B.s-B.x))*J := by
    linarith only [cmp,mul_lt_mul_of_pos_left L dh,mul_le_mul_of_nonneg_left K hp,
      congrArg (fun p => M.d*p) Y]
  have b := lt_of_mul_lt_mul_right a Jp.le
  rw [← B.jd,show B.s-B.x=M.q*B.t by linarith only [B.sd]] at b
  unfold C at b
  apply lt_of_mul_lt_mul_left _ M.price.le
  have p := mul_le_mul_of_nonneg_right hc (mul_nonneg M.price.le B.t0)
  have d := congrArg (fun u => u*B.j) B.qE
  linarith only [b,p,d]

lemma tp : 0 < B.t :=
  pos_of_mul_pos_right ((mul_pos B.Epos B.jp).trans B.gap) (low M)

lemma eight : B.E*8 < M.g*(M.e-M.l) := by
  apply lt_of_mul_lt_mul_right _ B.tp.le
  linarith only [B.gap,mul_le_mul_of_nonneg_left B.ty B.Epos.le]

include B in
lemma aLarge : 7/8 < M.a := by linarith only [B.eight,M.patient,M.ep,B.Ebound]

lemma strictGap : B.E*(8*M.R) < M.D-M.A := by
  apply lt_of_mul_lt_mul_left _ M.price.le
  rw [qGap]
  have r := congrArg (fun v => v*B.E*8) (qR M)
  linarith only [r,B.eight]

lemma xs' : B.x < B.s := by linarith only [B.sd,mul_pos M.price B.tp]
lemma yz' : B.y < B.z := by linarith only [B.zd,mul_pos M.price B.tp]
lemma vp : 0 < B.v := by linarith only [B.vd,mul_pos M.price B.tp]
lemma zw' : B.z < B.w := by linarith only [B.wd,B.vp]
lemma LN : 0 < B.L-B.N := sub_pos.mpr
    (slope_lt M.U B.t0 B.tx' B.yz' (B.tx'.trans B.xy) (B.xy.le.trans B.yz))

lemma lower_paid :
    B.E*((M.U.u B.y)-(M.U.u B.x)) <
      M.a*M.g*((M.F B.z-M.G B.z)-(M.F B.s-M.G B.s)) := by
  have a := M.U.mix B.x B.y (1-B.p) B.xp.le B.xy
    (sub_pos.mpr B.hp) (by linarith only [B.pp])
  rw [show (1-B.p)*B.x+(1-(1-B.p))*B.y=B.x+B.p*B.j by rw [B.jd]; ring] at a
  have lower : (M.R*B.p)*(M.U.u B.y-M.U.u B.x) < M.a*(M.W B.z-M.W B.s) := by
    apply lt_of_mul_lt_mul_left _ M.price.le
    rw [← mul_assoc M.q (M.R*B.p),B.qRp,← mul_assoc M.q M.a,qa]
    linarith only [a,B.first_smaller]
  rw [M.recur B.z B.z0,M.recur B.s B.s0] at lower
  unfold E
  linarith only [lower,mul_le_mul_of_nonneg_left B.Fsmall (aPos M).le]

lemma premium_increment :
    (M.F B.z-M.G B.z)-(M.F B.s-M.G B.s) ≤ M.q*B.t*(B.L-B.N) := by
  have s := gain_upper M.U B.xs'
    (slope_le M.U B.t0 B.tx' B.xs' B.tx'.le B.xs)
  have z := slope_eq M.U B.yz'
  rw [show B.s-B.x=M.q*B.t by linarith only [B.sd]] at s
  rw [show B.z-B.y=M.q*B.t by linarith only [B.zd]] at z
  unfold N L
  linarith only [B.Fsmall,B.Gsmall,s,z]

lemma high_gain :
    M.a*B.L*B.j ≤ M.U.u B.y-M.U.u B.x := by
  have a := (mul_le_mul_of_nonneg_right (ordered M) B.Lp.le).trans B.probe.2
  have b := gain_lower M.U B.xy a
  rw [← B.jd] at b
  linarith only [b]

lemma pressure :
    B.E*B.L*B.j < M.g*(B.L-B.N)*M.q*B.t := by
  have a := mul_le_mul_of_nonneg_left B.high_gain B.Epos.le
  have b := mul_le_mul_of_nonneg_left B.premium_increment (mul_nonneg (aPos M).le M.intensity)
  apply lt_of_mul_lt_mul_left _ (aPos M).le
  linarith only [a,b,B.lower_paid]

lemma pressure8 :
    8*B.E*B.L < M.g*(B.L-B.N)*M.q := by
  apply lt_of_mul_lt_mul_right _ B.tp.le
  have a := mul_le_mul_of_nonneg_left B.ty (mul_nonneg B.Epos.le B.Lp.le)
  linarith only [a,B.pressure]

end Future.Intensity.Facts
