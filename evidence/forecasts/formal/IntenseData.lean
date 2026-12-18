import Policy
import FloorSlopes

/-!
Local implications of a small forecast.  M is the model and q is the
price 1/R. The two secants B.L and B.N replace endpoint derivatives.
-/
noncomputable section
namespace Future.Intensity
open ForecastFloor

variable (M : Model)

lemma qR : M.q*M.R=1 := by
  have := M.price
  unfold Model.R
  field_simp

lemma qa : M.q*M.a=M.d := by
  unfold Model.a
  rw [← mul_assoc,qR,one_mul]

lemma qA : M.q*M.A=M.e := by
  unfold Model.A
  rw [← mul_assoc,qR,one_mul]

lemma qGap : M.q*(M.D-M.A)=M.g*(M.e-M.l) := by
  unfold Model.D Model.A
  rw [mul_sub, ← mul_assoc, qR, one_mul, ← mul_assoc, qR, one_mul]
  ring

lemma aPos : 0 < M.a := by
  apply pos_of_mul_pos_right _ M.price.le
  rw [qa]
  exact M.pos

lemma ordered : M.a ≤ M.A := by
  apply le_of_mul_le_mul_left _ M.price
  rw [qa,qA]
  exact M.ordered

lemma low : 0 ≤ M.g*(M.e-M.l) := mul_nonneg M.intensity (sub_nonneg.mpr M.lower)

structure Facts (M : Model) where
  x : ℝ
  y : ℝ
  t : ℝ
  z : ℝ
  s : ℝ
  w : ℝ
  v : ℝ
  j : ℝ
  p : ℝ
  hq : M.q ≤ p
  hp : p < 1
  xp : 0 < x
  xy : x < y
  zd : z = y+M.q*t
  sd : s = x+M.q*t
  wd : w = z+v
  vd : v = 4*M.q*t
  jd : j = y-x
  tx : 5*t ≤ x
  ty : 8*t ≤ j
  first : Best M.U M.W p M.d (x+p*z) z
  pred : Best M.U M.W M.q M.e z t

namespace Facts
variable {M : Model} (B : Facts M)

/-- The secant from the forecast balance through the first purchase. -/
def L : ℝ := slope M.U B.t B.x
/-- The secant from the forecast purchase through the second wealth. -/
def N : ℝ := slope M.U B.y B.z
def E : ℝ := M.R*B.p-M.a

include B in
lemma cheap : M.q < 1 := B.hq.trans_lt B.hp

lemma pp : 0 < B.p := M.price.trans_le B.hq

lemma qRp : M.q*(M.R*B.p) = B.p := by rw [← mul_assoc,qR,one_mul]

lemma intro : 1 ≤ M.R*B.p := by
  apply le_of_mul_le_mul_left _ M.price
  rw [B.qRp,mul_one]
  exact B.hq

lemma Ebound : 1-M.a ≤ B.E := by
  unfold E
  linarith only [B.intro]

lemma qE : M.q*B.E = B.p-M.d := by
  unfold E
  rw [mul_sub,B.qRp,qa]

lemma t0 : 0 ≤ B.t := B.pred.save
lemma jp : 0 < B.j := by linarith only [B.jd,B.xy]
lemma yp : 0 < B.y := B.xp.trans B.xy
lemma z0 : 0 ≤ B.z := B.first.save
lemma xs : B.x ≤ B.s := by linarith only [B.sd,mul_nonneg M.price.le B.t0]
lemma s0 : 0 ≤ B.s := B.xp.le.trans B.xs
lemma yz : B.y ≤ B.z := by linarith only [B.zd,mul_nonneg M.price.le B.t0]
lemma sz : B.s < B.z := by linarith only [B.sd,B.zd,B.xy]
lemma tx' : B.t < B.x := by linarith only [B.tx,B.xp]
lemma sy : B.s < B.y := by
  linarith only [B.sd,B.ty,B.jd,B.jp,mul_le_mul_of_nonneg_right B.cheap.le B.t0]
lemma Lp : 0 < B.L := slope_pos M.U B.t0 B.tx'
lemma zcash : B.z-M.q*B.t=B.y := by linarith only [B.zd]
lemma scash : B.s-M.q*B.t=B.x := by linarith only [B.sd]
lemma zw : B.z ≤ B.w := by
  linarith only [B.wd,B.vd,mul_nonneg M.price.le B.t0]
lemma w0 : 0 ≤ B.w := B.z0.trans B.zw
lemma delta : B.z-B.s=B.j := by linarith only [B.zd,B.sd,B.jd]

/-- One small deviation of the forecast supports both the strict
effective discount inequality and the secant lower bound. -/
lemma probe : M.A < 1 ∧ M.A*B.L ≤ slope M.U B.x B.y := by
  let r := min (B.x-B.t) B.j
  have rp : 0 < r := lt_min (sub_pos.mpr B.tx') B.jp
  have tr : B.t < B.t+r := by linarith only [rp]
  have rt : B.t+r ≤ B.x := by
    unfold r
    linarith only [min_le_left (B.x-B.t) B.j]
  have ax : B.x ≤ B.y-M.q*r := by
    have h : r ≤ B.j := min_le_right _ _
    linarith only [h,B.jd,mul_lt_mul_of_pos_right B.cheap rp]
  have by' : B.y-M.q*r < B.y := by linarith only [mul_pos M.price rp]
  have a := B.pred.opt (B.t+r) (B.t0.trans tr.le)
    (by rw [B.zd]; linarith only [B.xp,ax])
  rw [B.zcash,show B.z-M.q*(B.t+r)=B.y-M.q*r by rw [B.zd]; ring] at a
  have b := mul_le_mul_of_nonneg_left (M.rises B.t0 tr.le) M.ep.le
  have c := slope_eq M.U tr
  have d := slope_eq M.U by'
  rw [show B.t+r-B.t=r by ring] at c
  rw [show B.y-(B.y-M.q*r)=M.q*r by ring] at d
  rw [← c] at b
  have f : M.A*slope M.U B.t (B.t+r) ≤ slope M.U (B.y-M.q*r) B.y := by
    apply le_of_mul_le_mul_left _ (mul_pos M.price rp)
    have eq := congrArg (fun v => v*r*slope M.U B.t (B.t+r)) (qA M)
    linarith only [a,b,d,eq]
  have e : M.A*B.L ≤ slope M.U B.x B.y := by
    have v : B.L ≤ slope M.U B.t (B.t+r) :=
      slope_le M.U B.t0 tr B.tx' le_rfl rt
    exact ((mul_le_mul_of_nonneg_left v ((aPos M).le.trans (ordered M))).trans f).trans
      (slope_le M.U B.xp.le B.xy by' ax le_rfl)
  refine ⟨?_,e⟩
  have j : slope M.U B.x B.y < B.L :=
    slope_lt M.U B.t0 B.tx' B.xy B.tx' B.xy.le
  apply lt_of_mul_lt_mul_right _ B.Lp.le
  rw [one_mul]
  exact e.trans_lt j

include B in
lemma aLt : M.a < 1 := (ordered M).trans_lt B.probe.1

lemma Epos : 0 < B.E := (sub_pos.mpr B.aLt).trans_le B.Ebound

lemma first_smaller :
    M.U.u (B.x+B.p*B.j)-M.U.u B.x ≤ M.d*(M.W B.z-M.W B.s) := by
  have eq : B.x+B.p*B.z-B.p*B.s=B.x+B.p*B.j := by rw [← B.delta]; ring
  have a := B.first.opt B.s B.s0 (by
    rw [eq]
    exact add_nonneg B.xp.le (mul_pos B.pp B.jp).le)
  rw [eq,add_sub_cancel_right] at a
  linarith only [a]

lemma Fsmall :
    M.F B.z-M.F B.s ≤ M.U.u B.y-M.U.u B.x := by
  have a := M.future.realized B.z0 B.pred
  have b := M.future.offer B.s0 B.t0 (by rw [B.scash]; exact B.xp.le)
  rw [B.zcash] at a
  rw [B.scash] at b
  linarith only [a,b]

lemma Gsmall :
    M.U.u B.z-M.U.u B.s ≤ M.G B.z-M.G B.s := by
  obtain ⟨j,J,E⟩ := M.tempt.get B.s B.s0
  have a := increment M.U.concave J.cash
    (show B.s-M.q*j ≤ B.s by linarith only [mul_nonneg M.price.le J.save])
    (sub_nonneg.mpr B.sz.le)
  rw [show B.s-M.q*j+(B.z-B.s)=B.z-M.q*j by ring,show B.s+(B.z-B.s)=B.z by ring] at a
  have c := M.tempt.offer B.z0 J.save (by linarith only [J.cash,B.sz])
  linarith only [a,E,c]

end Facts
end Future.Intensity
