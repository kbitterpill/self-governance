import FloorData

/-! What initial optimality reveals about the premium at a smaller budget. -/
noncomputable section
namespace Future.ForecastFloor.Frame
variable {M : Model} (B : Frame M)

/-- A reference secant strictly between the initial gain and the
forecast purchase. It is defined even at zero forecast saving. -/
def midSlope : ℝ := slope M.U (B.x+M.q*B.c) B.X
def backSlope : ℝ := slope M.U B.X B.z
def endSlope : ℝ := slope M.U B.y B.w

lemma xmid : B.x < B.x+M.q*B.c := by linarith only [mul_pos M.price B.cpos]
lemma midX : B.x+M.q*B.c < B.X := by
  linarith only [B.xd,mul_lt_mul_of_pos_right B.cheap B.cpos]
lemma mid0 : 0 ≤ B.x+M.q*B.c := B.x0.trans B.xmid.le
lemma midPos : 0 < B.midSlope := slope_pos M.U B.mid0 B.midX
lemma Vmid : B.V ≤ B.midSlope :=
  slope_le M.U B.mid0 B.midX B.probe' (B.midX.le.trans B.probe) B.Xy.le

lemma zX : B.X ≤ B.z := by linarith only [B.zd,mul_nonneg M.price.le B.t0]

lemma init_gain :
    M.q*B.c*B.midSlope < M.d*(M.W B.w-M.W B.z) := by
  have h : B.s-M.q*B.z = B.x+M.q*B.c := by
    rw [B.sd]
    linarith only [congrArg (fun j => M.q*j) B.zcash]
  have a := B.first.opt B.z B.z0 (by rw [h]; exact B.mid0)
  rw [B.scash,h] at a
  have b := gain_strict M.U B.xmid
    (slope_lt M.U B.x0 B.xmid B.midX B.xmid B.midX.le)
  unfold midSlope
  linarith only [a,b]

lemma middle_gain :
    M.U.u B.y-M.U.u B.X ≤ B.c*B.midSlope := by
  have a := gain_upper M.U B.Xy (slope_le M.U B.mid0 B.midX B.Xy B.midX.le B.Xy.le)
  rw [show B.y-B.X = B.c by linarith only [B.yd]] at a
  exact a

lemma z_gain :
    M.U.u B.z-M.U.u B.X ≤ M.q*B.t*B.midSlope := by
  rcases B.zX.eq_or_lt with h|h
  · rw [← h,sub_self]
    exact mul_nonneg (mul_nonneg M.price.le B.t0) B.midPos.le
  have a := gain_upper M.U h (slope_le M.U B.mid0 B.midX h B.midX.le h.le)
  rw [show B.z-B.X = M.q*B.t by linarith only [B.zd]] at a
  exact a

lemma F_middle : M.F B.w-M.F B.z ≤ M.U.u B.y-M.U.u B.X := by
  have a := M.future.realized B.w0 B.pred
  have b := M.future.offer B.z0 B.t0 (by linarith only [B.zd,B.xp])
  rw [B.wcash] at a
  rw [show B.z-M.q*B.t=B.X by linarith only [B.zd]] at b
  linarith only [a,b]

lemma premium_id {h l : ℝ} (hh : 0 ≤ h) (hl : 0 ≤ l) :
    prem (M := M) h l = M.d*((M.W h-M.W l)-(M.F h-M.F l)) := by
  rw [M.recur h hh,M.recur l hl]
  unfold prem
  ring

lemma paid :
    (M.q-M.d)*B.c*B.V < prem (M := M) B.w B.z := by
  have v := mul_le_mul_of_nonneg_left B.Vmid
    (mul_nonneg B.gapPos.le B.cpos.le)
  have f := mul_le_mul_of_nonneg_left (B.F_middle.trans B.middle_gain) M.pos.le
  rw [premium_id B.w0 B.z0]
  linarith only [v,f,B.init_gain]

lemma rate :
    (M.q-M.d)*B.c < M.g*(M.e-M.l)*M.q*B.t := by
  have s := M.compare B.xp.le B.Xy.le B.zd B.wd B.pred
  have g := mul_nonneg M.intensity (sub_nonneg.mpr M.lower)
  have r : M.d*(M.g*(M.e-M.l)/M.e) ≤ M.g*(M.e-M.l) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ M.ep).2
    linarith only [mul_le_mul_of_nonneg_right M.ordered g]
  have u := mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (M.U.inc B.xp.le B.zX))
  have b := mul_le_mul_of_nonneg_left B.z_gain g
  apply lt_of_mul_lt_mul_right _ B.midPos.le
  linarith only [mul_le_mul_of_nonneg_left s M.pos.le,B.init_gain,
    mul_le_mul_of_nonneg_left B.middle_gain M.pos.le,u,b]

include B in
lemma dtwo : M.q < 2*M.d := by
  have h : M.g*(M.e-M.l) ≤ 1 := by linarith only [M.patient,M.ep]
  have a := mul_le_mul_of_nonneg_right h (mul_nonneg M.price.le B.t0)
  have b := mul_le_mul_of_nonneg_left B.tc M.price.le
  apply lt_of_mul_lt_mul_right _ B.cpos.le
  linarith only [B.rate,a,b]

lemma tpos : 0 < B.t := by
  have p := (mul_pos B.gapPos B.cpos).trans B.rate
  exact pos_of_mul_pos_right p
    (mul_nonneg (mul_nonneg M.intensity (sub_nonneg.mpr M.lower)) M.price.le)

lemma Xz : B.X < B.z := by linarith only [B.zd,mul_pos M.price B.tpos]
lemma yw' : B.y < B.w := by linarith only [B.wd,mul_pos M.price B.tpos]

lemma G_inc {h l : ℝ} (hl : 0 ≤ l) (ord : l ≤ h) :
    M.U.u h-M.U.u l ≤ M.G h-M.G l := by
  obtain ⟨j,J,E⟩ := M.tempt.get l hl
  have a := increment M.U.concave J.cash
    (show l-M.q*j ≤ l by linarith only [mul_nonneg M.price.le J.save])
    (sub_nonneg.mpr ord)
  rw [show l-M.q*j+(h-l)=h-M.q*j by ring, show l+(h-l)=h by ring] at a
  have r := M.tempt.offer (hl.trans ord) J.save (by linarith only [J.cash,ord])
  linarith only [a,E,r]

lemma transfer :
    prem (M := M) B.w B.z ≤ M.d*M.g*(M.q*B.t*(B.backSlope-B.endSlope)) := by
  have a := G_inc (M := M) B.z0 (show B.z ≤ B.w by linarith only [B.zcash,B.cpos])
  have b := slope_eq M.U B.Xz
  have c := slope_eq M.U B.yw'
  rw [show B.z-B.X=M.q*B.t by linarith only [B.zd]] at b
  rw [show B.w-B.y=M.q*B.t by linarith only [B.wd]] at c
  unfold prem backSlope endSlope
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg M.pos.le M.intensity)
  linarith only [a,b,c,B.F_middle]

end Future.ForecastFloor.Frame
