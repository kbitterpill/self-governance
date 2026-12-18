import FloorSlopes

/-!
Geometry of the first budget, its forecast and the auxiliary comparisons.
The price q in Market is one over the gross return.  In Frame, c is the
half gap from x to y, H is the budget increment, r is a positive probe.
-/
noncomputable section
namespace Future.ForecastFloor

def width (q x y : ℝ) : ℝ := min ((y-x)/2) ((1-q)*y/(2*q))

/-- Observable lower bound when the anticipated purchase y exceeds x. -/
def phi (q x y : ℝ) : ℝ :=
  min ((y-x)/4) (min ((1-q)*y/4) ((y-x)*width q x y/(64*q^2*y)))

/-- A putative violation. Auxiliary prices and budgets are tied down
by identities. Only the observed first and forecast optima are used. -/
structure Frame (M : Model) where
  x : ℝ
  y : ℝ
  t : ℝ
  w : ℝ
  s : ℝ
  m : ℝ
  n : ℝ
  z : ℝ
  X : ℝ
  c : ℝ
  H : ℝ
  r : ℝ
  cheap : M.q < 1
  x0 : 0 ≤ x
  cpos : 0 < c
  Hpos : 0 < H
  rpos : 0 < r
  wd : w = y + M.q*t
  sd : s = x + M.q*w
  nd : n = s + H
  md : m = s + H/2
  xd : X = x+c
  yd : y = X+c
  zd : z = X+M.q*t
  hc : H ≤ c
  hq : 2*M.q*H ≤ (1-M.q)*y
  rc : r ≤ c
  rq : 4*r ≤ (1-M.q)*y
  tc : 2*t ≤ c
  tq : 4*t ≤ (1-M.q)*y
  small : 32*M.q^2*y*t ≤ c*H
  first : Best M.U M.W M.q M.d s w
  pred : Best M.U M.W M.q M.e w t

variable {M : Model} {x y t : ℝ}

/-- The proposed violation supplies all the auxiliary constants. -/
def frameOf (cheap : M.q < 1) (x0 : 0 ≤ x) (xy : x < y)
    (first : Best M.U M.W M.q M.d (x+M.q*(y+M.q*t)) (y+M.q*t))
    (pred : Best M.U M.W M.q M.e (y+M.q*t) t)
    (small : t ≤ phi M.q x y) : Frame M := by
  have q := M.price
  have yp : 0 < y := lt_of_le_of_lt x0 xy
  have cp : 0 < (y-x)/2 := by linarith
  have ky := mul_pos (sub_pos.mpr cheap) yp
  have hp : 0 < width M.q x y :=
    lt_min cp (div_pos ky (by positivity))
  have hc : width M.q x y ≤ (y-x)/2 := min_le_left _ _
  have hq : 2*M.q*width M.q x y ≤ (1-M.q)*y := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*M.q)).mp (min_le_right _ _)
  have sm := le_min_iff.mp small
  have sq := le_min_iff.mp sm.2
  have st := (le_div_iff₀ (by positivity : 0 < 64*M.q^2*y)).mp sq.2
  exact {
    x := x, y := y, t := t, w := y+M.q*t, s := x+M.q*(y+M.q*t)
    n := x+M.q*(y+M.q*t)+width M.q x y
    m := x+M.q*(y+M.q*t)+width M.q x y/2
    X := x+(y-x)/2, c := (y-x)/2, H := width M.q x y
    r := min ((y-x)/2) ((1-M.q)*y/4)
    z := x+(y-x)/2+M.q*t, cheap := cheap, x0 := x0
    cpos := cp, Hpos := hp, rpos := lt_min cp (by positivity)
    wd := rfl, sd := rfl, nd := rfl, md := rfl, xd := rfl, yd := by ring, zd := rfl
    hc := hc, hq := hq, rc := min_le_left _ _
    rq := by linarith only [min_le_right ((y-x)/2) ((1-M.q)*y/4)]
    tc := by linarith only [sm.1]
    tq := by linarith only [sq.1]
    small := by linarith only [st]
    first := first, pred := pred }

namespace Frame
variable (B : Frame M)

/-- Alternative purchase when the first choice carries n to tomorrow. -/
def cash : ℝ := B.s-M.q*B.n

/-- Secants on a short interval before y and after t. -/
def V : ℝ := slope M.U (B.y-M.q*B.r) B.y
def U : ℝ := slope M.U B.t (B.t+B.r)

/-- Discounted increase in the forecast's value of resisting temptation. -/
def prem (hi lo : ℝ) : ℝ := M.d*M.g*((M.F hi-M.G hi)-(M.F lo-M.G lo))

lemma t0 : 0 ≤ B.t := B.pred.save
lemma w0 : 0 ≤ B.w := B.first.save
lemma yp : 0 < B.y := by linarith only [B.x0,B.yd,B.xd,B.cpos]
lemma xp : 0 < B.X := by linarith only [B.x0,B.xd,B.cpos]
lemma xX : B.x < B.X := by linarith only [B.xd,B.cpos]
lemma Xy : B.X < B.y := by linarith only [B.yd,B.cpos]
lemma yw : B.y ≤ B.w := by linarith only [B.wd,mul_nonneg M.price.le B.t0]
lemma tw : B.t < B.w := by linarith only [B.yw,B.yd,B.xd,B.cpos,B.x0,B.tc]
lemma ws : B.w ≤ B.s := by
  by_contra! h
  exact (not_le_of_gt B.tw) (saving_order B.first B.pred h)

lemma wm : B.w < B.m := by linarith only [B.ws,B.md,B.Hpos]
lemma mn : B.m < B.n := by linarith only [B.md,B.nd,B.Hpos]
lemma sn : B.s < B.n := by linarith only [B.nd,B.Hpos]
lemma wn : B.w < B.n := B.wm.trans B.mn
lemma sm : B.s < B.m := by linarith only [B.md,B.Hpos]
lemma m0 : 0 ≤ B.m := B.w0.trans B.wm.le
lemma n0 : 0 ≤ B.n := B.w0.trans B.wn.le
lemma z0 : 0 ≤ B.z := by linarith only [B.xp,B.zd,mul_nonneg M.price.le B.t0]
lemma zcash : B.w-B.z=B.c := by linarith only [B.wd,B.zd,B.yd]
lemma scash : B.s-M.q*B.w=B.x := by linarith only [B.sd]
lemma wcash : B.w-M.q*B.t=B.y := by linarith only [B.wd]
lemma qtw : B.w-B.t ≤ B.y := by
  linarith only [B.wd,mul_le_mul_of_nonneg_right B.cheap.le B.t0]
lemma cqt : 2*B.c ≤ M.q*(B.w-B.t) := by
  linarith only [B.ws,B.sd,B.wd,B.xd,B.yd]
lemma cqy : 2*B.c ≤ M.q*B.y :=
  B.cqt.trans (mul_le_mul_of_nonneg_left B.qtw M.price.le)
lemma ty : 4*B.t ≤ B.y := by
  linarith only [B.tq,mul_pos M.price B.yp]
lemma tH : 64*M.q*B.t ≤ B.H := by
  have a := mul_le_mul_of_nonneg_right B.cqy B.Hpos.le
  apply le_of_mul_le_mul_left _ (mul_pos M.price B.yp)
  linarith only [a,B.small]

lemma tcash : B.t+B.r ≤ B.cash := by
  have a := mul_le_mul_of_nonneg_left (B.yw.trans B.ws) (sub_nonneg.mpr B.cheap.le)
  have b := congrArg (fun j => M.q*j) B.nd
  unfold cash
  linarith only [B.hq,B.tq,B.rq,a,b]
lemma cashx : B.cash < B.x := by
  unfold cash
  linarith only [B.sd,mul_lt_mul_of_pos_left B.wn M.price]
lemma cash0 : 0 ≤ B.cash := by linarith only [B.t0,B.rpos,B.tcash]

lemma probe : B.X ≤ B.y-M.q*B.r := by
  linarith only [B.yd,B.rc,mul_lt_mul_of_pos_right B.cheap B.rpos]
lemma probe' : B.y-M.q*B.r < B.y := by
  linarith only [mul_pos M.price B.rpos]
lemma probe0 : 0 ≤ B.y-M.q*B.r := B.xp.le.trans B.probe
lemma Vpos : 0 < B.V := slope_pos M.U B.probe0 B.probe'
lemma tr : B.t < B.t+B.r := by linarith only [B.rpos]
lemma Upos : 0 < B.U := slope_pos M.U B.t0 B.tr

lemma separate : B.t+B.r < B.y-M.q*B.r :=
  lt_of_le_of_lt B.tcash (B.cashx.trans (B.xX.trans_le B.probe))
lemma VU : B.V < B.U :=
  slope_lt M.U B.t0 B.tr B.probe' (B.tr.trans B.separate) (B.separate.le.trans B.probe'.le)

/-- The anticipated choice rules out buying a little more next wealth. -/
lemma eU : M.e*B.U ≤ M.q*B.V := by
  have a := B.pred.opt (B.t+B.r) (B.t0.trans B.tr.le)
    (by rw [B.wd]; linarith only [B.probe0])
  rw [B.wcash,show B.w-M.q*(B.t+B.r) = B.y-M.q*B.r by rw [B.wd]; ring] at a
  have z := mul_le_mul_of_nonneg_left (M.rises B.t0 B.tr.le) M.ep.le
  have u : B.r*B.U = M.U.u (B.t+B.r)-M.U.u B.t := by
    unfold U
    simpa using slope_eq M.U B.tr
  have v : M.q*B.r*B.V = M.U.u B.y-M.U.u (B.y-M.q*B.r) := by
    unfold V
    simpa using slope_eq M.U B.probe'
  apply le_of_mul_le_mul_left _ B.rpos
  rw [← u] at z
  linarith only [a,z,v]

lemma dU : M.d*B.U ≤ M.q*B.V :=
  (mul_le_mul_of_nonneg_right M.ordered B.Upos.le).trans B.eU
include B in
lemma cheapD : M.d < M.q := by
  apply lt_of_mul_lt_mul_right _ B.Upos.le
  exact B.dU.trans_lt (mul_lt_mul_of_pos_left B.VU M.price)
include B in
lemma gapPos : 0 < M.q-M.d := sub_pos.mpr B.cheapD

end Frame
end Future.ForecastFloor
