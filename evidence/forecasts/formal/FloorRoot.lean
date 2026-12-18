import FloorTheorem
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
The optional implicit threshold.  The pointwise exclusion in FloorTheorem
does not need topology.  Only existence of the root uses continuity.
-/
noncomputable section
namespace Future.ForecastFloor
variable {q x w t : ℝ}

lemma continuous_phi {Y : ℝ → ℝ} (hq : 0 < q) (x : ℝ)
    (hy : Continuous Y) (pos : ∀ s, 0 < Y s) :
    Continuous (fun s => phi q x (Y s)) := by
  have g : Continuous (fun s => (Y s-x)/2) :=
    (hy.sub continuous_const).div_const 2
  have h : Continuous (fun s => (1-q)*Y s) :=
    continuous_const.mul hy
  have a : Continuous (fun s => width q x (Y s)) :=
    g.min (h.div_const (2*q))
  have b : Continuous (fun s => (Y s-x)*width q x (Y s)) :=
    (hy.sub continuous_const).mul a
  have c : Continuous (fun s => 64*q^2*Y s) := continuous_const.mul hy
  have d : Continuous (fun s => (Y s-x)*width q x (Y s)/(64*q^2*Y s)) :=
    b.div c (fun s => by have := pos s; positivity)
  exact ((hy.sub continuous_const).div_const 4).min ((h.div_const 4).min d)

/-- The data-defined root of the forecast bound. -/
def Root (q x w t : ℝ) : Prop :=
  0 < t ∧ x < w-q*t ∧ t = phi q x (w-q*t)

lemma root_le (q0 : 0 < q) (cheap : q < 1) (x0 : 0 ≤ x)
    {T : ℝ} (a : Root q x w t) (b : Root q x w T) : t ≤ T := by
  by_contra! h
  have y : w-q*t ≤ w-q*T := by linarith only [mul_le_mul_of_nonneg_left h.le q0.le]
  exact (not_le_of_gt h) (a.2.2.le.trans ((phi_mono q0 cheap x0 a.2.1 y).trans b.2.2.ge))

theorem root_unique (q0 : 0 < q) (cheap : q < 1) (x0 : 0 ≤ x) (xw : x < w) :
    ∃! t, Root q x w t := by
  let h := (w-x)/2
  have hp : 0 < h := by unfold h; linarith only [xw]
  have wp := x0.trans_lt xw
  let Y := fun s : ℝ => max (w/2) (w-q*s)
  have yc : Continuous Y :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have yp : ∀ s, 0 < Y s := fun s =>
    lt_of_lt_of_le (by linarith only [wp] : 0 < w/2) (le_max_left _ _)
  have yr : ∀ s ∈ Set.Icc 0 h, Y s = w-q*s := by
    intro s hs
    have v := (mul_le_mul_of_nonneg_left hs.2 q0.le).trans
      (mul_le_mul_of_nonneg_right cheap.le hp.le)
    unfold Y
    apply max_eq_right
    unfold h at v
    linarith only [v,x0]
  let f := fun s => s - phi q x (Y s)
  have fc : Continuous f := continuous_id.sub (continuous_phi q0 x yc yp)
  have f0 : f 0 < 0 := by
    unfold f
    rw [yr 0 ⟨le_rfl,hp.le⟩,mul_zero,sub_zero]
    linarith only [phi_pos q0 cheap x0 xw]
  have fh : 0 < f h := by
    unfold f
    rw [yr h ⟨hp.le,le_rfl⟩]
    have a := phi_le q x (w-q*h)
    have b : 2*h=w-x := by unfold h; ring
    linarith only [a,b,mul_pos q0 hp,hp]
  obtain ⟨T,range,eq⟩ := intermediate_value_Icc hp.le fc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f h) from ⟨f0.le,fh.le⟩)
  have Tp : 0 < T := by
    rcases range.1.eq_or_lt with e|l
    · rw [← e] at eq
      exact False.elim ((ne_of_lt f0) eq)
    exact l
  have Tk : x < w-q*T := by
    have r := (mul_le_mul_of_nonneg_left range.2 q0.le).trans
      (mul_le_mul_of_nonneg_right cheap.le hp.le)
    unfold h at r
    linarith only [r,xw]
  unfold f at eq
  rw [yr T range] at eq
  have a : Root q x w T := ⟨Tp,Tk,sub_eq_zero.mp eq⟩
  refine ⟨T,a,?_⟩
  intro t b
  exact le_antisymm (root_le q0 cheap x0 b a) (root_le q0 cheap x0 a b)

end Future.ForecastFloor

namespace Future.Model
open ForecastFloor

/-- Every optimizing forecast exceeds the implicit threshold computed
from the first observed purchase x and its resulting balance w. -/
theorem forecast_above_root (M : Model) {x w t T : ℝ}
    (cheap : M.q < 1) (x0 : 0 ≤ x) (root : Root M.q x w t)
    (first : Best M.U M.W M.q M.d (x+M.q*w) w)
    (pred : Best M.U M.W M.q M.e w T) :
    t < T := by
  have eq : w-M.q*t+M.q*t = w := by ring
  exact M.forecast_threshold cheap x0 root.2.1 (by rw [eq]; exact first)
    root.2.2.le (by rw [eq]; exact pred)

end Future.Model
