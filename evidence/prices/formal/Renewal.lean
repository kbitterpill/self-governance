import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter 
open scoped Topology

noncomputable section
namespace PriceGrid

/-- A primitive with exponential integrating factor, used on each new unit interval. -/
def prim (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, Real.exp (-(t + 1)) * g t

lemma primContinuous {g : ℝ → ℝ} (h : Continuous g) : Continuous (prim g) := by
  have e : Continuous (fun t : ℝ => Real.exp (-(t + 1)) * g t) :=
    (Real.continuous_exp.comp ((continuous_id'.add continuous_const).neg)).mul h
  exact intervalIntegral.continuous_primitive e.intervalIntegrable 0

lemma derivPrim {g : ℝ → ℝ} (h : Continuous g) (x : ℝ) :
    HasDerivAt (prim g) (Real.exp (-(x + 1)) * g x) x := by
  have e : Continuous (fun t : ℝ => Real.exp (-(t + 1)) * g t) :=
    (Real.continuous_exp.comp ((continuous_id'.add continuous_const).neg)).mul h
  exact intervalIntegral.integral_hasDerivAt_right (e.intervalIntegrable 0 x)
    (e.stronglyMeasurableAtFilter volume _) e.continuousAt

/-- The nth continuation of the renewal function. It is exact up to n+1. -/
def H : ℕ → ℝ → ℝ
  | 0 => Real.exp
  | n+1 => fun x => Real.exp x * (1 - prim (H n) (max 0 (x - 1)))

lemma hstep (n : ℕ) (x : ℝ) : H (n+1) x =
    Real.exp x * (1 - prim (H n) (max 0 (x - 1))) := rfl

lemma contH (n : ℕ) : Continuous (H n) := by
  induction n with
  | zero => exact Real.continuous_exp
  | succ n h =>
    exact Real.continuous_exp.mul (continuous_const.sub
      ((primContinuous h).comp (continuous_const.max (continuous_id'.sub continuous_const))))

lemma firstH (n : ℕ) {x : ℝ} (hx : x ≤ 1) : H n x = Real.exp x := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [hstep, max_eq_left (by linarith : x-1 ≤ 0)]
    simp [prim]

lemma stableH (n : ℕ) {x : ℝ} (hx : x ≤ (n : ℝ) + 1) : H (n+1) x = H n x := by
  induction n generalizing x with
  | zero =>
    rw [firstH, firstH] <;> norm_num at * <;> linarith
  | succ n ih =>
    rw [hstep, hstep]
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_max_left _ _)] at ht
    change Real.exp (-(t+1)) * H (n+1) t = Real.exp (-(t+1)) * H n t
    congr 1
    apply ih
    push_cast at hx
    exact ht.2.trans (max_le (by positivity) (by linarith))

lemma derivHfirst (n : ℕ) {x : ℝ} (hx : x < 1) : HasDerivAt (H n) (H n x) x := by
  rw [show H n x = Real.exp x from firstH n hx.le]
  apply (Real.hasDerivAt_exp x).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with y hy
  exact firstH n (le_of_lt hy)

lemma derivH (n : ℕ) {x : ℝ} (h : 1 < x) (hx : x ≤ (n:ℝ) + 1) :
    HasDerivAt (H n) (H n x - H n (x-1)) x := by
  cases n with
  | zero => norm_num at hx; linarith
  | succ n =>
    have w := (derivPrim (contH n) (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
    have e := (Real.hasDerivAt_exp x).mul (w.const_sub 1)
    have k : Real.exp x * Real.exp (-(x-1+1)) = 1 := by
      rw [← Real.exp_add, show x + -(x-1+1) = 0 by ring, Real.exp_zero]
    have ec : H (n+1) =ᶠ[𝓝 x] (fun z => Real.exp z * (1 - prim (H n) (z-1))) := by
      filter_upwards [lt_mem_nhds h] with y hy
      rw [hstep, max_eq_right (sub_nonneg.mpr (le_of_lt hy))]
    push_cast at hx
    rw [ec.eq_of_nhds, stableH n (by linarith : x-1 ≤ (n:ℝ)+1)]
    have e' : HasDerivAt (fun z => Real.exp z * (1 - prim (H n) (z-1)))
        (Real.exp x * (1-prim (H n) (x-1)) +
          Real.exp x * -(Real.exp (-(x-1+1)) * H n (x-1) * 1)) x := e
    rw [show Real.exp x * (1-prim (H n) (x-1)) - H n (x-1) =
        Real.exp x * (1-prim (H n) (x-1)) +
          Real.exp x * -(Real.exp (-(x-1+1)) * H n (x-1) * 1) by
            rw [mul_neg, mul_one, ← mul_assoc (Real.exp x) _ (H n (x-1)), k]
            ring]
    exact e'.congr_of_eventuallyEq ec

lemma strict_pieces {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn g (Icc a b)) (h2 : StrictMonoOn g (Icc b c)) :
    StrictMonoOn g (Icc a c) := by
  intro x hx y hy hxy
  by_cases h : y ≤ b
  · exact h1 ⟨hx.1, hxy.le.trans h⟩ ⟨hy.1,h⟩ hxy
  by_cases j : b ≤ x
  · exact h2 ⟨j,hx.2⟩ ⟨j.trans hxy.le,hy.2⟩ hxy
  exact (h1 ⟨hx.1, (lt_of_not_ge j).le⟩ ⟨hab,le_rfl⟩ (lt_of_not_ge j)).trans
    (h2 ⟨le_rfl,hbc⟩ ⟨(lt_of_not_ge h).le,hy.2⟩ (lt_of_not_ge h))

lemma nextH {n : ℕ} {b : ℝ} (hb : 1 ≤ b) (hn : b ≤ n)
    (m : StrictMonoOn (H n) (Icc 0 b)) : StrictMonoOn (H n) (Icc b (b+1)) := by
  have z : StrictMonoOn (fun x => Real.exp (-x) * (H n x - H n b)) (Icc b (b+1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((Real.continuous_exp.comp continuous_id'.neg).mul ((contH n).sub continuous_const)).continuousOn
    rw [interior_Icc]
    intro x hx
    rcases hx with ⟨hx, hx'⟩
    have a := derivH n (by linarith : 1 < x) (by linarith)
    have d := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id' x).neg)
    have w := d.mul (a.sub_const (H n b))
    change 0 < deriv (fun t => Real.exp (-t) * (H n t - H n b)) x
    rw [show deriv (fun t => Real.exp (-t) * (H n t - H n b)) x = _ from w.deriv]
    simp only [Function.comp_apply]
    have r : H n (x-1) < H n b :=
      m ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
    nlinarith [mul_pos (Real.exp_pos (-x)) (sub_pos.mpr r)]
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (contH n).continuousOn
  rw [interior_Icc]
  intro x hx
  rcases hx with ⟨hx,hx'⟩
  have w := z ⟨le_rfl,by linarith⟩ ⟨hx.le,hx'.le⟩ hx
  simp only [sub_self, mul_zero] at w
  have j := pos_of_mul_pos_right w (Real.exp_pos (-x)).le
  have r : H n (x-1) < H n b :=
    m ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  rw [(derivH n (by linarith : 1 < x) (by linarith)).deriv]
  linarith

lemma strictHaux (n j : ℕ) (hj : j ≤ n) : StrictMonoOn (H n) (Icc 0 ((j:ℝ)+1)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    intro x hx y hy hxy
    rw [firstH n hx.2, firstH n hy.2]
    exact Real.exp_lt_exp.mpr hxy
  | succ j ih =>
    have h := ih (by omega)
    push_cast
    exact strict_pieces (by positivity) (by linarith) h
      (nextH (by simp) (by exact_mod_cast hj) h)


def R (q : ℕ) : ℝ := (H q q)⁻¹
def f (q : ℕ) (x : ℝ) : ℝ := if x < 0 then 0 else R q * H q x

lemma strictH (q : ℕ) : StrictMonoOn (H q) (Icc 0 (q:ℝ)) :=
  (strictHaux q q le_rfl).mono (Icc_subset_Icc le_rfl (by linarith))

lemma zeroH (q : ℕ) : H q 0 = 1 := by rw [firstH q (by norm_num), Real.exp_zero]

lemma posH (q : ℕ) {u : ℝ} (hu : u ∈ Icc 0 (q:ℝ)) : 0 < H q u := by
  have t := (strictH q).monotoneOn (left_mem_Icc.mpr (by positivity)) hu hu.1
  rw [zeroH] at t
  linarith

lemma posR (q : ℕ) : 0 < R q := inv_pos.mpr (posH q (right_mem_Icc.mpr (by positivity)))

lemma fpos {q : ℕ} {u : ℝ} (hu : u ∈ Icc 0 (q:ℝ)) : 0 < f q u := by
  rw [f, if_neg (not_lt.mpr hu.1)]
  exact mul_pos (posR q) (posH q hu)

lemma fneg (q : ℕ) {u : ℝ} (hu : u < 0) : f q u = 0 := by rw [f, if_pos hu]

lemma fzero (q : ℕ) : f q 0 = R q := by simp [f, zeroH]

lemma fmax (q : ℕ) : f q q = 1 := by
  rw [f, if_neg (by simp), R]
  exact inv_mul_cancel₀ (posH q (right_mem_Icc.mpr (by positivity))).ne'

lemma strict_f (q : ℕ) : StrictMonoOn (f q) (Icc 0 (q:ℝ)) := by
  intro x hx y hy h
  simp only [f, if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hy.1)]
  exact mul_lt_mul_of_pos_left (strictH q hx hy h) (posR q)

lemma contf (q : ℕ) : ContinuousOn (f q) (Ici 0) := by
  refine ((continuous_const (y := R q)).mul (contH q)).continuousOn.congr ?_
  intro x hx
  exact if_neg (not_lt.mpr hx)

lemma contAt {q : ℕ} {x : ℝ} (h : 0 < x) : ContinuousAt (f q) x :=
  (contf q).continuousAt (Ici_mem_nhds h)

lemma nonneg_f (q : ℕ) {x : ℝ} (u : x ≤ (q:ℝ)) : 0 ≤ f q x := by
  rcases lt_or_ge x 0 with h|h
  · exact (fneg q h).ge
  exact (fpos ⟨h,u⟩).le

lemma mono_f {q : ℕ} : MonotoneOn (f q) (Iic (q:ℝ)) := by
  intro x hx y hy h
  rcases lt_or_ge x 0 with j|j
  · rw [fneg q j]; exact nonneg_f q hy
  exact (strict_f q).monotoneOn ⟨j,hx⟩ ⟨j.trans h,hy⟩ h

lemma f_le_one {q : ℕ} {x : ℝ} (hx : x ≤ (q:ℝ)) : f q x ≤ 1 :=
  (mono_f (q:=q) hx (mem_Iic.mpr le_rfl) hx).trans_eq (fmax q)

lemma deriv_f {q : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 (q:ℝ)) (hj : x ≠ 1) :
    HasDerivAt (f q) (f q x - f q (x-1)) x := by
  have he : f q =ᶠ[𝓝 x] (fun t => R q * H q t) := by
    filter_upwards [lt_mem_nhds hx.1] with y hy using if_neg (not_lt.mpr hy.le)
  rcases lt_or_gt_of_ne hj with j|j
  · rw [he.eq_of_nhds, fneg q (by linarith : x-1 < 0), sub_zero]
    exact ((derivHfirst q j).const_mul (R q)).congr_of_eventuallyEq he
  · have h : f q (x-1) = R q * H q (x-1) := if_neg (by linarith)
    rw [he.eq_of_nhds, h, ← mul_sub]
    exact ((derivH q j (by linarith [hx.2])).const_mul _).congr_of_eventuallyEq he

end PriceGrid
end
