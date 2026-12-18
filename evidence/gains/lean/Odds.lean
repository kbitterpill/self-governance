import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The shifted-ratio rule in the unequal-rights paper.
h=(1-z)/z is the common shift. The weights of the optimizing set w
are in [0,1]. Its ratio dominates all fraction vectors in the cube.
The two deviation inequalities allow consent-preserving revision.
-/
open Finset Real
noncomputable section
namespace Odds

def width (a b : ℝ) := 1/b-1/a
def F (R : ℝ) := R-1-log R
def G (R : ℝ) := log R + 1/R - 1

lemma wpos {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : 0 ≤ width a b :=
  sub_nonneg.mpr (one_div_le_one_div_of_le hb h)

lemma wA {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a*width a b=a/b-1 := by
  unfold width
  field_simp

lemma wB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b*width a b=1-1/(a/b) := by
  unfold width
  field_simp

lemma nonneg (R : ℝ) (hr : 0 < R) : 0 ≤ F R ∧ 0 ≤ G R := by
  have t := log_le_sub_one_of_pos hr
  have u := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at u
  unfold F G
  rw [one_div]
  constructor <;> linarith

lemma log_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b*width a b ≤ log (a/b) ∧ log (a/b) ≤ a*width a b := by
  have t := nonneg (a/b) (by positivity)
  unfold F G at t
  rw [wA ha hb,wB ha hb]
  constructor <;> linarith

def change (a b h v : ℝ) := (h+v)*width a b-log (a/b)

lemma endpoint_order (h a b : ℝ) (hh : 0 < h) (hb : h ≤ b) (ha : a ≤ h+1)
    (hab : b ≤ a) :
    change a b h 0 ≤ 0 ∧ 0 ≤ change a b h 1 := by
  have hp : 0 < b := by linarith
  have hq : 0 < a := by linarith
  have hw := wpos hp hab
  have t := log_bounds hq hp
  unfold change
  constructor <;> nlinarith

lemma bounds (h a b v : ℝ) (hh : 0 < h) (hb : h ≤ b) (ha : a ≤ h+1)
    (hab : b ≤ a) (hv : 0 ≤ v ∧ v ≤ 1) :
    -G ((h+1)/h) ≤ change a b h v ∧ change a b h v ≤ F ((h+1)/h) := by
  have hp : 0 < b := by linarith
  have hq : 0 < a := by linarith
  have hp1 : 0 < h+1 := by linarith
  have splitting (w : ℝ) : change (h+1) h h w =
    change (h+1) a h w + change a b h w + change b h h w := by
    simp only [change,width,log_div hp1.ne' hh.ne',
      log_div hq.ne' hp.ne',log_div hp1.ne' hq.ne',log_div hp.ne' hh.ne']
    ring
  have ap := endpoint_order h (h+1) a hh (by linarith) le_rfl ha
  have bp := endpoint_order h b h hh le_rfl (by linarith) hb
  have w := wpos hp hab
  have top : change (h+1) h h 1 = F ((h+1)/h) := by
    rw [change,F,wA hp1 hh]
  have low : change (h+1) h h 0 = -G ((h+1)/h) := by
    rw [change,G,add_zero,wB hp1 hh]; ring
  rw [← low,← top, splitting,splitting]
  unfold change at *
  constructor <;> nlinarith

lemma first_normalized (a b R t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : b ≤ a) (hR : 0 < R) (ht : t ≤ R*b) :
    t*width a b-log (a/b) ≤ F R := by
  have h := log_le_sub_one_of_pos (show 0 < R/(a/b) by positivity)
  rw [log_div hR.ne' (by positivity : a/b ≠ 0),div_div_eq_mul_div] at h
  have w := mul_le_mul_of_nonneg_right ht (wpos hb hab)
  rw [mul_assoc, wB ha hb] at w
  rw [show R*(1-1/(a/b))=R-R*b/a by field_simp] at w
  unfold F
  linarith

lemma second_normalized (a b R s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : b ≤ a) (hR : 0 < R) (hs : a/R ≤ s) :
    log (a/b)-s*width a b ≤ G R := by
  have h := log_le_sub_one_of_pos (show 0 < (a/b)/R by positivity)
  rw [log_div (by positivity : a/b ≠ 0) hR.ne'] at h
  have w := mul_le_mul_of_nonneg_right hs (wpos hb hab)
  rw [show (a/R)*width a b=(a/b)/R-1/R by
    rw [div_mul_eq_mul_div,wA ha hb,sub_div]] at w
  unfold G
  linarith

variable {ι : Type*} [Fintype ι]
def mass (p v : ι → ℝ) := ∑ i,p i*v i
def Legal (w : ι → ℝ) := ∀ i, 0 ≤ w i ∧ w i ≤ 1
def cost (h : ℝ) (p w : ι → ℝ) := h+mass p w
def allocation (p C h a b : ℝ) (w : ι → ℝ) :=
  fun i => p+C*change a b h (w i)

omit [Fintype ι] in
theorem shares (p C h a b : ℝ) (w : ι → ℝ)
    (hh : 0 < h) (hb : h ≤ b) (ha : a ≤ h+1)
    (hab : b ≤ a) (hw : Legal w) (hc : 0 ≤ C)
    (lo : C*G ((h+1)/h) ≤ p) (hi : C*F ((h+1)/h) ≤ 1-p) :
    Legal (allocation p C h a b w) := by
  intro i
  have t := bounds h a b (w i) hh hb ha hab (hw i)
  unfold allocation
  constructor <;> nlinarith

lemma value (p C h a b : ℝ) (q w : ι → ℝ) (hq : ∑ i, q i = 1) :
    mass q (allocation p C h a b w) =
      p+C*(cost h q w*width a b-log (a/b)) := by
  calc
    _ = (∑ i,q i)*(p+C*(h*width a b-log (a/b))) + C*width a b*mass q w := by
      unfold mass allocation change
      rw [sum_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hq,cost]; ring

theorem payoffs (p C h : ℝ) (a b w : ι → ℝ)
    (na : ∑ i, a i = 1) (nb : ∑ i,b i = 1)
    (ha : 0 < cost h a w) (hb : 0 < cost h b w) :
    let x:=allocation p C h (cost h a w) (cost h b w) w
    let R:=cost h a w/cost h b w
    mass a x-p = C*F R ∧ p-mass b x = C*G R := by
  dsimp only
  rw [value _ _ _ _ _ _ _ na,value _ _ _ _ _ _ _ nb,wA ha hb,wB ha hb,F,G]
  constructor <;> ring

theorem first_deviation (p C h R A B : ℝ) (a b v : ι → ℝ)
    (na : ∑ i, a i = 1) (hR : 0 < R) (hc : 0 ≤ C)
    (hb : 0 < B) (ha : B ≤ A) (hv : Legal v)
    (best : ∀ u, Legal u → cost h a u ≤ R*cost h b u)
    (consent : cost h b v ≤ B) :
    mass a (allocation p C h A B v)-p ≤ C*F R := by
  have ht := le_trans (best v hv) (mul_le_mul_of_nonneg_left consent hR.le)
  rw [value _ _ _ _ _ _ _ na]
  linarith only [mul_le_mul_of_nonneg_left
    (first_normalized A B R (cost h a v) (by linarith) hb ha hR ht) hc]

theorem second_deviation (p C h R A B : ℝ) (a b v : ι → ℝ)
    (nb : ∑ i, b i = 1) (hR : 0 < R) (hc : 0 ≤ C)
    (hb : 0 < B) (ha : B ≤ A) (hv : Legal v)
    (best : ∀ u, Legal u → cost h a u ≤ R*cost h b u)
    (consent : A ≤ cost h a v) :
    p-mass b (allocation p C h A B v) ≤ C*G R := by
  have hs : A/R ≤ cost h b v := (div_le_iff₀ hR).mpr (by linarith [best v hv])
  rw [value _ _ _ _ _ _ _ nb]
  linarith only [mul_le_mul_of_nonneg_left
    (second_normalized A B R (cost h b v) (by linarith) hb ha hR hs) hc]

#print axioms Odds.shares
#print axioms Odds.payoffs
#print axioms Odds.first_deviation
#print axioms Odds.second_deviation
end Odds

namespace Odds

theorem weighted_mix (a b c d h R : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : R*c ≤ a) (hbd : R*d ≤ b) (hh : 0 < h) (hr : 0 < R)
    (pos : 0 < a+b) (order : b*(c+h) ≤ a*(d-h)) :
    ∃ P Q : ℝ, 0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ Q ∧ Q ≤ 1 ∧
      (1-P)*a+Q*b = a+R*h ∧ P*a+(1-Q)*b=b-R*h ∧
      (1-P)*c+Q*d = c+h ∧ P*c+(1-Q)*d=d-h := by
  have hD : 0 < a*d-b*c := by nlinarith [mul_pos hh pos]
  refine ⟨h*(b-R*d)/(a*d-b*c),h*(a-R*c)/(a*d-b*c),
    div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hbd)) hD.le, ?_,
    div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hac)) hD.le, ?_, ?_, ?_, ?_, ?_⟩
  · apply (div_le_one hD).mpr
    nlinarith [mul_nonneg hh.le (mul_nonneg hr.le hd)]
  · apply (div_le_one hD).mpr
    nlinarith [mul_nonneg hh.le (mul_nonneg hr.le hc)]
  all_goals
    simp only [div_eq_mul_inv]
    linarith only [congrArg (fun t : ℝ => h*t) (mul_inv_cancel₀ hD.ne'),
      congrArg (fun t : ℝ => R*h*t) (mul_inv_cancel₀ hD.ne')]

theorem slope_bound (A B M : ℝ) (hb : 0 < B)
    (s : 2*(M/B)*M ≤ A+(M/B)^2*B) : M^2 ≤ A*B := by
  field_simp at s
  nlinarith

theorem weak_right_feasible (d z : ℝ) (hd : 0 < d) (hz : z < 1)
    (CS : (1-d)^2 ≤ (1-z)*d^2) :
    (1-z*d)^2 < (1-z)*d*(2+(1-z)*d) := by
  linarith [mul_pos (sub_pos.mpr hz) (sq_pos_of_pos hd)]

theorem switching_point (p : ℝ) :
    2*p*(2/3)*(2+2/3) ≥ 1 ↔ 9/32 ≤ p := by
  constructor <;> intro h <;> linarith

theorem ten_percent (d I : ℝ) (hi : 0 < I) (hu : I ≤ 8/7)
    (_hd : 0 ≤ d) (hd' : d ≤ 1) :
    (63/100)*(1+d) < 1+(1/10)*d^2/(I*(1-(3/4)*d)) := by
  have hp : 0 < 1-(3/4)*d := by linarith
  have lower : (7/80)*d^2 ≤ (1/10)*d^2/I := by
    apply (le_div_iff₀ hi).mpr
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg d)]
  rw [← div_div,← sub_lt_iff_lt_add']
  apply (lt_div_iff₀ hp).mpr
  linarith [sq_nonneg (d-363/448)]

#print axioms Odds.weighted_mix
#print axioms Odds.slope_bound
#print axioms Odds.weak_right_feasible
#print axioms Odds.switching_point
#print axioms Odds.ten_percent
end Odds
