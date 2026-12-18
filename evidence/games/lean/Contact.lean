import PureLottery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Geometry of the common upper envelope, with the linear part retained. -/
noncomputable section
namespace Bilateral
open PublicPath Finset

def gap (x : ℝ) := max (x-1/4) 0
def f (x : ℝ) := 2-x-gap x ^ 2
def slope (x : ℝ) := 1+2*gap x

theorem gap_lo (x : ℝ) (h : x≤1/4) : gap x=0 := max_eq_right (by linarith)
theorem gap_hi (x : ℝ) (h : 1/4≤x) : gap x=x-1/4 := max_eq_left (by linarith)
theorem affine (x : ℝ) (h : x≤1/4) : f x=2-x := by rw [f,gap_lo x h];ring
theorem bounds (x : ℝ) (h : x≤1) : 1 ≤ slope x ∧ slope x ≤ 5/2 := by
  have a : 0 ≤ gap x := le_max_right _ _
  have b : gap x ≤ 3/4 := max_le (by linarith) (by norm_num)
  unfold slope
  constructor <;> linarith

theorem tangent (a x : ℝ) : f x ≤ f a - slope a*(x-a) := by
  rcases le_total a (1/4:ℝ) with lo|hi
  · rw [affine a lo,slope,gap_lo a lo,f]
    nlinarith [sq_nonneg (gap x)]
  · have e : x-1/4 ≤ gap x := le_max_left _ _
    rw [f,f,slope,gap_hi a hi]
    nlinarith [sq_nonneg (gap x-(a-1/4)),mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ a-1/4)]

theorem unique_contact (a x : ℝ) (ha : 1/4<a)
    (eq : f x=f a-slope a*(x-a)) : x=a := by
  rcases le_total x (1/4:ℝ) with left|right
  · rw [affine x left,f,slope,gap_hi a ha.le] at eq
    nlinarith [sq_pos_of_pos (show 0<a-1/4 by linarith),
                 mul_nonpos_of_nonneg_of_nonpos (show 0≤a-1/4 by linarith)
                   (show x-1/4 ≤ 0 by linarith)]
  · rw [f,f,slope,gap_hi a ha.le,gap_hi x right] at eq
    by_contra ne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

theorem tail_contact (a x : ℝ) (ha : a≤1/4)
    (eq : f x=f a-slope a*(x-a)) : x≤1/4 := by
  by_contra! large
  rw [affine a ha,f,slope,gap_lo a ha,gap_hi x large.le] at eq
  nlinarith [sq_pos_of_pos (sub_pos.mpr large)]

theorem monotone_loss (x y : ℝ) (h : x≤y) (hy : x≤1) :
    f y ≤ f x-(y-x) := by
  have g := (bounds x hy).1
  linarith only [tangent x y,mul_le_mul_of_nonneg_right g (sub_nonneg.mpr h)]

theorem slope_bound (x y : ℝ) (h : x≤y) (hy : y≤1) :
    f x ≤ f y+5/2*(y-x) := by
  have g := (bounds y hy).2
  linarith only [tangent y x,mul_le_mul_of_nonneg_right g (sub_nonneg.mpr h)]

theorem shift {x a e b : ℝ} (ha : a≤1) (he : 0≤e) (hb : 0≤b)
    (order : b-e ≤ (x-a)/16) :
    f x/16 ≤ f a/16-b+5/2*e := by
  obtain ⟨p,q⟩ := bounds a ha
  linarith only [mul_le_mul_of_nonneg_left order (by linarith : 0≤slope a),
    mul_le_mul_of_nonneg_right q he,mul_le_mul_of_nonneg_right p hb,tangent a x]

variable {I : Type} [Fintype I]
theorem mean_line (P : Draw I) (x : I → ℝ) (E : ℝ) :
    P.mean (fun i => f (P.mean x)+E-slope (P.mean x)*(x i-P.mean x))=f (P.mean x)+E := by
  unfold Draw.mean
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc]
  simp only [mul_assoc]
  simp_rw [show ∀ i, P.w i*(slope (∑ i,P.w i*x i)*x i) =
      slope (∑ i,P.w i*x i)*(P.w i*x i) by intro i;ring]
  rw [← mul_sum,← sum_mul,← sum_mul,P.total]
  ring

theorem mean_bound (P : Draw I) (x y : I → ℝ) (E : ℝ)
    (h : ∀ i, 0<P.w i → y i≤f (x i)+E) : P.mean y≤f (P.mean x)+E := by
  rw [← mean_line P x E]
  unfold Draw.mean
  apply sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (P.nonneg i) with hz|hp
  · rw [← hz];simp
  · apply mul_le_mul_of_nonneg_left _ hp.le
    change y i ≤ f (P.mean x)+E-slope (P.mean x)*(x i-P.mean x)
    linarith only [h i hp,tangent (P.mean x) (x i)]

theorem mean_contact (P : Draw I) (x y : I → ℝ) (E : ℝ)
    (h : ∀ i, 0<P.w i → y i≤f (x i)+E)
    (eq : P.mean y=f (P.mean x)+E) (j : I) (hj : 0<P.w j) :
    y j=f (x j)+E ∧
    f (x j)=f (P.mean x)-slope (P.mean x)*(x j-P.mean x) := by
  let loss := fun i => y i+slope (P.mean x)*x i-slope (P.mean x)*P.mean x
  have bound (i : I) (hp : 0<P.w i) : loss i≤f (P.mean x)+E := by
    unfold loss
    linarith only [h i hp,tangent (P.mean x) (x i)]
  have lm : P.mean loss=f (P.mean x)+E := by
    have a := P.mean_linear y x 1 (slope (P.mean x)) (-slope (P.mean x)*P.mean x)
    simpa [loss,sub_eq_add_neg,eq] using a
  have L := P.on_top bound lm hj
  unfold loss at L
  constructor <;> linarith only [h j hj,tangent (P.mean x) (x j),L]
end Bilateral
