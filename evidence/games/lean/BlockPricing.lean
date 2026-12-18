import Contact

/-! Current contributions include (1-d). The fixed d used here is 1/16.
The reference point c need not be exactly the domain midpoint. -/
noncomputable section
namespace Bilateral
open PublicPath Finset

def quota (c y : ℝ) := 1/2+ (15/16 : ℝ)*20*(y-f c)
def target (b r0 x c : ℝ) := b+r0*(x-c)
def proOne (b s c r : ℝ) := c-b/16+(1-s/16)/20*(r-1/2)
def proTwo (x c : ℝ) := (15/16)*f c-1/40+f x/16
def col (c x : ℝ) := 1/2+20*(x-c)

theorem row_identity (b s x c : ℝ) :
    proOne b s c (col c x)+target b s x c/16=x := by
  unfold proOne target col;ring

theorem quota_identity (c x y : ℝ) :
    proTwo x c+quota c y*(1/20)=f x/16+15/16*y := by
  unfold proTwo quota;ring

theorem affordable (c x : ℝ) (cx : |x-c|≤1/400) (c1 : c≤1) (x1 : x≤1) :
    0<quota c (f x) ∧ quota c (f x)<1 ∧ 0<col c x ∧ col c x<1 := by
  have b : |f x-f c|≤(5/2)*(1/400) := by
    rw [abs_le] at *
    rcases le_total x c with l|r
    · constructor <;> linarith [slope_bound x c l c1,monotone_loss x c l x1]
    · constructor <;> linarith [slope_bound c x r x1,monotone_loss c x r c1]
  unfold quota col
  rw [abs_le] at cx b
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem width (s : ℝ) (u : |s|≤7) :
    0<(1-s/16)/20 ∧ (1-s/16)/20 ≤ 23/320 ∧
    (7/10:ℝ) ≤ 1-4*((1-s/16)/20) := by
  rw [abs_le] at u
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem positive_increment (a x c y : ℝ)
    (h : |f x-f c|≤(5/2)*(1/400)) (q : |f y-f a|≤(5/2)*(7/400)) :
    0 < 1/20+((f y-f a)-(f x-f c))/16 := by
  rw [abs_le] at h q;linarith

/-- The curvature correction at the two sides of a linear/quadratic piece. -/
theorem Taylor (a x : ℝ) (ha : (1/4:ℝ)≤a) (hx : (1/4:ℝ)≤x) :
    f x-f a= -slope a*(x-a)-(x-a)^2 := by
  rw [f,f,slope,gap_hi a ha,gap_hi x hx];ring

theorem linear_tail (a x : ℝ) (ha : a≤1/4) (hx : x≤1/4) :
    f x-f a= -(x-a) := by
  rw [affine a ha,affine x hx];ring

variable {A : Type} [Fintype A]

/-- Mean first- and second-order coefficients give the whole quadratic. -/
theorem mean_shape (T : Draw A) (C S J : A → ℝ) (x c : ℝ)
    (linear : T.mean S=slope c) (quad : T.mean J=1)
    (eq : ∀ i, C i= -(x-c)*S i-(x-c)^2*J i)
    (hc : 1/4≤c) (hx : 1/4≤x) :
    T.mean C=f x-f c := by
  have ident : C = fun i => -(x-c)*S i+ (-(x-c)^2)*J i+0 :=
      funext fun i => by rw [eq]; ring
  rw [ident,Draw.mean_linear,linear,quad,Taylor c x hc hx];ring

/-- Use a dummy weight at row zero. Its gap G is zero, so its probability
is not capped. Other gaps are strictly positive. -/
theorem target_bill (T : Draw A) (G C : A → ℝ) (x c : ℝ)
    (eq : ∀ i, 0<T.w i → G i=1/20+(C i-(f x-f c))/16)
    (balance : T.mean C=f x-f c) :
    T.mean G=1/20 := by
  have step : T.mean G=T.mean (fun i => (1/16)*C i+0*C i+(1/20-(f x-f c)/16)) := by
    unfold Draw.mean
    apply sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (T.nonneg i) with z|p
    · rw [← z];simp
    · rw [eq i p];ring
  rw [step,Draw.mean_linear,balance];ring

theorem bill (P T : Draw A) (G : A → ℝ) (c x y : ℝ)
    (total : T.mean G=1/20)
    (cap : ∀ i, P.w i*G i ≤ quota c y*T.w i*G i) :
    proTwo x c+P.mean G ≤ f x/16+15/16*y := by
  rw [← quota_identity]
  apply add_le_add_right
  rw [← total]
  unfold Draw.mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact cap i

theorem exhaust (P T : Draw A) (G : A → ℝ) (c x y : ℝ)
    (total : T.mean G=1/20)
    (cap : ∀ i, P.w i*G i ≤ quota c y*T.w i*G i)
    (eq : proTwo x c+P.mean G = f x/16+15/16*y) (i : A) (pos : 0<G i) :
    P.w i=quota c y*T.w i := by
  rw [← quota_identity,← total] at eq
  have e : ∑ j, P.w j*G j=∑ j, quota c y*T.w j*G j := by
    have h := add_left_cancel eq
    unfold Draw.mean at h
    rw [h,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  apply mul_right_cancel₀ pos.ne'
  by_contra ne
  have lt := lt_of_le_of_ne (cap i) ne
  exact (ne_of_lt (sum_lt_sum (fun j _ => cap j) ⟨i,mem_univ i,lt⟩)) e

end Bilateral
