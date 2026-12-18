import BlockPricing

/-! The upper bound with indicator and test deviations, including possible
positive probability on a mismatched action. -/
noncomputable section
namespace Bilateral
open PublicPath

theorem isolate (a out v p : ℝ) (pay : a≤60) (bad : out≤ -9800)
    (pr : 0≤p) (full : p≤1)
    (upper : v≤p*a+(1-p)*out+64/16) (low : 0≤v) : 1/2<p := by
  linarith only [upper,low,mul_le_mul_of_nonneg_left pay pr,
    mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr full)]

theorem virtual_gain (v V p : ℝ) (v0 : 0≤v) (p0 : 0≤p) (p1 : p<1/2)
    (eq : (1-p)*V=v+10000*p) :
    10000*p≤V-v ∧ 0≤V := by
  have p2 : 0<1-p := by linarith
  have up : 0≤V := by
    by_contra! neg
    linarith only [eq,v0,p0,mul_neg_of_pos_of_neg p2 neg]
  exact ⟨by linarith [mul_nonneg p0 up],up⟩

theorem error_width (e p : ℝ) (h : (1-p)*e≤p)
    (e0 : 0≤e) (p1 : p≤1/2) : e ≤ 2*p := by nlinarith

theorem displacement (b u v e r q Δ : ℝ)
    (bs : 9/320≤b) (bl : b≤23/320)
    (test : r≤q+4*Δ) (d0 : 0≤Δ)
    (row : (u-v)/16=Δ-b*(r-q)-e/16) :
    (7/10*Δ+9/320*(q+4*Δ-r))-e/16 ≤ (u-v)/16 := by
  linarith only [mul_le_mul_of_nonneg_right bs (sub_nonneg.mpr test),
    mul_le_mul_of_nonneg_right bl d0,row,d0]

theorem row_cap (a B C u v e E η r q Δ b : ℝ)
    (bs : 9/320≤b) (bl : b≤23/320) (test : r≤q+4*Δ) (d0 : 0≤Δ)
    (row : (u-a)/16=Δ-b*(r-q)-e/16) (e0 : 0≤e)
    (el : e≤η) (a1 : a≤1) (child : v≤f u+E) (reference : B+f a/16=C) :
    B+v/16≤C+E/16-7/10*Δ-9/320*(q+4*Δ-r)+5/32*η := by
  have dis := displacement b u a e r q Δ bs bl test d0 row
  have eN : 0≤e/16 := by linarith
  have m : 0≤7/10*Δ+9/320*(q+4*Δ-r) := by linarith
  have s := shift a1 eN m dis
  linarith only [s,el,child,reference]

variable {A : Type} [Fintype A]

/-- Combine all supported row bounds with the other player's full bill,
including the virtual gross payoff. -/
theorem envelope (P T : Draw A) (G V : A → ℝ) (c X Y x E η μ q r : ℝ)
    (total : T.mean G=1/20)
    (cap : ∀ i, P.w i*G i ≤ quota c Y*T.w i*G i)
    (dx : x≤X) (Xb : X≤1) (ey : Y≤P.mean V+4*μ)
    (rows : ∀ i, 0<P.w i →
      V i≤proTwo x c+G i+(E/16-7/10*(X-x)-9/320*(q+4*(X-x)-r)+5/32*η)) :
    Y-f X≤E-87/10*(X-x)-9/20*(q+4*(X-x)-r)+5/2*η+64*μ := by
  have av : P.mean (fun i => V i+(-1)*G i) ≤
      proTwo x c+(E/16-7/10*(X-x)-9/320*(q+4*(X-x)-r)+5/32*η) := by
    apply P.mean_upper
    intro i hi
    linarith only [rows i hi]
  have meq : P.mean (fun i => V i+(-1)*G i)=P.mean V-P.mean G := by
    simpa [sub_eq_add_neg] using (P.mean_linear V G 1 (-1) 0)
  have account := bill P T G c x Y total cap
  linarith only [ey,av,meq,account,slope_bound x X dx Xb]

/-- The coefficient on gross losses dominates all possible continuation gains. -/
theorem clean (x y X Y E a g η μ Δ S : ℝ)
    (xv : 10000*g≤X-x) (yv : 10000*a≤Y-y)
    (a0 : 0≤a) (g0 : 0≤g) (x1 : x≤1)
    (ee : η≤2*g) (e2 : μ≤2*a) (dl : 0≤Δ) (sl : 0≤S)
    (bound : Y-f X ≤ E-87/10*Δ-9/20*S+5/2*η+64*μ)
    (max : E≤y-f x) :
    a=0 ∧ g=0 ∧ Δ=0 ∧ S=0 ∧ y-f x=E := by
  have mn := monotone_loss x X (by linarith) x1
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem gate (X Y a g Δ S : ℝ) (a0 : 0≤a) (g0 : 0≤g)
    (x : 13/20+200*g≤X) (y : f (13/20)+200*a≤Y)
    (d0 : 0≤Δ) (s0 : 0≤S)
    (bound : Y-f X ≤ 0-87/10*Δ-9/20*S+5/2*g+64*a) :
    X=13/20 ∧ Y=f (13/20) ∧ a=0 ∧ g=0 ∧ Δ=0 ∧ S=0 := by
  have mn := monotone_loss (13/20) X (by linarith) (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Bilateral
