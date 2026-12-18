import Guard

/-! If the maximum excess were positive, equality must propagate from the
curved region to the affine region, then to a zero-coordinate instruction.
The last case contradicts the lower endpoint restriction on labels. -/
noncomputable section
namespace Bilateral
open PublicPath Finset

variable {I : Type} [Fintype I]

theorem row_losses (P : Draw I) (g v : I → ℝ) (y a : ℝ)
    (H : ∀ i, 0<P.w i → v i≤a+g i)
    (eq : y=P.mean v) (equal : a+P.mean g ≤ y)
    (j : I) (hj : 0<P.w j) :
    v j=a+g j := by
  let cost := fun i => v i-g i
  have bound (i : I) (hi : 0<P.w i) : cost i≤a := by
    unfold cost
    linarith only [H i hi]
  have me : P.mean cost=P.mean v-P.mean g := by
    simpa [cost,sub_eq_add_neg] using (P.mean_linear v g 1 (-1) 0)
  have le := P.mean_upper bound
  have top : P.mean cost=a := by linarith
  have c := P.on_top bound top hj
  unfold cost at c
  linarith

theorem cap_for_positive (p b g D θ s : ℝ) (D0 : 0<D)
    (bnd : b+D*(p/θ-s)≤g) (pos : 0<θ) :
    p≤θ*(s+(g-b)/D) := by
  apply (div_le_iff₀' pos).mp
  rw [← sub_le_iff_le_add', le_div_iff₀ D0]
  nlinarith

theorem mean_tail (P : Draw I) (x y : I → ℝ) (E : ℝ)
    (h : ∀ i, 0<P.w i → y i≤f (x i)+E)
    (eq : P.mean y=f (P.mean x)+E) (low : P.mean x≤1/4) :
    ∃ j, 0<P.w j ∧ x j≤1/4 ∧ y j=f (x j)+E := by
  obtain ⟨j,hj⟩ := P.exists_positive
  obtain ⟨hy,hx⟩ := mean_contact P x y E h eq j hj
  exact ⟨j,hj,tail_contact _ _ low hx,hy⟩

theorem mean_curve (P : Draw I) (x y : I → ℝ) (E : ℝ)
    (h : ∀ i, 0<P.w i → y i≤f (x i)+E)
    (eq : P.mean y=f (P.mean x)+E) (hi : 1/4<P.mean x)
    (j : I) (hj : 0<P.w j) :
    x j=P.mean x ∧ y j=f (x j)+E := by
  obtain ⟨hy,hx⟩ := mean_contact P x y E h eq j hj
  exact ⟨unique_contact _ _ hi hx,hy⟩

theorem mean_zero (P : Draw I) (x y : I → ℝ) (E : ℝ)
    (h : ∀ i, 0<P.w i → y i≤f (x i)+E)
    (h0 : ∀ i, 0<P.w i → 0≤x i)
    (eq : P.mean y=f (P.mean x)+E) (z : P.mean x=0) :
    ∃ j, 0<P.w j ∧ x j=0 ∧ y j=f (x j)+E := by
  obtain ⟨j,hj⟩ := P.exists_positive
  obtain ⟨hy,_⟩ := mean_contact P x y E h eq j hj
  exact ⟨j,hj,P.on_bottom h0 z hj,hy⟩

theorem unbroken (support : ℝ → ℝ → Prop) (E : ℝ) (e0 : 0≤E)
    (top : 0<E → ∃ x, support x (f x+E))
    (domain : 0<E → ∀ x, support x (f x+E) → 0<x)
    (high : 0<E → ∀ x, support x (f x+E) → 1/4<x →
        ∃ t, t≤1/4 ∧ support t (f t+E))
    (low : 0<E → ∀ t, support t (f t+E) → t≤1/4 →
        support 0 (f 0+E)) : E=0 := by
  by_contra ne
  have pos := lt_of_le_of_ne e0 (Ne.symm ne)
  obtain ⟨x,hx⟩ := top pos
  have tail : ∃ t, t≤1/4 ∧ support t (f t+E) := by
    rcases le_or_gt x (1/4:ℝ) with l|r
    · exact ⟨x,l,hx⟩
    · exact high pos x hx r
  obtain ⟨t,ht,ht'⟩ := tail
  exact (lt_irrefl (0:ℝ)) (domain pos _ (low pos t ht' ht))

theorem exact_oracle (x y gateX E : ℝ)
    (hx : gateX≤x) (hy : f gateX≤y)
    (h : y≤f x+E) (g : gateX≤1) (e : E=0) :
    x=gateX ∧ y=f gateX := by
  have := monotone_loss _ _ hx g
  constructor <;> linarith

end Bilateral
