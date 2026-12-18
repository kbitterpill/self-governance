import Bound
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Future.Model
variable (M : Model) {p x y t : ℝ}

/-- An exponential forecast corresponds to the usual concave planning
value. Boundedness is used only for this implication. -/
lemma exponential (B : ∃ K, ∀ w, 0 ≤ w → M.W w ≤ K)
    (exp : M.e = M.e + M.g*(M.e-M.l)) : Concave M.W := by
  have fg : ∀ w, 0 ≤ w → M.W w = M.F w := by
    intro w hw
    have eq := M.recur w hw
    rcases mul_eq_zero.mp (show M.g*(M.e-M.l) = 0 by linarith) with e|e
    · simpa [e] using eq
    obtain ⟨i,I,Fi⟩ := M.future.get w hw
    obtain ⟨j,J,Gj⟩ := M.tempt.get w hw
    have el := sub_eq_zero.mp e
    rw [el] at I Fi
    have E : M.F w = M.G w := by
      linarith [I.opt j J.save J.cash,J.opt i I.save I.cash]
    simpa [E] using eq
  let A : Set ℝ := {v | ∃ x y a : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ a ∧ a ≤ 1 ∧
      v = a*M.W x+(1-a)*M.W y - M.W (a*x+(1-a)*y)}
  obtain ⟨K,hK⟩ := B
  have ab : BddAbove A := by
    refine ⟨K,?_⟩
    rintro v ⟨i,j,a,hi,hj,ha,ha',rfl⟩
    have h := sub_nonneg.mpr ha'
    linarith [mul_le_mul_of_nonneg_left (hK i hi) ha,
      mul_le_mul_of_nonneg_left (hK j hj) h,
      M.positive (add_nonneg (mul_nonneg ha hi) (mul_nonneg h hj))]
  have an : A.Nonempty := by
    exact ⟨_,0,0,0,le_rfl,le_rfl,le_rfl,zero_le_one,rfl⟩
  have eq : sSup A ≤ M.e * sSup A := by
    apply csSup_le an
    rintro v ⟨i,j,a,hi,hj,ha,ha',rfl⟩
    have h := sub_nonneg.mpr ha'
    obtain ⟨r,I,Fi⟩ := M.future.get i hi
    obtain ⟨s,J,Fj⟩ := M.future.get j hj
    have zi := I.save
    have zj := J.save
    have step := le_csSup ab (show a*M.W r+(1-a)*M.W s-M.W (a*r+(1-a)*s) ∈ A
      from ⟨r,s,a,zi,zj,ha,ha',rfl⟩)
    have hx := add_nonneg (mul_nonneg ha hi) (mul_nonneg h hj)
    have hz := add_nonneg (mul_nonneg ha zi) (mul_nonneg h zj)
    have hc := add_nonneg (mul_nonneg ha I.cash) (mul_nonneg h J.cash)
    rw [show a*(i-M.q*r)+(1-a)*(j-M.q*s) = a*i+(1-a)*j-M.q*(a*r+(1-a)*s)
      by ring] at hc
    have c := M.U.concave _ _ a I.cash J.cash ha ha'
    rw [show a*(i-M.q*r)+(1-a)*(j-M.q*s) = a*i+(1-a)*j-M.q*(a*r+(1-a)*s)
      by ring] at c
    rw [fg i hi,fg j hj,fg _ hx,Fi,Fj]
    linarith [M.future.offer hx hz hc,mul_le_mul_of_nonneg_left step M.ep.le]
  have small : sSup A ≤ 0 := by
    by_contra! big
    linarith [mul_lt_mul_of_pos_right M.el big]
  intro i j a hi hj ha ha'
  exact sub_nonpos.mp (le_trans (le_csSup ab
    (show a*M.W i+(1-a)*M.W j-M.W (a*i+(1-a)*j) ∈ A
      from ⟨i,j,a,hi,hj,ha,ha',rfl⟩)) small)

variable {M}

/-- A rise in spending with falling balances requires the precise
increment of the first continuation to beat the second. -/
lemma switch {V : ℝ → ℝ} {z : ℝ}
    (price : M.q ≤ p) (narrow : p < 1) (low : 0 ≤ x) (hgap : x < y)
    (zt : t < z)
    (one : Best M.U V p M.d (x+p*z) z)
    (two : Best M.U M.W M.q M.d (y+M.q*t) t) :
    ∃ h, 0 < h ∧ t+h ≤ z-h ∧ M.W (t+h)-M.W t < V z-V (z-h) := by
  have ht := two.save
  have q := M.price
  have p0 := q.trans_le price
  let h := min (y-x) (z-t)/2
  have hp : 0 < h := half_pos (lt_min (sub_pos.mpr hgap) (sub_pos.mpr zt))
  have hy : 2*h ≤ y-x := by dsimp [h]; linarith [min_le_left (y-x) (z-t)]
  have hz : 2*h ≤ z-t := by dsimp [h]; linarith [min_le_right (y-x) (z-t)]
  have qh := mul_pos q hp
  have ph := mul_pos p0 hp
  have sep : x+M.q*h < y-M.q*h := by
    linarith [mul_lt_mul_of_pos_right (price.trans_lt narrow) hp]
  have cc : 0 ≤ y-M.q*h := by linarith
  have eq1 : x+p*z-p*(z-h)=x+p*h := by ring
  have r := one.opt (z-h) (by linarith) (by rw [eq1]; linarith)
  rw [add_sub_cancel_right,eq1] at r
  have eq2 : y+M.q*t-M.q*(t+h)=y-M.q*h := by ring
  have b := two.opt (t+h) (by linarith) (by rw [eq2]; exact cc)
  rw [add_sub_cancel_right,eq2] at b
  refine ⟨h,hp,by linarith,?_⟩
  by_contra! v
  have w : 0 < M.q*h/(y-x) := div_pos qh (sub_pos.mpr hgap)
  have w1 : M.q*h/(y-x) < 1 := (div_lt_iff₀ (sub_pos.mpr hgap)).2 (by linarith)
  have eq3 : M.q*h/(y-x)*x+(1-M.q*h/(y-x))*y = y-M.q*h := by
    have den := sub_pos.mpr hgap
    field_simp; ring
  have eq4 : (1-M.q*h/(y-x))*x+(1-(1-M.q*h/(y-x)))*y = x+M.q*h := by
    have den := sub_pos.mpr hgap
    field_simp; ring
  have c := M.U.mix x y _ low hgap w w1
  have c' := M.U.mix x y (1-M.q*h/(y-x)) low hgap (by linarith) (by linarith)
  rw [eq3] at c
  rw [eq4] at c'
  have u := M.U.inc (x := x+M.q*h) (y := x+p*h) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right price hp.le])
  linarith [mul_le_mul_of_nonneg_left v M.pos.le]

/-- Two ordinary optimal choices force a nonconcave continuation. -/
theorem Record.bend (D : M.Record p x y t) : ¬ Concave M.W := by
  intro conc
  have ht := D.two.save
  have zt : t < y+M.q*t := by linarith [D.tail,mul_nonneg M.price.le ht]
  obtain ⟨h,hp,hz,V⟩ := switch D.p₀ D.p₁ D.x₀ D.grew zt D.one D.two
  have v := increment conc ht (show t ≤ y+M.q*t-h by linarith) hp.le
  rw [sub_add_cancel] at v
  linarith

/-- If the future right to save is removed, an optimum must spend at
least y today or carry at most the old residual into the next date. -/
lemma Record.replan (D : M.Record p x y t) {u v : ℝ}
    (cash : u+p*v = x+p*(y+M.q*t))
    (one : Best M.U M.U.u p M.d (x+p*(y+M.q*t)) v) : y ≤ u ∨ v ≤ t := by
  rw [← cash] at one
  have hu := one.cash
  rw [add_sub_cancel_right] at hu
  by_contra! h
  have ht := D.two.save
  obtain ⟨a,ap,az,V⟩ := switch D.p₀ D.p₁ hu h.1 h.2 one D.two
  have b := increment M.U.concave ht (show t ≤ v-a by linarith) ap.le
  rw [sub_add_cancel] at b
  linarith [M.rises ht (show t ≤ t+a by linarith)]

theorem Record.partial (D : M.Record p x y t)
    (signal : (1-M.q)*M.q*t ≤ (p-M.q)*(y-x))
    (B : ∃ K, ∀ w, 0 ≤ w → M.W w ≤ K) :
    M.d < M.e ∧ M.e < M.e+M.g*(M.e-M.l) := by
  refine ⟨D.strict signal, ?_⟩
  have g := mul_nonneg M.intensity (sub_nonneg.mpr M.lower)
  rcases (le_add_of_nonneg_right g (a := M.e)).eq_or_lt with k|k
  · exact False.elim (D.bend (M.exponential B k))
  · exact k

end Future.Model
