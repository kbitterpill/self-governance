import Right

noncomputable section
namespace Future.Model
variable {M : Model} {p x y t s h b : ℝ}

/-- The second purchase gives a larger bound at some records. The
comparison with a cash payment holds x and next wealth z fixed.
h is a hypothetical reduction in the next balance. -/
theorem Record.payment (D : M.Record p x y t)
    (hn : 0 ≤ h) (hy : x+p*h ≤ y) (ht : t+h ≤ y+M.q*t)
    (nonneg : 0 ≤ x+b)
    (take : M.U.u x + M.d*M.W (y+M.q*t) ≤ M.U.u (x+b)+M.d*M.U.u (y+M.q*t)) :
    (p-M.q)*h ≤ b := by
  let z := y+M.q*t
  let s := z-h
  have V := D.one
  have hp := D.p₀
  have hq := M.price
  have p0 := hq.trans_le hp
  have xt := D.two.save
  have g := D.x₀
  have zt : t+h ≤ z := ht
  have ts : t ≤ s := by dsimp [s]; linarith
  have eq1 : x+p*(y+M.q*t)-p*s=x+p*h := by dsimp [s,z]; ring
  have U := V.opt s (xt.trans ts) (by rw [eq1]; linarith [mul_nonneg p0.le hn])
  rw [eq1,add_sub_cancel_right] at U
  have eq2 : y+M.q*t-M.q*(t+h)=y-M.q*h := by ring
  have dq : x+(p-M.q)*h ≤ y-M.q*h := by linarith
  have lg := add_nonneg g (mul_nonneg (sub_nonneg.mpr hp) hn)
  have Q := D.two.opt (t+h) (add_nonneg xt hn) (by rw [eq2]; exact lg.trans dq)
  rw [eq2,add_sub_cancel_right] at Q
  have R := increment M.U.concave lg dq (mul_nonneg hq.le hn)
  rw [show y-M.q*h+M.q*h=y by ring,show x+(p-M.q)*h+M.q*h=x+p*h by ring] at R
  have G := increment M.U.concave xt ts hn
  rw [show s+h=y+M.q*t by dsimp [s,z]; ring] at G
  by_contra! bad
  have c := M.U.mono _ _ nonneg (show x+b<x+(p-M.q)*h by linarith)
  have bound : M.U.u (y+M.q*t) - M.W s ≤ M.W (t+h) - M.W t := by
    linarith [M.above (xt.trans ts), M.rises xt (le_add_of_nonneg_right hn)]
  linarith [mul_le_mul_of_nonneg_left bound M.pos.le]

/-- Exact price and quantity example. Temporary return 1.02, then 1.04. -/
theorem example_record (M : Model)
    (q : M.q = 25/26) (D : M.Record (50/51) 104 153 (26/25))
    (B : ∃ K, ∀ w, 0 ≤ w → M.W w ≤ K) :
    (M.d < M.e ∧ M.e < M.e + M.g*(M.e-M.l)) ∧
    (∀ T, Best M.U M.W M.q M.e 154 T → 325/19 < T) ∧
    (∀ u v, u+(50/51)*v = 104+(50/51)*154 →
      Best M.U M.U.u (50/51) M.d (104+(50/51)*154) v → 153 ≤ u) ∧
    (∀ f, 0 ≤ 104+f → M.U.u 104 + M.d*M.W 154 ≤
       M.U.u (104+f)+M.d*M.U.u 154 → 49/52 ≤ f) := by
  have z : (153:ℝ)+M.q*(26/25) = 154 := by rw [q]; norm_num
  refine ⟨D.partial (by rw [q]; norm_num) B,?_,?_,?_⟩
  · intro T H
    rw [← z] at H
    have u := D.gap H
    rw [q] at u
    linarith
  · intro u v m H
    rw [← z] at H m
    have h := D.replan m H
    rw [z] at m
    rcases h with k|k
    · exact k
    · linarith
  · intro f hf H
    rw [← z] at H
    have k := D.payment (h := 2499/50) (by norm_num) (by norm_num)
      (by rw [z]; norm_num) hf H
    rw [q] at k
    linarith

#print axioms Future.Model.Record.gap
#print axioms Future.Model.Record.mistake
#print axioms Future.Model.Record.partial
#print axioms Future.Model.Record.replan
#print axioms Future.Model.Record.premium
#print axioms Future.Model.cash
#print axioms Future.Model.Record.payment
#print axioms Future.Model.Record.menus
#print axioms Future.Model.example_record

end Future.Model
