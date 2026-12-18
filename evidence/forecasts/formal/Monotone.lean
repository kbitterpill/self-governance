import Market
noncomputable section
namespace Future.Model
variable (M : Model) {s w t y p : ℝ}

lemma premium_mono (hs : 0 ≤ s) (h : s ≤ w) :
    M.F s - M.G s ≤ M.F w - M.G w := by
  have hw := hs.trans h
  obtain ⟨i,I,Fs⟩ := M.future.get s hs
  obtain ⟨j,J,Gw⟩ := M.tempt.get w hw
  have ic := I.cash
  have iw : 0 ≤ w - M.q*i := by linarith
  rw [Fs,Gw]
  rcases le_total j i with ji|ij
  · have m := mul_le_mul_of_nonneg_left ji M.price.le
    have js : 0 ≤ s-M.q*j := by linarith
    have r := increment M.U.concave ic (show s-M.q*i ≤ s-M.q*j by linarith)
      (show 0 ≤ w-s by linarith)
    rw [show s-M.q*j+(w-s)=w-M.q*j by ring,
        show s-M.q*i+(w-s)=w-M.q*i by ring] at r
    linarith [M.future.offer hw I.save iw, M.tempt.offer hs J.save js]
  · have v : M.W i ≤ M.W j := by
      rcases ij.eq_or_lt with e|e
      · rw [e]
      have r := M.U.mono _ _ J.cash
        (sub_lt_sub_left (mul_lt_mul_of_pos_left e M.price) w)
      by_contra! bad
      linarith [J.opt i I.save iw, mul_le_mul_of_nonneg_left bad.le M.low]
    linarith [M.future.offer hw J.save J.cash, M.tempt.offer hs I.save ic,
      mul_nonneg (sub_nonneg.mpr M.lower) (sub_nonneg.mpr v)]

lemma rises (hs : 0 ≤ s) (h : s ≤ w) :
    M.U.u w - M.U.u s ≤ M.W w - M.W s := by
  have hw := hs.trans h
  obtain ⟨i,I,Fs⟩ := M.future.get s hs
  have ic := I.cash
  have iw : 0 ≤ w - M.q*i := by linarith
  have l := increment M.U.concave ic
    (show s-M.q*i ≤ s by linarith [mul_nonneg M.price.le I.save])
    (show 0 ≤ w-s by linarith)
  rw [show s+(w-s)=w by ring, show s-M.q*i+(w-s)=w-M.q*i by ring] at l
  rw [M.recur s hs,M.recur w hw]
  linarith [M.future.offer hw I.save iw,
    mul_le_mul_of_nonneg_left (M.premium_mono hs h) M.intensity]

lemma above (hw : 0 ≤ w) : M.U.u w ≤ M.W w := by
  simpa [M.zero,M.U.zero] using M.rises (le_refl 0) hw

lemma strong (hs : 0 ≤ s) (h : s < w) : M.W s < M.W w := by
  linarith [M.rises hs h.le,M.U.mono s w hs h]

lemma positive (hw : 0 ≤ w) : 0 ≤ M.W w := by
  have := M.U.inc (le_refl 0) hw
  rw [M.U.zero] at this
  exact this.trans (M.above hw)

lemma aboveF (hw : 0 ≤ w) : M.F w ≤ M.W w := by
  obtain ⟨i,I,G⟩ := M.tempt.get w hw
  have r : M.G w ≤ M.F w := by
    linarith [M.future.offer hw I.save I.cash,
      mul_le_mul_of_nonneg_right M.lower (M.positive I.save)]
  rw [M.recur w hw]
  exact le_add_of_nonneg_right (mul_nonneg M.intensity (sub_nonneg.mpr r))

/-- Spending more than the next balance bounds the effective discount
without requiring a marginal utility or a smooth continuation. -/
lemma discount (hq : M.q < 1) (h : Best M.U M.W M.q M.d (y+M.q*t) t)
    (hi : t < y) : M.d < M.q := by
  have ht := h.save
  have hy := ht.trans hi.le
  have o := h.opt y hy (by nlinarith [M.price, sub_pos.mpr hq])
  rw [add_sub_cancel_right,show y+M.q*t-M.q*y=M.q*t+(1-M.q)*y by ring] at o
  have j := M.U.mix t y M.q ht hi M.price hq
  have v := M.rises ht hi.le
  by_contra! l
  linarith [mul_le_mul_of_nonneg_left v M.pos.le,
    mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (M.U.mono t y ht hi).le)]

/-- Observation of two successive decisions. Future cash is given after the return. -/
structure Record (M : Model) (p x y t : ℝ) : Prop where
  p₀ : M.q ≤ p
  p₁ : p < 1
  x₀ : 0 ≤ x
  grew : x < y
  tail : t < y
  one : Best M.U M.W p M.d (x+p*(y+M.q*t)) (y+M.q*t)
  two : Best M.U M.W M.q M.d (y+M.q*t) t

end Future.Model
