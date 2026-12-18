import CountsBase

/-!
# Elementary one-sided logarithm bounds

Both remainders are certified directly by differentiation. These
rational comparisons avoid invoking an integral form of Jensen.
-/
open Real Set
noncomputable section
namespace SelectionCounts

theorem mvt {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    ∃ x ∈ Ioo a b, f b - f a = (b-a)*g x := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨x,hx,by rw [mul_comm,← (eq_div_iff (sub_pos.mpr hab).ne').mp he]⟩

private def lm (x : ℝ) :=
  log (1-x) + x + x^2/2 + x^3/(3*(1-x))

private def lp (x : ℝ) :=
  log (1+x) - x + x^2/2 - 4*x^3/(3*(4+3*x))

private theorem lm_deriv {x : ℝ} (hx : x < 1) :
    HasDerivAt lm (x^3 / (3*(1-x)^2)) x := by
  have hu := sub_pos.mpr hx
  have h := hasDerivAt_id' x
  have hs := h.const_sub 1
  have ha := ((hs.log hu.ne').fun_add h).fun_add ((h.fun_pow 2).div_const 2)
  have hb := (h.fun_pow 3).div (hs.const_mul 3) (by dsimp; positivity)
  convert ha.fun_add hb using 1 <;> try rfl
  norm_num
  field_simp
  ring

private theorem lp_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt lp (x^4 / ((1+x)*(4+3*x)^2)) x := by
  have h := hasDerivAt_id' x
  have hs := h.const_add 1
  have ha := ((hs.log (by dsimp; positivity)).fun_sub h).fun_add ((h.fun_pow 2).div_const 2)
  have hb := ((h.fun_pow 3).const_mul 4).div (((h.const_mul 3).const_add 4).const_mul 3)
    (by dsimp; positivity)
  convert ha.fun_sub hb using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem log_minus {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    -x-x^2/2-x^3/(3*(1-x)) ≤ log (1-x) := by
  rcases hx.eq_or_lt with h | h
  · subst x; norm_num
  obtain ⟨z,hz,he⟩ := mvt (f := lm) (g := fun t => t^3/(3*(1-t)^2))
    h (fun t ht => lm_deriv (ht.2.trans_lt h1))
  have hz0 := hz.1
  have hz1 := sub_pos.mpr (hz.2.trans h1)
  have hn : 0 ≤ (x-0)*(z^3/(3*(1-z)^2)) := by rw [sub_zero]; positivity
  norm_num [lm] at he
  rw [sub_zero] at hn
  linarith only [he,hn]

theorem log_plus {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2 + 4*x^3/(3*(4+3*x)) ≤ log (1+x) := by
  rcases hx.eq_or_lt with h | h
  · subst x; norm_num
  obtain ⟨z,hz,he⟩ := mvt (f := lp) (g := fun t => t^4/((1+t)*(4+3*t)^2))
    h (fun t ht => lp_deriv ht.1)
  have hz0 := hz.1
  have hn : 0 ≤ x*(z^4/((1+z)*(4+3*z)^2)) := by positivity
  norm_num [lp] at he
  linarith only [he,hn]

end SelectionCounts
