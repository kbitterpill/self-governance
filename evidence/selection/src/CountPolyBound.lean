import CountPoly

/-!
# The primitive at one strictly exceeds the required step ratio
-/
open Real Set
noncomputable section
namespace SelectionCounts

private theorem scaled_prim {k r A X : ℝ} (ha : 1 < A) (hx : 0 < X)
    (he : (r-1/3)*X=k+2/3) (hh : A=k+r+4/3) :
    6*A^2*(prim k r A X 1-A/(A-1/3)) =
      2/3+X-X^2/3-k/(2*(A-1))+2*r*X^3/(4*A+3*X)-2*A/(3*(A-1/3)) := by
  have hp : 0 < A := by linarith
  have h1 : 0 < A-1 := by linarith
  have h2 : 0 < A-1/3 := by linarith
  have hpos : 0 < A*3-1 := by linarith
  have hpos2 : 0 < 3*A-1 := by linarith
  have h3 : X*A-k-r*X^2 = 2/3+X-X^2/3 := by
    linear_combination X * hh + (1-X) * he
  have hh' : r*X-k=2/3+X/3 := by linarith
  unfold prim c1 c2 c3
  rw [hh']
  calc
    _ = X*A-k-r*X^2-k/(2*(A-1))+2*r*X^3/(4*A+3*X)-2*A/(3*(A-1/3)) := by
      field_simp
      ring
    _ = _ := by rw [h3]

private theorem simple_poly {A X : ℝ} (ha : 1 < A) (hx : 0 < X)
    (hb : 1 ≤ X*(A-1/3)) :
    0 < 2/3+X-X^2/3-X/(2*(1+X))+X^3/(3*(1+X))-2*A/(3*(A-1/3)) := by
  have hp : 0 < A-1/3 := by linarith
  have hpos : 0 < A*3-1 := by linarith
  have hpos2 : 0 < 3*A-1 := by linarith
  have he : 2/(9*(A-1/3)) < X/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hb]
  calc
    _ < X/2 - 2/(9*(A-1/3)) := sub_pos.mpr he
    _ ≤ X/2 - 2/(9*(A-1/3)) + X^2/(6*(1+X)) := le_add_of_nonneg_right (by positivity)
    _ = _ := by field_simp; ring

theorem prim_bound {k r A X : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (he : (r-1/3)*X=k+2/3) (hh : A=k+r+4/3) :
    A/(A-1/3) < prim k r A X 1 := by
  have ha : 1 < A := by linarith
  have hx : 0 < X := by
    apply pos_of_mul_pos_right (show 0 < (r-1/3)*X by linarith) (by linarith)
  have htop : X ≤ 3*k/2+1 := by nlinarith
  have hden : 4*A+3*X ≤ 6*r*(1+X) := by linarith
  have hv : 1 ≤ X*(A-1/3) := by
    have h : r-1/3 ≤ A-1/3 := by linarith
    linarith [mul_le_mul_of_nonneg_right h hx.le]
  have hk' : k/(2*(A-1)) < X/(2*(1+X)) := by
    have hp : 0 < A-1 := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [hh]
    linarith only [he,hx]
  have hr' : X^3/(3*(1+X)) ≤ 2*r*X^3/(4*A+3*X) := by
    have hp : 0 < A := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination X^3 * hden
  have hscaled : 0 < 6*A^2*(prim k r A X 1-A/(A-1/3)) := by
    rw [scaled_prim ha hx he hh]
    linarith only [simple_poly ha hx hv,hk',hr']
  exact sub_pos.mp (pos_of_mul_pos_right hscaled (by positivity))

end SelectionCounts
