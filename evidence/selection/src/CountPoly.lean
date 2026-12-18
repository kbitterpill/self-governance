import CountLog

/-!
# A polynomial minorant for the upper endpoint

Work directly with a primitive on the unit interval. The weaker
exp t ≥ 1+t already suffices at 2/3, so no logarithm of the target
ratio is required.
-/
open Real Set
noncomputable section
namespace SelectionCounts

def c1 (k r A X : ℝ) := (r*X-k)/A
def c2 (k r A X : ℝ) := -(k+r*X^2)/(2*A^2)
def c3 (k r A X : ℝ) := (-k/(A-1)+4*r*X^3/(4*A+3*X))/(3*A^2)

def poly (k r A X t : ℝ) :=
  1+c1 k r A X*t+c2 k r A X*t^2+c3 k r A X*t^3

def prim (k r A X t : ℝ) :=
  t+c1 k r A X/2*t^2+c2 k r A X/3*t^3+c3 k r A X/4*t^4

theorem prim_deriv (k r A X t : ℝ) :
    HasDerivAt (prim k r A X) (poly k r A X t) t := by
  have h := hasDerivAt_id' t
  have h1 := (h.fun_pow 2).const_mul (c1 k r A X/2)
  have h2 := (h.fun_pow 3).const_mul (c2 k r A X/3)
  have h3 := (h.fun_pow 4).const_mul (c3 k r A X/4)
  convert ((h.fun_add h1).fun_add h2).fun_add h3 using 1 <;> try rfl
  norm_num [poly]
  ring

private theorem log_left {A t : ℝ} (ha : 1 < A) (ht : t ∈ Icc (0:ℝ) 1) :
    -t/A-t^2/(2*A^2)-t^3/(3*A^2*(A-1)) ≤ log (1-t/A) := by
  have hp : 0 < A := by linarith
  have h0 := ht.1
  have h1 := ht.2
  have htA : t/A < 1 := (div_lt_one hp).mpr (h1.trans_lt ha)
  refine le_trans ?_ (log_minus (by positivity) htA)
  have he : (t/A)^3/(3*(1-t/A)) = t^3/(3*A^2*(A-t)) := by
    rw [show 1-t/A=(A-t)/A by field_simp]
    have h := sub_pos.mpr (h1.trans_lt ha)
    field_simp
  rw [he]
  have hk : 0 < A-1 := by linarith
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ t^3)
    (by positivity : 0 < 3*A^2*(A-1))
    (show 3*A^2*(A-1) ≤ 3*A^2*(A-t) from mul_le_mul_of_nonneg_left
      (by linarith) (by positivity))
  linear_combination hb

private theorem log_right {A X t : ℝ} (ha : 1 < A) (hx : 0 < X)
    (ht : t ∈ Icc (0:ℝ) 1) :
    t*X/A-t^2*X^2/(2*A^2)+4*t^3*X^3/(3*A^2*(4*A+3*X)) ≤ log (1+t*X/A) := by
  have hp : 0 < A := by linarith
  have h0 := ht.1
  have h1 := ht.2
  refine le_trans ?_ (log_plus (by positivity : 0 ≤ t*X/A))
  have he : 4*(t*X/A)^3/(3*(4+3*(t*X/A))) = 4*t^3*X^3/(3*A^2*(4*A+3*t*X)) := by
    rw [show 4+3*(t*X/A)=(4*A+3*t*X)/A by field_simp]
    field_simp
  rw [he]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*t^3*X^3)
    (by positivity : 0 < 3*A^2*(4*A+3*t*X))
    (show 3*A^2*(4*A+3*t*X) ≤ 3*A^2*(4*A+3*X) from mul_le_mul_of_nonneg_left
      (by nlinarith) (by positivity))
  linear_combination hb

theorem poly_minor (k r : ℕ) {A X t : ℝ} (ha : 1 < A) (hx : 0 < X)
    (ht : t ∈ Icc (0:ℝ) 1) :
    poly k r A X t ≤ (1-t/A)^k*(1+t*X/A)^r := by
  have hp : 0 < A := by linarith
  have h0 := ht.1
  have h1 := ht.2
  have hm : 0 < 1-t/A := sub_pos.mpr ((div_lt_one hp).mpr (h1.trans_lt ha))
  have hn : 0 < 1+t*X/A := by positivity
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1-t/A)^k*(1+t*X/A)^r)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
  have hl := mul_le_mul_of_nonneg_left (log_left ha ht) (Nat.cast_nonneg (α := ℝ) k)
  have hr := mul_le_mul_of_nonneg_left (log_right ha hx ht) (Nat.cast_nonneg (α := ℝ) r)
  unfold poly c1 c2 c3
  simp only [div_mul_eq_div_div] at hl hr ⊢
  linear_combination hl + hr + hlog

end SelectionCounts
