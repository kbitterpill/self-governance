import CountLog

/-!
# Two rational bounds for the step of the log Stirling sequence

Use only derivatives of the real logarithm. The transformed variable
z = 1/(2x+1) avoids a long Taylor polynomial.
-/
open Real Set
noncomputable section
namespace SelectionCounts

private def ratioLog (z : ℝ) := log (1+z)-log (1-z)

private theorem ratioLog_deriv {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    HasDerivAt ratioLog (2/(1-z^2)) z := by
  have hl := sub_pos.mpr h1
  have hs : 1-z^2=(1-z)*(1+z) := by ring
  have d := hasDerivAt_id' z
  have dh := ((d.const_add 1).log (by dsimp; positivity)).fun_sub
    ((d.const_sub 1).log hl.ne')
  convert dh using 1 <;> try rfl
  rw [hs]
  field_simp
  ring

private theorem left_remainder {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    HasDerivAt (fun t => ratioLog t - 2*(t+t^3/3)) (2*z^4/(1-z^2)) z := by
  have h : 0 < 1-z^2 := by nlinarith
  have d := hasDerivAt_id' z
  have dh := (ratioLog_deriv hz h1).fun_sub
    ((d.fun_add ((d.fun_pow 3).div_const 3)).const_mul 2)
  convert dh using 1 <;> try rfl
  norm_num
  field_simp
  ring

private theorem right_remainder {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    HasDerivAt (fun t => 2*(t+t^3/(3*(1-t^2)))-ratioLog t)
      (4*z^4/(3*(1-z^2)^2)) z := by
  have h : 0 < 1-z^2 := by nlinarith
  have d := hasDerivAt_id' z
  have den := ((d.fun_pow 2).const_sub 1).const_mul 3
  have dh := ((d.fun_add ((d.fun_pow 3).div den (by dsimp; positivity))).const_mul 2).fun_sub
    (ratioLog_deriv hz h1)
  convert dh using 1 <;> try rfl
  norm_num
  field_simp
  ring

private theorem ratioLog_bounds {z : ℝ} (hz : 0 < z) (h1 : z < 1) :
    2*(z+z^3/3)<ratioLog z ∧ ratioLog z<2*(z+z^3/(3*(1-z^2))) := by
  have he : ratioLog 0 = 0 := by simp [ratioLog]
  constructor
  · obtain ⟨t,ht,hf⟩ := mvt (f := fun t => ratioLog t - 2*(t+t^3/3))
      (g := fun t => 2*t^4/(1-t^2)) hz
      (fun t h => left_remainder h.1 (h.2.trans_lt h1))
    have hn : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
    have ht0 := ht.1
    apply sub_pos.mp
    norm_num [he] at hf
    rw [hf]
    positivity
  · obtain ⟨t,ht,hf⟩ := mvt (f := fun t => 2*(t+t^3/(3*(1-t^2)))-ratioLog t)
      (g := fun t => 4*t^4/(3*(1-t^2)^2)) hz
      (fun t h => right_remainder h.1 (h.2.trans_lt h1))
    have hn : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
    have ht0 := ht.1
    apply sub_pos.mp
    norm_num [he] at hf
    rw [hf]
    positivity

theorem stirling_step_bounds {x : ℝ} (hx : 1 ≤ x) :
    let e := (x+1/2) * (log (x+1)-log x) - 1
    1/(12*x+1)-1/(12*(x+1)+1)<e ∧ e<1/(12*x)-1/(12*(x+1)) := by
  have hp : 0 < x := by linarith
  let z := 1/(2*x+1)
  have hz : 0 < z := by unfold z; positivity
  have h1 : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h2 := sub_pos.mpr h1
  have hlog : ratioLog z = log (x+1)-log x := by
    rw [ratioLog,← Real.log_div (by positivity) h2.ne',
        ← Real.log_div (by positivity) hp.ne']
    congr 1
    rw [div_eq_div_iff h2.ne' hp.ne']
    unfold z
    field_simp
    ring
  have hs := ratioLog_bounds hz h1
  have hp' : 0 < x+1/2 := by linarith
  have he : (x+1/2)*2*z = 1 := by unfold z; field_simp
  have hsmall : 1/(12*x+1)-1/(12*(x+1)+1) < z^2/3 := by
    unfold z
    field_simp
    nlinarith
  have hlarge : z^2/(3*(1-z^2)) = 1/(12*x)-1/(12*(x+1)) := by
    have ht : 1-z^2 = 4*x*(x+1)/(2*x+1)^2 := by unfold z; field_simp; ring
    rw [ht]
    unfold z
    field_simp
    ring
  dsimp only
  rw [← hlog]
  constructor
  · refine hsmall.trans ?_
    have hl := mul_lt_mul_of_pos_left hs.1 hp'
    linear_combination hl - (1+z^2/3)*he
  · rw [← hlarge]
    have hu := mul_lt_mul_of_pos_left hs.2 hp'
    linear_combination hu + (1+z^2/(3*(1-z^2)))*he

end SelectionCounts
