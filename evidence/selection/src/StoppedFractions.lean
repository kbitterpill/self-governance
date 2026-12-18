import StoppedIntegrals

/-!
# Two explicit continued-fraction certificates

The first residual is 10⁹v⁹ and the second is (759375/4)v⁵.
Nonnegativity is certified by grouping adjacent powers into quadratics.
-/

open Real intervalIntegral
noncomputable section
namespace SelectionStop

private def P (v : ℝ) : ℝ :=
  1000000000*v^8 - 2700000000*v^7 + 15290000000*v^6 - 60183000000*v^5 +
  254234100000*v^4 - 987347070000*v^3 + 3682773489000*v^2 - 12905529630300*v +
  42210476979810

private def Q (v : ℝ) : ℝ :=
  253125*v^4 - 742500*v^3 + 3528000*v^2 - 13318800*v + 48476480

private theorem P_nonneg (v : ℝ) : 0 ≤ P v := by
  have h0 := quadratic (a := 42210476979810) (b := 12905529630300)
    (c := 1227591163000) (by norm_num) (by norm_num) v
  have h2 := quadratic (a := 2455182326000) (b := 987347070000)
    (c := 127117050000) (by norm_num) (by norm_num) v
  have h4 := quadratic (a := 127117050000) (b := 60183000000)
    (c := 7645000000) (by norm_num) (by norm_num) v
  have h6 := quadratic (a := 7645000000) (b := 2700000000)
    (c := 1000000000) (by norm_num) (by norm_num) v
  unfold P
  linarith only [h0,mul_nonneg (sq_nonneg v) h2,
    mul_nonneg (by positivity : 0 ≤ v^4) h4, mul_nonneg (by positivity : 0 ≤ v^6) h6]

private theorem Q_nonneg (v : ℝ) : 0 ≤ Q v := by
  have h0 := quadratic (a := 48476480) (b := 13318800)
    (c := 1764000) (by norm_num) (by norm_num) v
  have h2 := quadratic (a := 1764000) (b := 742500)
    (c := 253125) (by norm_num) (by norm_num) v
  unfold Q
  linarith only [h0,mul_nonneg (sq_nonneg v) h2]

private theorem P_deriv (v : ℝ) :
    HasDerivAt P ((2.7+1*v)*P v - (126873817475787+1000000000*v^9)) v := by
  have h : DifferentiableAt ℝ P v := by unfold P; fun_prop
  convert h.hasDerivAt using 1 <;> try rfl
  unfold P
  simp (disch := fun_prop) only [deriv_add_const,deriv_fun_sub,deriv_fun_add,
    deriv_const_mul,deriv_fun_pow,deriv_id'']
  norm_num
  ring

private theorem Q_deriv (v : ℝ) :
    HasDerivAt Q ((2.2+0.75*v)*Q v - (119967056+(759375/4)*v^5)) v := by
  have h : DifferentiableAt ℝ Q v := by unfold Q; fun_prop
  convert h.hasDerivAt using 1 <;> try rfl
  unfold Q
  simp (disch := fun_prop) only [deriv_add_const,deriv_fun_sub,deriv_fun_add,
    deriv_const_mul,deriv_fun_pow,deriv_id'']
  norm_num
  ring

theorem integral_I {L : ℝ} (hL : 0 ≤ L) :
    (∫ v in (0:ℝ)..L, bell 2.7 1 v) ≤ 0.332697 := by
  refine (integral_bound (E := fun v => 1000000000*v^9) P_nonneg
    (by fun_prop) (by norm_num : (0:ℝ) < 126873817475787) P_deriv
    (fun _ _ => by positivity) hL).trans ?_
  norm_num [P]

theorem integral_J {L : ℝ} (hL : 0 ≤ L) :
    (∫ v in (0:ℝ)..L, bell 2.2 0.75 v) ≤ 0.405 := by
  refine (integral_bound (E := fun v => (759375/4)*v^5) Q_nonneg
    (by fun_prop) (by norm_num : (0:ℝ) < 119967056) Q_deriv
    (fun _ _ => by positivity) hL).trans ?_
  norm_num [Q]

end SelectionStop
