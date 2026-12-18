import StoppedCore

/-!
# Finite Gaussian integral estimates

For g(v)=exp(-Av-Bv²/2), a polynomial P with P≥0 and
(A+Bv)P-P'≥D yields D∫₀ᴸg ≤ P(0) for every finite L≥0.
This form of the continued-fraction bound avoids improper integrals.
-/

open Real Set intervalIntegral
noncomputable section
namespace SelectionStop

def bell (A B v : ℝ) : ℝ := exp (-A*v-B*v^2/2)

theorem bell_positive (A B v : ℝ) : 0 < bell A B v := Real.exp_pos _

theorem bell_cont (A B : ℝ) : Continuous (bell A B) := by unfold bell; fun_prop

theorem bell_deriv (A B v : ℝ) :
    HasDerivAt (bell A B) (-(A+B*v)*bell A B v) v := by
  have hd := (((hasDerivAt_id' v).const_mul (-A)).fun_sub
    ((((hasDerivAt_id' v).fun_pow 2).const_mul B).div_const 2)).exp
  convert hd using 1 <;> try rfl
  unfold bell
  norm_num
  ring

theorem integral_bound {P E : ℝ → ℝ} {A B D : ℝ}
    (hP : ∀ v : ℝ, 0 ≤ P v) (hE : Continuous E) (hD : 0 < D)
    (hd : ∀ v : ℝ, HasDerivAt P ((A+B*v)*P v - (D+E v)) v)
    (he : ∀ v : ℝ, 0 ≤ v → 0 ≤ E v) {L : ℝ} (hL : 0 ≤ L) :
    (∫ v in (0:ℝ)..L, bell A B v) ≤ P 0 / D := by
  let F := fun v => -(P v * bell A B v)
  have hF (v : ℝ) : HasDerivAt F ((D+E v)*bell A B v) v := by
    convert ((hd v).fun_mul (bell_deriv A B v)).neg using 1 <;> try rfl
    ring
  have hc := bell_cont A B
  have hf : Continuous (fun v => (D+E v)*bell A B v) := by fun_prop
  have hh := integral_mono_on (μ := MeasureTheory.volume) hL
    ((hc.intervalIntegrable _ _).const_mul D) (hf.intervalIntegrable _ _)
    (fun v hv => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (he v hv.1))
      (bell_positive A B v).le)
  rw [integral_const_mul,integral_eq_sub_of_hasDerivAt (f := F)
    (fun v _ => hF v) (hf.intervalIntegrable _ _)] at hh
  have hz : bell A B 0 = 1 := by simp [bell]
  rw [le_div_iff₀ hD]
  dsimp only [F] at hh
  rw [hz] at hh
  linarith only [hh, mul_nonneg (hP L) (bell_positive A B L).le]

theorem quadratic {a b c : ℝ} (hc : 0 < c) (hd : b^2 ≤ 4*a*c) (v : ℝ) :
    0 ≤ c*v^2-b*v+a := by
  apply nonneg_of_mul_nonneg_right _ hc
  linarith only [sq_nonneg (2*c*v-b),hd]

end SelectionStop
