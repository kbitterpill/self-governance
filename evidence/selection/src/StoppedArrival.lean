import StoppedPoisson

/-!
# The gamma contribution

Under s=k-√k v the scaled arrival density has the same central
Poisson factor as the shortfall sum. Dominate the remaining power
by an exponential, including at s=0, and use the chord in x=1/√k.
-/

open Real intervalIntegral
noncomputable section
namespace SelectionStop

private theorem arrival_factor {k : ℕ} (hk : 0 < k) (a s : ℝ) :
    arrival k a s = poisson k k * exp ((1-a)*((k:ℝ)-s)) * (s/k)^(k-1) := by
  have hf : (k.factorial:ℝ) = k * ((k-1).factorial:ℝ) := by
    have h := Nat.factorial_succ (k-1)
    rw [Nat.sub_add_cancel hk] at h
    exact_mod_cast h
  have hp : (k:ℝ)^k = (k:ℝ)^(k-1)*k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  have he : exp (-a*((k:ℝ)-s)) * exp (-s) =
      exp (-(k:ℝ)) * exp ((1-a)*((k:ℝ)-s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold arrival poisson
  rw [he,hf,hp,div_pow]
  field_simp

private theorem exponent_identity {k : ℕ} (hk : 0 < k) (v : ℝ) :
    (1-tilt k)*(√k*v) + (↑(k-1):ℝ)*(-(mesh k*v)-(mesh k*v)^2/2) =
      -(2.7-mesh k)*v - (1-(mesh k)^2)*v^2/2 := by
  have h1 := mesh_times hk
  have h2 : (mesh k)^2*k=1 := by rw [mesh_sq hk]; field_simp
  have h3 := mesh_root hk
  rw [tilt,Nat.cast_sub hk,Nat.cast_one]
  linear_combination -v*h1 - v^2/2*h2 - 2.7*v*h3

theorem arrival_pointwise {k : ℕ} (hk : 0 < k) {v : ℝ}
    (hv : v ∈ Set.Icc (0:ℝ) (√k)) :
    normalizer * √k * arrival k (tilt k) ((k:ℝ)-√k*v) ≤
      bell (2.7-mesh k) (1-(mesh k)^2) v := by
  have hx := mesh_pos hk
  have hu : mesh k*v ≤ 1 := (mul_le_mul_of_nonneg_left hv.2 hx.le).trans_eq (mesh_root hk)
  have hz := mul_nonneg hx.le hv.1
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hu) (one_sub_bound hz) (k-1)
  have ha : ((k:ℝ)-√k*v)/k = 1-mesh k*v := by
    rw [div_eq_iff (by positivity)]
    linarith only [congrArg (fun z => z*v) (mesh_times hk)]
  rw [arrival_factor hk, ha, sub_sub_cancel]
  let c := exp ((1-tilt k)*(√k*v))
  calc
    _ = (normalizer*√k*poisson k k) * (c*(1-mesh k*v)^(k-1)) := by unfold c; ring
    _ ≤ c*(1-mesh k*v)^(k-1) :=
      mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr hu) _))
        (poisson_central hk)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans (le_of_eq ?_)
      unfold bell
      rw [← Real.exp_nat_mul, ← Real.exp_add, exponent_identity hk]

theorem arrival_change {k : ℕ} (hk : 0 < k) :
    normalizer * early k (tilt k) =
      ∫ v in (0:ℝ)..√k, normalizer * √k * arrival k (tilt k) ((k:ℝ)-√k*v) := by
  have hn : 0 < √(k:ℝ) := by positivity
  rw [integral_const_mul,integral_comp_sub_mul _ hn.ne',Real.mul_self_sqrt (by positivity),
    sub_self,mul_zero,sub_zero,smul_eq_mul,early]
  field_simp

theorem early_bound {k : ℕ} (hk : 4 ≤ k) :
    normalizer * early k (tilt k) ≤
      (1-2*mesh k)*0.332697 + 2*mesh k*0.405 := by
  have hp : 0 < k := by omega
  have hx := (mesh_pos hp).le
  have hu := mesh_le_half hk
  have hc := bell_cont 2.7 1
  have hd := bell_cont 2.2 0.75
  have hL := Real.sqrt_nonneg (k:ℝ)
  have he : Continuous (fun v => normalizer * √k * arrival k (tilt k) ((k:ℝ)-√k*v)) := by
    have := arrival_cont k (tilt k)
    fun_prop
  rw [arrival_change hp]
  have hh := integral_mono_on (μ := MeasureTheory.volume) hL (he.intervalIntegrable _ _)
    (((hc.intervalIntegrable _ _).const_mul (1-2*mesh k)).add
      ((hd.intervalIntegrable _ _).const_mul (2*mesh k)))
    (fun v hv => (arrival_pointwise hp hv).trans (arrival_chord hx hu v))
  rw [integral_add ((hc.intervalIntegrable _ _).const_mul _)
    ((hd.intervalIntegrable _ _).const_mul _), integral_const_mul (1-2*mesh k) (bell 2.7 1),
    integral_const_mul (2*mesh k) (bell 2.2 0.75)] at hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (integral_I hL) (by linarith))
    (mul_le_mul_of_nonneg_left (integral_J hL) (by positivity)))

end SelectionStop
