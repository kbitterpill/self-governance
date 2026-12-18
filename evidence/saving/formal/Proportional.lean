import DrawData

/-!
Proportional choices from the baseline argument of Cao and Werning.
At a root of the scalar equation the current self's criterion is, up
to a positive factor, a weighted sum of powers at two rescaled balances
with fixed mean k. Concavity verifies every deviation, including at
zero. The value bound ties the calculation to the actual infinite sum.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market
namespace Proportional

variable {P : Market} {r : ℝ}

private def residual (P : Market) (z : ℝ) :=
  z^P.γ - (P.η*P.R + (P.δ-P.η)*z)

private lemma root {l u : ℝ} (hlu : l < u)
    (hl : residual P l < 0) (hu : 0 < residual P u) :
    ∃ r : ℝ, l < r ∧ r < u ∧ r^P.γ = P.η*P.R + (P.δ-P.η)*r := by
  have hc : Continuous (residual P) :=
    (Real.continuous_rpow_const P.gamma_pos.le).sub
      (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hlu.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (residual P l) (residual P u) from ⟨hl.le, hu.le⟩)
  exact ⟨r, lt_of_le_of_ne hr.1 (by rintro rfl; exact hl.ne he),
    lt_of_le_of_ne hr.2 (by rintro rfl; exact hu.ne' he), sub_eq_zero.mp he⟩

private lemma powers (P : Market) {z : ℝ} (hz : 0 < z) :
    z^P.d*z^P.γ = z := by
  rw [← Real.rpow_add hz, show P.d+P.γ = 1 from sub_add_cancel _ _, Real.rpow_one]

private lemma at_one (P : Market) :
    residual P 1 = 1-P.δ - P.η*P.B := by
  unfold residual B
  rw [Real.one_rpow]
  ring

private lemma at_return (P : Market) : 0 < residual P P.R := by
  have h : P.δ*P.R^P.d < 1 := P.finite
  have hu := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos P.return_pos P.γ)
  rw [mul_assoc, powers P P.return_pos, one_mul] at hu
  unfold residual
  linarith only [hu]

/-- A change of units for the concave power. -/
private lemma rescale (P : Market) {z u : ℝ} (hz : 0 ≤ z) (hu : 0 < u) :
    u*(z/u)^P.d = z^P.d*u^P.γ := by
  rw [Real.div_rpow hz hu.le, ← mul_div_assoc]
  apply (div_eq_iff (Real.rpow_pos_of_pos hu P.d).ne').mpr
  calc
    _ = z^P.d * (u^P.d * u^P.γ) := by rw [powers P hu, mul_comm]
    _ = _ := by ring

/-- The coefficient implied by the actual continuation equates the
two marginal costs. The argument uses the normalized value only at r. -/
private lemma price (hr : 0 < r) (hR : r < P.R)
    (he : r^P.γ = P.η*P.R + (P.δ-P.η)*r)
    (hd : 0 < 1-P.δ*r^P.d) :
    P.η*P.growthValue r*(P.R-r)^P.γ = r^P.γ := by
  unfold growthValue
  rw [← mul_div_assoc, div_mul_eq_mul_div, mul_assoc, powers P (sub_pos.mpr hR)]
  apply (div_eq_iff hd.ne').mpr
  linarith only [he, congrArg (fun z => P.δ*z) (powers P hr)]

/-- The two terms compared by concavity have weighted mean k. This
includes taking all wealth today and taking no consumption today. -/
private lemma best (hr : 0 < r) (hR : r < P.R)
    (hprice : P.η*P.growthValue r*(P.R-r)^P.γ = r^P.γ)
    {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) (hyR : y ≤ P.R*k) :
    P.score (fun z => P.growthValue r*z^P.d) k y ≤
    P.score (fun z => P.growthValue r*z^P.d) k (r*k) := by
  have hA := sub_pos.mpr hR
  have hpos := P.return_pos
  have hw : (P.R-r)/P.R + r/P.R = 1 := by
    rw [← add_div, sub_add_cancel, div_self hpos.ne']
  have hmean : (P.R-r)/P.R*((P.R*k-y)/(P.R-r)) + r/P.R*(y/r) = k := by
    field_simp
    ring
  have hj := (Real.concaveOn_rpow P.d_pos.le P.d_lt.le).2
    (show (P.R*k-y)/(P.R-r) ∈ Ici (0:ℝ) from div_nonneg (sub_nonneg.mpr hyR) hA.le)
    (show y/r ∈ Ici (0:ℝ) from div_nonneg hy hr.le)
    (div_nonneg hA.le hpos.le) (div_nonneg hr.le hpos.le) hw
  simp only [smul_eq_mul, hmean] at hj
  have sum : (P.R-r)*((P.R*k-y)/(P.R-r))^P.d + r*(y/r)^P.d ≤ P.R*k^P.d := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at hj
    exact (div_le_iff₀' hpos).mp hj
  rw [rescale P (sub_nonneg.mpr hyR) hA, rescale P hy hr] at sum
  have norm (z : ℝ) :
      P.score (fun u => P.growthValue r*u^P.d) k z * (P.R-r)^P.γ =
        (P.R*k-z)^P.d*(P.R-r)^P.γ + z^P.d*r^P.γ := by
    unfold score
    rw [← hprice]
    ring
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hA P.γ)
  rw [norm, norm, ← sub_mul, Real.mul_rpow hA.le hk, Real.mul_rpow hr.le hk]
  refine sum.trans_eq ?_
  have h1 := congrArg (fun z => z*k^P.d) (powers P hA)
  have h2 := congrArg (fun z => z*k^P.d) (powers P hr)
  linarith only [h1, h2]

/-- One verification for every floor which is preserved by the rule. -/
private lemma equilibrium (hr : 0 < r) (hR : r < P.R)
    (he : r^P.γ = P.η*P.R + (P.δ-P.η)*r) (hf : P.a ≤ r*P.a) :
    P.Equilibrium (fun k => r*k) := by
  have hdR : 0 < 1-P.δ*P.R^P.d := sub_pos.mpr P.finite
  have hden := sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hR.le P.d_pos.le) P.delta_pos.le) 1
  have hd := hdR.trans_le hden
  have hA := sub_pos.mpr hR
  have hV : 0 ≤ P.growthValue r := div_nonneg (Real.rpow_nonneg hA.le _) hd.le
  have hbound : P.growthValue r ≤ P.ceiling := by
    unfold growthValue ceiling
    rw [← div_eq_inv_mul]
    exact div_le_div₀ (Real.rpow_nonneg P.return_pos.le _)
      (Real.rpow_le_rpow hA.le (sub_le_self _ hr.le) P.d_pos.le) hdR hden
  refine Extension.as_equilibrium (V := fun z => P.growthValue r*z^P.d) ?_ ?_ ?_ ?_
  · intro k hk
    exact ⟨hf.trans (mul_le_mul_of_nonneg_left hk hr.le),
      mul_le_mul_of_nonneg_right hR.le (P.floor_nonneg.trans hk)⟩
  · intro k hk
    have h0 := P.floor_nonneg.trans hk
    have hid : P.growthValue r * (1-P.δ*r^P.d) = (P.R-r)^P.d :=
      div_mul_cancel₀ _ hd.ne'
    change P.growthValue r*k^P.d = (P.R*k-r*k)^P.d + P.δ*(P.growthValue r*(r*k)^P.d)
    rw [← sub_mul, Real.mul_rpow hA.le h0, Real.mul_rpow hr.le h0]
    linarith only [congrArg (fun t => t*k^P.d) hid]
  · intro k hk
    have h0 := Real.rpow_nonneg (P.floor_nonneg.trans hk) P.d
    exact ⟨mul_nonneg hV h0, mul_le_mul_of_nonneg_right hbound h0⟩
  · intro k hk y hy hky
    exact best hr hR (price hr hR he hd) (P.floor_nonneg.trans hk)
      (P.floor_nonneg.trans hy) hky

end Proportional

/-- Above the benchmark, a proportional rule raises every positive balance
and respects every nonnegative floor. -/
theorem proportional_above {P : Market} (h : 1-P.δ < P.η*P.B) : P.fullSaving := by
  have hlo : Proportional.residual P 1 < 0 := by
    rw [Proportional.at_one]
    exact sub_neg.mpr h
  obtain ⟨r, hr, hR, he⟩ := Proportional.root P.return_gt hlo (Proportional.at_return P)
  have hf := le_mul_of_one_le_left P.floor_nonneg hr.le
  exact ⟨fun k => r*k, Proportional.equilibrium (zero_lt_one.trans hr) hR he hf,
    fun _ _ hk => lt_mul_of_one_lt_left hk hr⟩

/-- With floor zero, a strictly lower return allows a proportional rule
that lowers every positive balance. -/
theorem proportional_below {P : Market} (h : P.η*P.B < 1-P.δ) (zero : P.a=0) :
    ∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∀ k : ℝ, 0 < k → g k < k := by
  have hlo : Proportional.residual P 0 < 0 := by
    unfold Proportional.residual
    rw [Real.zero_rpow P.gamma_pos.ne', mul_zero, add_zero]
    exact sub_neg.mpr (mul_pos P.η_pos P.return_pos)
  have hhi : 0 < Proportional.residual P 1 := by
    rw [Proportional.at_one]
    exact sub_pos.mpr h
  obtain ⟨r, hr, hr1, he⟩ := Proportional.root zero_lt_one hlo hhi
  have hf : P.a ≤ r*P.a := by rw [zero, mul_zero]
  exact ⟨fun k => r*k, Proportional.equilibrium hr (hr1.trans P.return_gt) he hf,
    fun _ hk => mul_lt_of_lt_one_left hk hr1⟩

#print axioms proportional_above
#print axioms proportional_below

end GlobalStrictSaving.Market
