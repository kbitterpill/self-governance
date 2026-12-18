import BlockData
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
The slope test at a zero of the normalized gain on the interior branch.
Only the sign on a left neighborhood is used. The derivative may vanish.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market

def normGain (P : Market) (m x : ℝ) :=
  1 + P.η*(1-P.δ)*x^P.d/(1-P.δ*x^P.d) - (1+m/P.R)^P.γ*((1-x/P.R^2)/(1-x/P.R))^P.d

private lemma nonnegative_at_left_crossing {f : ℝ → ℝ} {x d : ℝ}
    (h : HasDerivAt f d x) (h0 : f x = 0) (hl : ∀ᶠ y in 𝓝[<] x, f y < 0) :
    0 ≤ d := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE x))
  filter_upwards [hl, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field, h0, sub_zero]
  exact (div_pos_of_neg_of_neg hy (sub_neg.mpr (show y < x from hxy))).le

/-- The derivative of the continuation term in proportional form. -/
private lemma continuation_derivative {x b d : ℝ} (a : ℝ)
    (hx : 0 < x) (hden : 0 < 1-b*x^d) :
    HasDerivAt (fun y : ℝ => a*y^d/(1-b*y^d))
      (a*x^d/(1-b*x^d) * (d/x) / (1-b*x^d)) x := by
  have hpow := Real.hasDerivAt_rpow_const (p := d) (Or.inl hx.ne')
  refine ((hpow.const_mul a).div ((hpow.const_mul b).const_sub 1) hden.ne').congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring

/-- The quotient A(y) satisfies x A'(x) = (A(x)-1)/(1-x/b). -/
private lemma delay_derivative {x a b : ℝ} (C d : ℝ) (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < 1-x/a) (hv : 0 < 1-x/b) :
    let A := (1-x/a)/(1-x/b)
    HasDerivAt (fun y : ℝ => C * ((1-y/a)/(1-y/b))^d)
      (C*A^d * (d/x) * (1-1/A) / (1-x/b)) x := by
  let A := (1-x/a)/(1-x/b)
  have hA : 0 < A := div_pos hu hv
  have hu' := ((hasDerivAt_id' x).div_const a).const_sub 1
  have hv' := ((hasDerivAt_id' x).div_const b).const_sub 1
  have hq : HasDerivAt (fun y : ℝ => (1-y/a)/(1-y/b)) ((A-1)/(x*(1-x/b))) x := by
    refine (hu'.div hv' hv.ne').congr_deriv ?_
    have hbx := sub_pos.mpr ((div_lt_one hb).mp (sub_pos.mp hv))
    unfold A
    field_simp [hbx.ne']
    ring
  refine ((hq.rpow_const (p := d) (Or.inl hA.ne')).const_mul C).congr_deriv ?_
  change C * ((A-1)/(x*(1-x/b))*d*A^(d-1)) = C*A^d * (d/x) * (1-1/A) / (1-x/b)
  rw [Real.rpow_sub_one hA.ne']
  field_simp


/-- At a zero reached from negative values the derivative condition gives
the inequality used to control the kink in the block payoff. -/
theorem bend_derivative {P : Market} {m x : ℝ} (hx : 1 < x) (hxR : x < P.R)
    (hm : 0 < m) (h0 : P.normGain m x = 0)
    (hl : ∀ᶠ y in 𝓝[<] x, P.normGain m y < 0) :
    let A := (1-x/P.R^2)/(1-x/P.R)
    let c := 1-1/((1+m/P.R)^P.γ*A^P.d)
    let l := 1-1/A
    l*(1-P.δ*x^P.d) ≤ c*(1-x/P.R) := by
  let A := (1-x/P.R^2)/(1-x/P.R)
  let C := (1+m/P.R)^P.γ
  let L := P.η*(1-P.δ)*x^P.d/(1-P.δ*x^P.d)
  let T := C*A^P.d
  let c := 1-1/T
  let l := 1-1/A
  have hx0 := zero_lt_one.trans hx
  have hR := P.return_pos
  have hR2 := sq_pos_of_pos hR
  have hxR2 : x < P.R^2 := hxR.trans (by nlinarith [P.return_gt])
  have hu := sub_pos.mpr ((div_lt_one hR2).mpr hxR2)
  have hv := sub_pos.mpr ((div_lt_one hR).mpr hxR)
  have hA : 0 < A := div_pos hu hv
  have hC : 0 < C :=
    Real.rpow_pos_of_pos (add_pos zero_lt_one (div_pos hm hR)) _
  have hT : 0 < T := mul_pos hC (Real.rpow_pos_of_pos hA _)
  have hden : 0 < 1-P.δ*x^P.d := by
    apply sub_pos.mpr
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx0.le hxR.le P.d_pos.le) P.delta_pos.le).trans_lt P.finite
  have hd : HasDerivAt (P.normGain m)
      (L * (P.d/x)/(1-P.δ*x^P.d) - T * (P.d/x)*l/(1-x/P.R)) x :=
    ((continuation_derivative (P.η*(1-P.δ)) hx0 hden).const_add 1).sub
      (delay_derivative C P.d hx0 hR2 hR hu hv)
  have hs := sub_nonneg.mp (nonnegative_at_left_crossing hd h0 hl)
  change 1+L-T = 0 at h0
  have he : L = T*c := by
    unfold c
    rw [mul_sub, mul_one, mul_one_div, div_self hT.ne']
    linarith
  rw [he] at hs
  change l*(1-P.δ*x^P.d) ≤ c*(1-x/P.R)
  apply (mul_le_mul_iff_right₀ (mul_pos hT (div_pos P.d_pos hx0))).mp
  linarith only [(div_le_div_iff₀ hv hden).mp hs]

#print axioms bend_derivative
end GlobalStrictSaving.Market
