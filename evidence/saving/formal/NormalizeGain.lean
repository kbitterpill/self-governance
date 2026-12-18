import FirstZero
import BendDerivative

/-!
The gain at an interior delay and the version used in the derivative
test are in different units. The conversion factor is current utility
on the constant growth policy and is strictly positive for x < R.
-/

namespace GlobalStrictSaving.Market

/-- At the interior delay the second consumption is m times the first.
Combining their payoffs leaves the factor (1 + m/R) to power γ after
normalizing by consumption on the proposed growth path. -/
theorem gain_normalized {P : Market} {m x : ℝ} (hx : 1 < x) (hxR : x < P.R)
    (hm : 0 < m) (hp : m^P.γ = P.η*P.R) (active : P.R - m*P.B < x) :
    P.gain m x = (P.R-x)^P.d * P.normGain m x := by
  let q := P.aim x m 1
  let A := (1-x/P.R^2)/(1-x/P.R)
  let Q := 1+m/P.R
  have hR := P.return_pos
  have hr := sub_pos.mpr hxR
  have hR2 := sq_pos_of_pos hR
  have hxR2 : x < P.R^2 := hxR.trans (by nlinarith [P.return_gt])
  have hu := sub_pos.mpr ((div_lt_one hR2).mpr hxR2)
  have hv := sub_pos.mpr ((div_lt_one hR).mpr hxR)
  have hA : 0 < A := div_pos hu hv
  have hQ : 0 < Q := add_pos zero_lt_one (div_pos hm hR)
  have hden := add_pos hR hm
  have hq : q = (m*P.R+x)/(P.R+m) := by
    unfold q aim
    rw [mul_one]
    apply max_eq_right
    apply (one_le_div hden).mpr
    unfold B at active
    linarith only [active]
  have hf : P.R*q-x = m*(P.R-q) := by
    linarith only [(eq_div_iff hden.ne').mp hq]
  have hc : (P.R-q)*Q = (P.R-x)*A := by
    unfold Q A
    rw [hq]
    field_simp [hv.ne', hr.ne']
    ring
  have hcur : 0 < P.R-q :=
    pos_of_mul_pos_left (hc.symm ▸ mul_pos hr hA : 0 < (P.R-q)*Q) hQ.le
  have hsum : P.d + P.γ = 1 := sub_add_cancel _ _
  have hp' : P.η*m^P.d = m/P.R := by
    apply (eq_div_iff hR.ne').mpr
    rw [mul_right_comm, ← hp, mul_comm, ← Real.rpow_add hm, hsum, Real.rpow_one]
  have delay : (P.R-q)^P.d + P.η*(P.R*q-x)^P.d =
      (P.R-x)^P.d * (Q^P.γ*A^P.d) := by
    calc
      _ = (P.R-q)^P.d*Q := by
        rw [hf, Real.mul_rpow hm.le hcur.le, ← mul_assoc, hp']
        unfold Q
        ring
      _ = ((P.R-q)*Q)^P.d*Q^P.γ := by
        rw [Real.mul_rpow hcur.le hQ.le, mul_assoc, ← Real.rpow_add hQ,
          hsum, Real.rpow_one]
      _ = _ := by rw [hc, Real.mul_rpow hr.le hA.le]; ring
  change (P.R-x)^P.d + P.η*x^P.d*P.growthValue x -
    ((P.R-q)^P.d + P.η*((P.R*q-x)^P.d+P.δ*x^P.d*P.growthValue x)) =
    (P.R-x)^P.d * (1 + P.η*(1-P.δ)*x^P.d/(1-P.δ*x^P.d) - Q^P.γ*A^P.d)
  rw [mul_add P.η, ← add_assoc ((P.R-q)^P.d), delay]
  unfold growthValue
  ring

#print axioms gain_normalized
end GlobalStrictSaving.Market
