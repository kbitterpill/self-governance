import BlockData

/-!
The terminal algebra of the increasing block. The ratio bound controls
both the location of the best intermediate choice and the right-hand
slope at the join of the two pieces.
-/

noncomputable section
namespace GlobalStrictSaving.Market

def bendRatio (P : Market) (m x : ℝ) :=
  x * ((1+m/P.R)/((1-x/P.R^2)/(1-x/P.R))) / (m^2)

/-- A form of the ratio identity with the denominators cleared. -/
private lemma bend_ratio_identity {P : Market} {m x : ℝ} (hxR : x < P.R) (hm : 0 < m) :
    P.bendRatio m x *
      (m*(P.R-P.pivot x m) + m/P.R*(P.R*P.pivot x m-x)) =
      (1+m/P.R)*(P.R*P.pivot x m-x) := by
  let A := (1-x/P.R^2)/(1-x/P.R)
  have hR := P.return_pos
  have hR2 := sq_pos_of_pos hR
  have hxR2 : x < P.R^2 := hxR.trans (by nlinarith [P.return_gt])
  have hu := sub_pos.mpr ((div_lt_one hR2).mpr hxR2)
  have hv := sub_pos.mpr ((div_lt_one hR).mpr hxR)
  have hA : 0 < A := div_pos hu hv
  have eA : A * (P.R-x) = P.R-x/P.R := by
    have hden : P.R-x = (1-x/P.R)*P.R := by
      field_simp
    calc
      _ = A * ((1-x/P.R)*P.R) := by rw [hden]
      _ = (1-x/P.R^2)*P.R := by
        unfold A
        rw [← mul_assoc, div_mul_cancel₀ _ hv.ne']
      _ = _ := by field_simp
  have eb : P.bendRatio m x * m^2 * A = x*(1+m/P.R) := by
    change x * ((1+m/P.R)/A) / m^2 * m^2 * A = _
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hm).ne', mul_assoc, div_mul_cancel₀ _ hA.ne']
  have ep : m*(P.R*P.pivot x m-x) = x*(P.R-x) := by
    have hp : P.pivot x m * (m*P.R) = x*(m+P.R-x) :=
      div_mul_cancel₀ _ (mul_pos hm hR).ne'
    linarith only [hp]
  have ec : m*(P.R-P.pivot x m) + m/P.R*(P.R*P.pivot x m-x) =
      m*(P.R-x/P.R) := by
    field_simp
    ring
  rw [ec,← eA]
  apply mul_left_cancel₀ hm.ne'
  calc
    _ = P.bendRatio m x * m^2 * A * (P.R-x) := by ring
    _ = (1+m/P.R)*(x*(P.R-x)) := by rw [eb]; ring
    _ = _ := by rw [← ep]; ring

theorem bend_slope {P : Market} {m x : ℝ}
    (hx : 1 < x) (hxR : x < P.R) (hm : 0 < m) (hm1 : m < 1)
    (hp : m^P.γ = P.η*P.R) (active : P.R - m*P.B < x)
    (hr : 1 < P.bendRatio m x)
    (hs : 1 + P.δ*m^P.d ≤ (1+m/P.R)*(P.bendRatio m x)^P.γ) :
    P.aim x m 1 ≤ P.pivot x m ∧
    P.η * (1 + P.δ*m^P.d) * (P.R^2/(P.R+m)) *
      (P.R*P.pivot x m-x)^(-P.γ) ≤ (P.R-P.pivot x m)^(-P.γ) := by
  let φ := P.pivot x m
  let b := P.bendRatio m x
  have hR := P.return_pos
  have hden := add_pos hR hm
  have hb : 0 < b := zero_lt_one.trans hr
  have hφ : 1 < φ := by
    apply (lt_div_iff₀ (mul_pos hm hR)).mpr
    linarith only [mul_pos (sub_pos.mpr (hm1.trans hx)) (sub_pos.mpr hxR)]
  have hφx : φ < x := by
    apply (div_lt_iff₀ (mul_pos hm hR)).mpr
    unfold B at active
    linarith only [mul_lt_mul_of_pos_left active (zero_lt_one.trans hx)]
  have hC := sub_pos.mpr (hφx.trans hxR)
  have hD : 0 < P.R*φ-x := by
    linarith only [mul_lt_mul_of_pos_left hφ hR,hxR]
  have hmain : m*b*(P.R-φ) ≤ P.R*φ-x := by
    have e : b * (m*(P.R-φ) + m/P.R*(P.R*φ-x)) = (1+m/P.R)*(P.R*φ-x) :=
      bend_ratio_identity hxR hm
    have hlt : 1 < b := hr
    linarith only [e,mul_lt_mul_of_pos_right hlt (mul_pos (div_pos hm hR) hD)]
  constructor
  · refine max_le hφ.le ((div_le_iff₀ hden).mpr ?_)
    change m*P.R*1+x ≤ φ*(P.R+m)
    have hlt : 1 < b := hr
    linarith only [hmain,mul_lt_mul_of_pos_right hlt (mul_pos hm hC)]
  · have hrate : 0 < P.R^2/(P.R+m) := div_pos (sq_pos_of_pos hR) hden
    have e : P.η * (1+m/P.R) * (P.R^2/(P.R+m)) = m^P.γ := by
      rw [hp]
      field_simp
    have hbnd : P.η * (1 + P.δ*m^P.d) * (P.R^2/(P.R+m)) ≤ m^P.γ * b^P.γ := by
      calc
        _ ≤ P.η * ((1+m/P.R)*b^P.γ) * (P.R^2/(P.R+m)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs P.η_pos.le) hrate.le
        _ = _ := by rw [← e]; ring
    change _ * (P.R*φ-x)^(-P.γ) ≤ (P.R-φ)^(-P.γ)
    rw [Real.rpow_neg hD.le, Real.rpow_neg hC.le, ← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hD _) (Real.rpow_pos_of_pos hC _)).mpr
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_right hbnd (Real.rpow_pos_of_pos hC P.γ).le).trans ?_
    rw [← Real.mul_rpow hm.le hb.le, ← Real.mul_rpow (mul_pos hm hb).le hC.le]
    exact Real.rpow_le_rpow (mul_pos (mul_pos hm hb) hC).le hmain P.gamma_pos.le

#print axioms bend_slope
end GlobalStrictSaving.Market
