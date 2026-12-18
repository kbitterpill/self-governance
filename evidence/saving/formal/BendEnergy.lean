import BendDerivative

/-!
The derivative at a first root puts a lower bound on the ratio needed
to compare actions near the switch. Write Q = 1 + m/R, A as in the paper,
w = Q/A and r = x w/m². The ratio r equals a/t in (L8).
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Turning

variable {P : Market} {m x : ℝ}

lemma power_product (P : Market) {y : ℝ} (hy : 0 < y) :
    y^P.γ * y^P.d = y := by
  rw [← Real.rpow_add hy, d, add_sub_cancel, Real.rpow_one]

lemma ratio_power (P : Market) {w : ℝ} (hw : 0 < w) (hx : 0 < x) (hm : 0 < m)
    (hp : m^P.γ = P.η*P.R) :
    (x*w/m^2)^P.γ = x^P.γ*w^P.γ/(P.η*P.R)^2 := by
  rw [Real.div_rpow (mul_pos hx hw).le (sq_nonneg _),
    Real.mul_rpow hx.le hw.le, ← Real.rpow_pow_comm hm.le, hp]

lemma w_range (hxR : x < P.R)
    (active : P.R - m*P.B < x) :
    let A := (1-x/P.R^2)/(1-x/P.R)
    let Q := 1+m/P.R
    0 < A ∧ Q/A < m := by
  have hR := P.return_pos
  have hx1 := sub_pos.mpr ((div_lt_one hR).mpr hxR)
  have hx2 : 0 < 1-x/P.R^2 := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hR)).mpr
    (hxR.trans (by rw [sq];exact lt_mul_of_one_lt_right hR P.return_gt)))
  have hA := div_pos hx2 hx1
  refine ⟨hA,(div_lt_iff₀ hA).mpr ?_⟩
  rw [← mul_div_assoc, lt_div_iff₀ hx1]
  have hB : 0 < P.R * (x - (P.R - m*(P.R-1))) :=
    mul_pos hR (sub_pos.mpr active)
  field_simp
  linarith only [hB]


/-- (L8) before division by the square of the positive margin. -/
lemma energy (hx : 1 < x) (hxR : x < P.R) (hm : 0 < m)
    (hp : m^P.γ = P.η*P.R) (active : P.R - m*P.B < x)
    (h0 : P.normGain m x = 0) (hl : ∀ᶠ y in 𝓝[<] x, P.normGain m y < 0) :
    let A := (1-x/P.R^2)/(1-x/P.R)
    let Q := 1+m/P.R
    let w := Q/A
    let r := x*w/m^2
    let L := (1-P.δ)/(P.η*P.B)
    0 < w ∧ w < m ∧ L*(Q-w)^2 ≤ r^P.γ*(Q-w^P.d)^2 := by
  let A := (1-x/P.R^2)/(1-x/P.R)
  let Q := 1+m/P.R
  let w := Q/A
  let r := x*w/m^2
  let L := (1-P.δ)/(P.η*P.B)
  let U := Q^P.γ*A^P.d
  let c := 1-1/U
  let l := 1-1/A
  let E := 1-P.δ*x^P.d
  have hR := P.return_pos
  have hB := P.B_pos
  have he := P.η_pos
  have hx0 := zero_lt_one.trans hx
  have hE : 0 < E := SavingTest.denominator (P:=P) ⟨hx.le,hxR.le⟩
  have hQ : 1 < Q := lt_add_of_pos_right _ (div_pos hm hR)
  have hQ0 := zero_lt_one.trans hQ
  have hA : 0 < A := (w_range hxR active).1
  have hwm : w < m := (w_range hxR active).2
  have hw : 0 < w := div_pos hQ0 hA
  refine ⟨hw,hwm,?_⟩
  have hU : 0 < U := mul_pos (Real.rpow_pos_of_pos hQ0 _) (Real.rpow_pos_of_pos hA _)
  have heq : E*(U-1) = P.η*(1-P.δ)*x^P.d := by
    change 1+P.η*(1-P.δ)*x^P.d/E-U = 0 at h0
    have hh : U-1 = P.η*(1-P.δ)*x^P.d/E := by linarith
    rw [hh,mul_div_cancel₀ _ hE.ne']
  have hu1 : 1 < U := by
    have hu : 0 < E*(U-1) := by
      rw [heq]; exact mul_pos (mul_pos he P.gap) (Real.rpow_pos_of_pos hx0 P.d)
    exact sub_pos.mp (pos_of_mul_pos_right hu hE.le)
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hU).mpr hu1)
  have hl0 : 0 < l := by
    have ha : 1 < A := by
      apply (one_lt_div (sub_pos.mpr ((div_lt_one hR).mpr hxR))).mpr
      apply sub_lt_sub_left
      exact div_lt_div_of_pos_left hx0 hR (by rw [sq];exact lt_mul_of_one_lt_right hR P.return_gt)
    exact sub_pos.mpr ((div_lt_one hA).mpr ha)
  have hder : l*E ≤ c*(1-x/P.R) := bend_derivative hx hxR hm h0 hl
  have hpow : U = w^P.γ*A := by
    unfold U w
    rw [Real.div_rpow hQ0.le hA.le, div_mul_eq_mul_div,eq_div_iff (Real.rpow_pos_of_pos hA P.γ).ne']
    rw [mul_assoc,mul_comm (A^P.d),power_product P hA]

  have hec : E*U*c = P.η*(1-P.δ)*x^P.d := by
    rw [← heq]
    unfold c
    field_simp
  have hal : l*A*(1-x/P.R) = x*P.B/P.R^2 := by
    have haux : A*(1-x/P.R) = 1-x/P.R^2 :=
      div_mul_cancel₀ _ (sub_pos.mpr ((div_lt_one hR).mpr hxR)).ne'
    unfold l B
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hA.ne',sub_mul,haux,one_mul]
    field_simp
    ring
  have hmain : P.η*(1-P.δ)*x^P.d*l^2 ≤ w^P.γ*(x*P.B/P.R^2)*c^2 := by
    calc
      _ = l*E*(U*c*l) := by rw [← hec]; ring
      _ ≤ c*(1-x/P.R)*(U*c*l) :=
        mul_le_mul_of_nonneg_right hder (mul_pos (mul_pos hU hc) hl0).le
      _ = _ := by rw [hpow,← hal]; ring
  have hratio : L*l^2 ≤ r^P.γ*c^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos he he) (mul_pos hB (Real.rpow_pos_of_pos hx0 P.d)))
    calc
      _ = P.η*(1-P.δ)*x^P.d*l^2 := by unfold L; field_simp
      _ ≤ _ := hmain
      _ = _ := by
        unfold r
        rw [ratio_power P hw hx0 hm hp]
        have id := power_product P hx0
        field_simp
        rw [mul_comm]; exact id.symm
  have hlQ : Q-w = Q*l := by unfold w l;ring
  have hcQ : Q-w^P.d = Q*c := by
    have huq : U*w^P.d = Q := by
      unfold U w
      rw [Real.div_rpow hQ0.le hA.le, mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hA P.d).ne',power_product P hQ0]
    have hmul : Q*(1/U) = w^P.d := by
      rw [← mul_div_assoc,mul_one,←huq,mul_div_cancel_left₀ _ hU.ne']
    unfold c
    rw [mul_sub,mul_one,hmul]
  change L*(Q-w)^2 ≤ r^P.γ*(Q-w^P.d)^2
  rw [hlQ,hcQ,mul_pow,mul_pow,mul_left_comm L,mul_left_comm (r^P.γ)]
  exact mul_le_mul_of_nonneg_left hratio (sq_nonneg _)

end Turning
end GlobalStrictSaving.Market
