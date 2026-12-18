import BlockData
import Mathlib.Analysis.MeanInequalities

/-!
Optimality within one action interval of the increasing stationary rule.
The tangent inequality includes comparison to an action spending zero.
At the join we use the upper formula for the continuation on both sides
of the comparison, so the derivative can be taken from the right.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market

/-- The tangent bound follows from weighted AM-GM. -/
private lemma block_tangent (P : Market) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ P.d ≤ a ^ P.d + P.d * a ^ (-P.γ) * (b-a) := by
  have hd : P.d + P.γ = 1 := sub_add_cancel _ _
  have h₁ := Real.geom_mean_le_arith_mean2_weighted
    P.d_pos.le P.gamma_pos.le hb ha.le hd
  have h₂ : a ^ P.d = a ^ (-P.γ) * a := by
    calc
      _ = a ^ (-P.γ + 1) := by rw [show P.d = -P.γ + 1 by linarith]
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
  calc
    _ = b ^ P.d * a ^ P.γ * a ^ (-P.γ) := by
      rw [mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (P.d * b + P.γ * a) * a ^ (-P.γ) :=
      mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos ha _).le
    _ = _ := by rw [h₂, show P.γ = 1-P.d by linarith]; ring

/-- If the derivative at the reference action has nonpositive product
with the proposed move, the two concave terms cannot gain in total. -/
private lemma block_pair (P : Market) {a b a' b' c r t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (ea : a' - a = -t) (eb : b' - b = r*t)
    (h : (c*r*b^(-P.γ)-a^(-P.γ))*t ≤ 0) :
    a'^P.d + c*b'^P.d ≤ a^P.d + c*b^P.d := by
  have A := block_tangent P ha ha'
  have B := block_tangent P hb hb'
  rw [ea] at A
  rw [eb] at B
  linarith only [A, mul_le_mul_of_nonneg_left B hc, mul_nonpos_of_nonneg_of_nonpos P.d_pos.le h]

variable {P : Market} {x m w : ℝ}

private lemma block_future (r : P.Root x m) {y : ℝ} (hy : 1 ≤ y) :
    0 < P.R*y - x := by
  linarith only [r.lt, mul_le_mul_of_nonneg_left hy P.return_pos.le]

/-- On the first piece the current and continuation marginal values
agree, except that the reference action may be constrained to one. -/
private lemma block_flat_slope (r : P.Root x m) (s : P.Shape x m)
    (hw : w ∈ Icc (1/x) 1) {y : ℝ} (hy : 1 ≤ y) :
    (P.η * P.R * (P.R * P.aim x m w - x)^(-P.γ) -
      (P.R*w-P.aim x m w)^(-P.γ)) * (y-P.aim x m w) ≤ 0 := by
  let a := P.aim x m w
  have hden := add_pos P.return_pos r.mpos
  have hc : 0 < P.R*w-a := sub_pos.mpr (s.affordable w hw)
  have eq : P.η * P.R * (m*(P.R*w-a))^(-P.γ) = (P.R*w-a)^(-P.γ) := by
    rw [Real.mul_rpow r.mpos.le hc.le, ← mul_assoc, ← r.mpow,
      ← Real.rpow_add r.mpos, add_neg_cancel, Real.rpow_zero, one_mul]
  change (P.η * P.R * (P.R*a-x)^(-P.γ) - (P.R*w-a)^(-P.γ)) * (y-a) ≤ 0
  rcases max_cases 1 ((m*P.R*w+x)/(P.R+m)) with ⟨he,hle⟩ | ⟨he,_⟩
  · have ha : a = 1 := he
    have hb : m*(P.R*w-a) ≤ P.R*a-x := by
      rw [ha]
      linarith only [(div_le_iff₀ hden).mp hle]
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos r.mpos hc) hb
      (neg_nonpos.mpr P.gamma_pos.le)
    have hval := (mul_le_mul_of_nonneg_left hpow (mul_pos P.η_pos P.return_pos).le).trans eq.le
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hval) (sub_nonneg.mpr (ha.le.trans hy))
  · have ha : a = (m*P.R*w+x)/(P.R+m) := he
    have hb : P.R*a-x = m*(P.R*w-a) := by
      linarith only [(eq_div_iff hden.ne').mp ha]
    rw [hb,eq,sub_self,zero_mul]


private lemma block_flat_optimal (r : P.Root x m) (s : P.Shape x m)
    (hw : w ∈ Icc (1/x) 1) {y : ℝ} (hy : y ∈ Ico 1 x)
    (he : y ≤ P.R*w) (hl : y ≤ P.pivot x m) :
    P.score (P.cellV x m) w y ≤ P.score (P.cellV x m) w (P.aim x m w) := by
  have ha := s.mem w hw
  have h := block_pair P (sub_pos.mpr (s.affordable w hw)) (block_future r ha.1) P.η_pos.le
    (sub_nonneg.mpr he) (block_future r hy.1).le (by ring) (by ring)
    (block_flat_slope r s hw hy.1)
  unfold score
  rw [s.flat y hy hl, s.flat _ ha (s.range w hw)]
  linarith only [h]

/-- On the rising piece the argument of the power is affine.
At the join it equals consumption on the flat piece. -/
private lemma block_bent_argument (r : P.Root x m) (y : ℝ) :
    (P.R^2*y-x^2)/(P.R+m) =
      (P.R*P.pivot x m-x) + (P.R^2/(P.R+m))*(y-P.pivot x m) := by
  have hden := add_pos P.return_pos r.mpos
  have hp : P.pivot x m * (m*P.R) = x*(m+P.R-x) :=
    div_mul_cancel₀ _ (mul_pos r.mpos P.return_pos).ne'
  rw [div_eq_iff hden.ne', add_mul, mul_assoc (P.R^2 / (P.R + m)),
    mul_comm (y - P.pivot x m), ← mul_assoc, div_mul_cancel₀ _ hden.ne']
  linarith only [hp]

/-- The right derivative is nonpositive at the join for wealth one.
It remains so at any poorer wealth at which the proposed larger action
is affordable. -/
private lemma block_bent_optimal (r : P.Root x m) (s : P.Shape x m)
    (hw : w ∈ Icc (1/x) 1) {y : ℝ} (hy : y ∈ Ico 1 x)
    (he : y ≤ P.R*w) (hgt : P.pivot x m < y) :
    P.score (P.cellV x m) w y ≤ P.score (P.cellV x m) w (P.pivot x m) := by
  have hp : P.pivot x m ∈ Ico 1 x := ⟨(s.mem w hw).1.trans (s.range w hw), hgt.trans hy.2⟩
  have ha := sub_pos.mpr (hgt.trans_le he)
  have hb := block_future r hp.1
  have hm := sub_nonneg.mpr hgt.le
  have hk : P.R*w - P.pivot x m ≤ P.R-P.pivot x m := by
    linarith only [mul_le_mul_of_nonneg_left hw.2 P.return_pos.le]
  have slope := (r.bend hp.2).trans (Real.rpow_le_rpow_of_nonpos ha hk
    (neg_nonpos.mpr P.gamma_pos.le))
  have hc := mul_pos P.η_pos (add_pos zero_lt_one
    (mul_pos P.delta_pos (Real.rpow_pos_of_pos r.mpos P.d)))
  have hpos := div_pos (sq_pos_of_pos P.return_pos) (add_pos P.return_pos r.mpos)
  have harg := add_nonneg hb.le (mul_nonneg hpos.le hm)
  have h := block_pair P ha hb hc.le (sub_nonneg.mpr he) harg (by ring) (by ring)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr slope) hm)
  unfold score
  rw [s.bent y hy hgt.le, s.bent _ hp le_rfl, block_bent_argument r y,
    block_bent_argument r (P.pivot x m), sub_self, mul_zero, add_zero]
  linarith only [h]

/-- Best response within the normalized action interval, including
the case of a fully flat policy and a possible optimum at the floor. -/
theorem cell_optimal {P : Market} {x m : ℝ} (r : P.Root x m) (s : P.Shape x m) :
    ∀ w ∈ Icc (1/x) 1, ∀ y ∈ Ico (1:ℝ) x, y ≤ P.R*w →
      P.score (P.cellV x m) w y ≤ P.score (P.cellV x m) w (P.aim x m w) := by
  intro w hw y hy he
  rcases le_or_gt y (P.pivot x m) with hl | hgt
  · exact block_flat_optimal r s hw hy he hl
  · have hp : P.pivot x m ∈ Ico 1 x :=
      ⟨(s.mem w hw).1.trans (s.range w hw), hgt.trans hy.2⟩
    exact (block_bent_optimal r s hw hy he hgt).trans
      (block_flat_optimal r s hw hp (hgt.le.trans he) le_rfl)

#print axioms cell_optimal
end GlobalStrictSaving.Market
