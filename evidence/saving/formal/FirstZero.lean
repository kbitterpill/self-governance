import BlockData
import Mathlib.Analysis.MeanInequalities

/-!
The first zero below the return benchmark. A pair of finite tangent
bounds proves strict negativity on a right neighborhood of one. This
avoids differentiating the maximizing intermediate choice at its kink.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market

/-- Gain from immediate growth relative to the indicated two-date delay. -/
def gain (P : Market) (m x : ℝ) :=
  (P.R-x)^P.d + P.η*x^P.d*P.growthValue x -
    ((P.R-P.aim x m 1)^P.d +
      P.η*((P.R*P.aim x m 1-x)^P.d+P.δ*x^P.d*P.growthValue x))

variable {P : Market} {m x : ℝ}

/-- The denominator stays positive on the whole feasible interval. -/
lemma gain_continuousOn (P : Market) (m : ℝ) : ContinuousOn (P.gain m) (Icc 1 P.R) := by
  have hp := Real.continuous_rpow_const P.d_pos.le
  have hc : Continuous (fun z : ℝ => (P.R-z)^P.d) :=
    hp.comp (continuous_const.sub continuous_id)
  have hn : Continuous (fun z : ℝ => 1-P.δ*z^P.d) :=
    continuous_const.sub (continuous_const.mul hp)
  have hv : ContinuousOn P.growthValue (Icc 1 P.R) :=
    hc.continuousOn.div hn.continuousOn (fun _ hz => (SavingTest.denominator hz).ne')
  have ha : Continuous (fun z : ℝ => P.aim z m 1) :=
    continuous_const.max ((continuous_const.add continuous_id).div_const _)
  have hb : Continuous (fun z : ℝ => (P.R*P.aim z m 1-z)^P.d) :=
    hp.comp ((continuous_const.mul ha).sub continuous_id)
  exact (hc.continuousOn.add ((continuousOn_const.mul hp.continuousOn).mul hv)).sub
    ((hc.comp ha).continuousOn.add (continuousOn_const.mul
      (hb.continuousOn.add ((continuousOn_const.mul hp.continuousOn).mul hv))))

/-- For growth close to one the first action in the comparison is holding.
The bound on the second term keeps the normalized continuation price
strictly below the marginal cost of diverting current consumption. -/
private lemma negative_gain (hm : 0 < m) {z : ℝ} (hz : 1 < z) (hzR : z ≤ P.R)
    (hat : z < P.R+m-m*P.R) (hbt : z < (1-P.η*P.B)/P.δ) :
    P.gain m z < 0 := by
  have ha : P.aim z m 1 = 1 := by
    apply max_eq_left
    exact (div_le_one (add_pos P.return_pos hm)).mpr (by linarith only [hat])
  have hd := SavingTest.denominator (P := P) (x := z) ⟨hz.le, hzR⟩
  have hv : P.growthValue z * (1-P.δ*z^P.d) = (P.R-z)^P.d :=
    div_mul_cancel₀ _ hd.ne'
  have hg : P.gain m z =
      (P.R-z)^P.d-P.B^P.d+(z^P.d-1)*(P.η*P.growthValue z) := by
    unfold gain
    rw [ha, mul_one]
    change _ = (P.R-z)^P.d-(P.R-1)^P.d+(z^P.d-1)*(P.η*P.growthValue z)
    linarith only [congrArg (fun t => P.η*t) hv]
  have hsum : P.d + P.γ = 1 := sub_add_cancel _ _
  have hp : P.B^P.d * P.B^P.γ = P.B := by
    rw [← Real.rpow_add P.B_pos, hsum, Real.rpow_one]
  have h₁ := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
    (sub_nonneg.mpr hzR) P.B_pos.le hsum
  have h₂ := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
    (zero_le_one.trans hz.le) (zero_le_one : (0:ℝ) ≤ 1) hsum
  rw [Real.one_rpow, mul_one, mul_one] at h₂
  have he : P.d*(P.R-z) + P.γ*P.B + (P.d*z + P.γ - 1) = P.B := by
    unfold d B
    ring
  have ht : (P.R-z)^P.d*P.B^P.γ + (z^P.d-1) ≤ P.B := by
    linarith only [h₁, h₂, he]
  have hpos := sub_pos.mpr (Real.one_lt_rpow hz P.d_pos)
  have hprice : P.η*P.growthValue z*P.B^P.γ < 1 := by
    unfold growthValue
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_one hd, mul_assoc]
    have ha' : (P.R-z)^P.d*P.B^P.γ ≤ P.B := by linarith only [ht, hpos]
    have hb' := (lt_div_iff₀' P.delta_pos).mp hbt
    have hδ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hz.le P.d_lt.le) P.delta_pos.le
    linarith only [mul_le_mul_of_nonneg_left ha' P.η_pos.le, hb', hδ]
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg P.B_pos.le P.γ)
  rw [hg, zero_mul]
  linarith only [ht, hp, mul_lt_mul_of_pos_left hprice hpos]

/-- At any weakly profitable proposed factor, a first zero exists strictly
above one. This includes equality at the proposed factor itself. -/
theorem first_zero {P : Market} {m x : ℝ} (low : P.η*P.B < 1-P.δ)
    (hm : 0 < m) (hm1 : m < 1) (hx : 1 < x) (hxR : x < P.R)
    (hp : 0 ≤ P.gain m x) :
    ∃ y : ℝ, 1 < y ∧ y < P.R ∧ P.gain m y = 0 ∧
      ∀ z : ℝ, 1 < z → z < y → P.gain m z < 0 := by
  let r := min (P.R+m-m*P.R) ((1-P.η*P.B)/P.δ)
  have hr : 1 < r := by
    apply lt_min
    · linarith only [mul_pos (sub_pos.mpr hm1) (sub_pos.mpr P.return_gt)]
    · exact (one_lt_div P.delta_pos).mpr (by linarith only [low])
  let t := min x ((1+r)/2)
  have ht : 1 < t := lt_min hx (by linarith only [hr])
  have htx : t ≤ x := min_le_left _ _
  have htr : t < r := (min_le_right _ _).trans_lt (by linarith only [hr])
  have hneg (z : ℝ) (hz : 1 < z) (hzt : z ≤ t) : P.gain m z < 0 := by
    have hb := lt_min_iff.mp (hzt.trans_lt htr)
    exact negative_gain hm hz ((hzt.trans htx).trans hxR.le) hb.1 hb.2
  have hc : ContinuousOn (P.gain m) (Icc t x) :=
    (P.gain_continuousOn m).mono (Icc_subset_Icc ht.le hxR.le)
  let S := Icc t x ∩ (P.gain m) ⁻¹' Ici 0
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨y, hy⟩ := hs.exists_isLeast ⟨x, ⟨htx, le_rfl⟩, hp⟩
  have hty : t ≤ y := hy.1.1.1
  have hyx : y ≤ x := hy.1.1.2
  have hy0 : 0 ≤ P.gain m y := hy.1.2
  refine ⟨y, ht.trans_le hty, hyx.trans_lt hxR, ?_, ?_⟩
  · obtain ⟨u, hu, he⟩ := intermediate_value_Icc hty
      (hc.mono (Icc_subset_Icc le_rfl hyx))
      (show (0:ℝ) ∈ Icc (P.gain m t) (P.gain m y) from
        ⟨(hneg _ ht le_rfl).le, hy0⟩)
    have hyu : y ≤ u := hy.2 ⟨⟨hu.1, hu.2.trans hyx⟩, he.ge⟩
    rwa [le_antisymm hyu hu.2]
  · intro z hz hzy
    rcases le_total z t with hzt | htz
    · exact hneg z hz hzt
    · exact lt_of_not_ge (fun hn => hzy.not_ge (hy.2 ⟨⟨htz, hzy.le.trans hyx⟩, hn⟩))

#print axioms first_zero

end GlobalStrictSaving.Market
