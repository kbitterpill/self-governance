import DrawData

/-!
Initial interval of the restricted dissaving construction with a positive
floor b. No comparison of b with the ambient floor P.a is needed.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
open HoldSpread

variable {P : Market} {b k : ℝ}

private lemma seed_consumption (P : Market) (hb : 0 < b) (hk : b ≤ k) :
    0 < P.R*k-b :=
  (mul_pos P.B_pos hb).trans_le (by
    rw [← P.hold_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hk P.return_pos.le) _)

private lemma seed_bound (P : Market) (hb : 0 < b) :
    0 ≤ P.hold b ∧ P.hold b ≤ P.ceiling*b^P.d := by
  have h := Real.rpow_nonneg (mul_pos P.B_pos hb).le P.d
  have hle : 1-P.δ*P.R^P.d ≤ 1-P.δ := by
    have hm := Real.one_le_rpow P.return_gt.le P.d_pos.le
    exact sub_le_sub_left (le_mul_of_one_le_right P.delta_pos.le hm) _
  have hpos : 0 < 1-P.δ*P.R^P.d := sub_pos.mpr P.finite
  have hp := Real.rpow_le_rpow (mul_pos P.B_pos hb).le
    (mul_le_mul_of_nonneg_right (show P.B ≤ P.R from sub_le_self _ zero_le_one) hb.le)
    P.d_pos.le
  refine ⟨div_nonneg h P.gap.le,?_⟩
  unfold hold ceiling
  rw [mul_assoc,inv_mul_eq_div,← Real.mul_rpow P.return_pos.le hb.le]
  exact (div_le_div_of_nonneg_left h hpos hle).trans
    (div_le_div_of_nonneg_right hp hpos.le)

/-- Both marginal comparisons hold strictly at the floor. Choose one
right neighborhood where they continue to hold. -/
private lemma seed_slopes (low : P.η*P.B < 1-P.δ) (hb : 0 < b) :
    ∃ t : ℝ, b < t ∧ ∀ k ∈ Ico b t,
      P.η*P.R*slopeU P (P.B*b) < slopeU P (P.R*k-b) ∧
      (1-P.δ+P.η)*P.B*slopeU P (P.B*b) < (1-P.δ)*P.R*slopeU P (P.R*k-b) := by
  have hstat : P.η*P.R < 1 := by
    unfold B at low
    linarith only [low,P.η_lt]
  have hbench : (1-P.δ+P.η)*P.B < (1-P.δ)*P.R := by
    unfold B at low ⊢
    linarith only [low]
  have hp := positive P (mul_pos P.B_pos hb)
  have hs : ContinuousAt (fun k => slopeU P (P.R*k-b)) b := by
    have h : ContinuousAt (fun k : ℝ => P.R*k-b) b :=
      (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt
    exact continuousAt_const.mul (h.rpow_const (Or.inl (seed_consumption P hb le_rfl).ne'))
  have hs' : ContinuousAt (fun k => (1-P.δ)*P.R*slopeU P (P.R*k-b)) b :=
    continuousAt_const.mul hs
  let test := fun k : ℝ =>
    P.η*P.R*slopeU P (P.B*b) < slopeU P (P.R*k-b) ∧
    (1-P.δ+P.η)*P.B*slopeU P (P.B*b) < (1-P.δ)*P.R*slopeU P (P.R*k-b)
  have h0 : test b := by
    unfold test
    rw [P.hold_eq]
    exact ⟨mul_lt_of_lt_one_left hp hstat,mul_lt_mul_of_pos_right hbench hp⟩
  have hn : ∀ᶠ k in 𝓝[>] b, test k := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (continuousAt_const.eventually_lt hs h0.1).and
      (continuousAt_const.eventually_lt hs' h0.2)
  obtain ⟨t,ht,ht'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hn
  refine ⟨t,ht,?_⟩
  intro k hk
  rcases hk.1.eq_or_lt with rfl|h
  · exact h0
  · exact ht' (show k ∈ Ioc b t from ⟨h,hk.2.le⟩)

/-- The proposed restricted rule sends every state in the initial
interval directly to b, while its current payoff covers holding. -/
theorem draw_seed {P : Market} (low : P.η*P.B < 1-P.δ) {b : ℝ} (hb : 0 < b) :
    ∃ t : ℝ, b < t ∧ P.Draw (Set.Ico b t) (fun _ => b)
      (fun k => (P.R*k-b)^P.d+P.δ*P.hold b) := by
  obtain ⟨t,ht,slopes⟩ := seed_slopes low hb
  have hB := mul_pos P.B_pos hb
  have hfix : (P.R*b-b)^P.d + P.δ*P.hold b = P.hold b := by
    rw [P.hold_eq]
    linarith only [P.hold_id b]
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨le_rfl,ht⟩
  · exact fun _ h => h.1
  · intro k _
    rw [hfix]
  · intro k hk y hy hyk
    have hc := seed_consumption P hb hk.1
    have hyc := seed_consumption P hb hy.1
    have hfe := hyk.trans (le_mul_of_one_le_left (hb.le.trans hk.1) P.return_gt.le)
    have h1 := tangent P hc (sub_nonneg.mpr hfe)
    have h2 := tangent P hB hyc.le
    rw [← P.hold_eq b] at h2
    have h3 := mul_le_mul_of_nonneg_right (slopes k hk).1.le (sub_nonneg.mpr hy.1)
    rw [← P.hold_eq b] at h3
    unfold score
    linarith only [h1,mul_le_mul_of_nonneg_left h2 P.η_pos.le,h3]
  · intro k hk
    have hc := seed_consumption P hb hk.1
    have h1 := tangent P hB (mul_pos P.B_pos (hb.trans_le hk.1)).le
    have h2 := tangent P hc hB.le
    rw [show P.B*b-(P.R*k-b) = -P.R*(k-b) by unfold B; ring] at h2
    have h3 := mul_le_mul_of_nonneg_right (slopes k hk).2.le (sub_nonneg.mpr hk.1)
    simp only [score, holdNow, hfix]
    apply le_of_mul_le_mul_left _ P.gap
    linarith only [mul_le_mul_of_nonneg_left h1 (add_pos P.gap P.η_pos).le,
      mul_le_mul_of_nonneg_left h2 P.gap.le,h3,
      congrArg (fun u => P.η*u) (P.hold_id b),congrArg (fun u => P.η*u) (P.hold_id k)]
  · intro k hk
    exact Extension.initial_cap (V:=P.hold) P (hb.le.trans hk.1) hb.le
      (sub_nonneg.mp (seed_consumption P hb hk.1).le) (seed_bound P hb)
  · intro k _
    have hc : Continuous (fun z : ℝ => (P.R*z-b)^P.d+P.δ*P.hold b) :=
      ((Real.continuous_rpow_const P.d_pos.le).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
    exact hc.continuousWithinAt

#print axioms draw_seed
end GlobalStrictSaving.Market
