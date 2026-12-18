import ContactPeak
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A price witness without any regularity of the continuation

A price whose lower and upper suprema agree has a one-sided slope bound.
The weighted price difference attains its maximum at a positive price t.
We differentiate only a smooth lower support at t, never the value function.
-/

open Set Filter Topology
noncomputable section
namespace Future.Price

namespace Contact

/-- If a weighted affine lower support peaks against every smaller positive
price, its left slope is nonnegative. -/
lemma tangent {t n z u : ℝ} (ht : 0 < t)
    (best : ∀ s : ℝ, 0 < s → s < t →
      s^(n-1) * (u + (t-s)*z) ≤ t^(n-1)*u) :
    t*z ≤ (n-1)*u := by
  have hp := (hasDerivAt_id' t).rpow_const (p:=n-1) (Or.inl ht.ne')
  have hl := (((hasDerivAt_id' t).const_sub t).mul_const z).const_add u
  have deriv := hp.fun_mul hl
  have limit := (hasDerivAt_iff_tendsto_slope.mp deriv).mono_left (nhdsLT_le_nhdsNE _)
  have slope := ge_of_tendsto (b:=(0:ℝ)) limit (by
    filter_upwards [(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds,
                    self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field]
    apply div_nonneg_of_nonpos
    · apply sub_nonpos.mpr
      simpa only [sub_self, zero_mul, add_zero] using best s hs hst
    · exact sub_nonpos.mpr (mem_Iio.mp hst).le)
  simp only [one_mul, sub_self, zero_mul, add_zero, neg_mul] at slope
  rw [Real.rpow_sub_one ht.ne' (n-1)] at slope
  field_simp at slope
  rw [zero_mul] at slope
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right slope (Real.rpow_pos_of_pos ht _))

end Contact

open Contact

/-- The price and comparison needed by the stationary saving bound.
No continuity or attainment at any priced wealth is required. -/
theorem witness {W : ℝ → ℝ} {z n : ℝ} (w0 : W 0 = 0)
    (mon : StrictMonoOn W (Set.Ici 0)) (hz : 0 < z) (hn : 1 < n)
    (tail : Tail W n) : ∃ p P t u : ℝ, Witness W z n p P t u := by
  obtain ⟨p,hp,eq⟩ := crossing w0 mon hz hn tail
  obtain ⟨bot,top⟩ := Contact.split hz hn tail hp eq
  obtain ⟨t,ht,tp,_,best⟩ := peak w0 hz hn tail hp top
  let u := price W t - price W p
  refine ⟨p, price W p, t, u, hp, priced hn tail hp, ?_, ht, tp, ?_, ?_, ?_⟩
  · intro L h
    rw [bot]
    apply major hn tail (show (Ico (0:ℝ) z).Nonempty from ⟨0,le_rfl,hz⟩)
      (fun _ hw => hw.1) hp
    exact fun w hw => h w hw.1 hw.2
  · have dt : t*z ≤ (n-1)*u := by
      apply tangent ht
      intro s hs st
      have eq' := more_gain hz hn tail top hs st.le tp
      have cmp : u+(t-s)*z ≤ price W s-price W p := by
        unfold u
        linarith only [eq']
      exact (mul_le_mul_of_nonneg_left cmp (Real.rpow_nonneg hs.le (n-1))).trans (best s hs)
    unfold u at *
    linarith only [dt, gain hz hn tail top ht tp]
  · rw [show price W p + u = price W t by unfold u; ring]
    exact priced hn tail ht
  · intro s hs w hw
    have comp : price W s - price W p ≤ (t/s)^(n-1)*u := by
      rw [Real.div_rpow ht.le hs.le, div_mul_eq_mul_div]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hs (n-1))).mpr
      rw [mul_comm]
      exact best s hs
    linarith only [comp, offer hn tail hs hw]

end Future.Price
