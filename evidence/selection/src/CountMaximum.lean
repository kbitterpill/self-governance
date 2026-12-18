import CountClip

/-!
# Unique maximizer of the clipped-count comparison

The final theorem includes the strict interval, equality of the two
tails, the exact value, and strict comparison with every other point
in the whole interval (0,2n−k].
-/
open Real Set Filter Topology
noncomputable section
namespace SelectionCounts

def massDiff (n k : ℕ) (y : ℝ) := pm k y - scaled n k y

theorem massDiff_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) {y : ℝ}
    (hy : 0 < y) (hu : y < width n k) :
    HasDerivAt (massDiff n k) ((pm k y*(1-R n k y))*((k:ℝ)-y)/y) y := by
  have hd := (pm_deriv hk hy).fun_sub (scaled_deriv hk h hy hu)
  have hp := pm_pos k hy
  have hs := square_pos hy hu
  convert hd using 1 <;> try rfl
  unfold R H
  field_simp

theorem diff_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) {y : ℝ}
    (hy : 0 < y) (hu : y < width n k) :
    HasDerivAt (diff n k) (k*gap n k y/y^2) y := by
  have hm := massDiff_deriv hk h hy hu
  have hs := ((hasDerivAt_const y (k:ℝ)).div (hasDerivAt_id' y) hy.ne').const_sub 1
  have hd := hm.fun_add (hs.fun_mul (gap_deriv h hy hu))
  have hd' : HasDerivAt (fun x => massDiff n k x+(1-k/x)*gap n k x)
      (k*gap n k y/y^2) y := by
    convert hd using 1 <;> try rfl
    simp only [Pi.div_apply]
    field_simp
    ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with x hx
  exact diff_eq h hx

theorem diff_cont {n k : ℕ} (h : k < n) {a b : ℝ} (ha : 0 < a) (hb : b ≤ width n k) :
    ContinuousOn (diff n k) (Icc a b) := by
  have hc : Continuous (mass n k) := by unfold mass; fun_prop
  have hp : Continuous (pm k) := by unfold pm; fun_prop
  have hr : ContinuousOn (rate n k) (Icc a b) :=
    fun y hy => (rate_deriv h (ha.le.trans hy.1)).continuousAt.continuousWithinAt
  have hs : ContinuousOn (scaled n k) (Icc a b) :=
    continuousOn_const.mul (hc.comp_continuousOn hr)
  have hg := (gap_cont h).mono (Set.Icc_subset_Icc ha.le hb)
  have hv : ContinuousOn (fun x => (k:ℝ)/x) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
  have hone : ContinuousOn (fun _ => (1:ℝ)) (Icc a b) := continuousOn_const
  refine ((hp.continuousOn.sub hs).add ((hone.sub hv).mul hg)).congr ?_
  exact fun x hx => diff_eq h (ha.trans_le hx.1)

theorem diff_lt_peak {n k : ℕ} (hk : 0 < k) (h : k < n) {y : ℝ} (hy : Crossing n k y)
    {x : ℝ} (hx : 0 < x) (hm : x ≤ width n k) (hne : x ≠ y) :
    diff n k x < diff n k y := by
  have hy0 := lt_trans (by positivity : (0:ℝ)<k) hy.left
  have hym := hy.right.trans (upper_lt h)
  rcases lt_or_gt_of_ne hne with hl|hr
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (diff n k)
      (fun z => k * gap n k z / z^2) hl (diff_cont h hx hym.le)
      (fun z hz => diff_deriv hk h (hx.trans hz.1) (hz.2.trans hym))
    have ht0 := hx.trans ht.1
    have hp := hy.before t ht0 ht.2
    have hf : 0 < k * gap n k t / t^2 := by positivity
    rw [he] at hf
    rw [lt_div_iff₀ (sub_pos.mpr hl), zero_mul] at hf
    exact sub_pos.mp hf
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (diff n k)
      (fun z => k * gap n k z / z^2) hr (diff_cont h hy0 hm)
      (fun z hz => diff_deriv hk h (hy0.trans hz.1) (hz.2.trans_le hm))
    have ht0 := hy0.trans ht.1
    have hp := hy.after t ht.1 (ht.2.le.trans hm)
    have hf : k * gap n k t / t^2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hp) (by positivity)
    rw [he] at hf
    rw [div_lt_iff₀ (sub_pos.mpr hr), zero_mul] at hf
    exact sub_neg.mp hf

theorem max_formula {n k : ℕ} (hk : 0 < k) (h : k < n) :
    ∃ y : ℝ, (k:ℝ) < y ∧ y < k + 2/3 ∧
      cdf n k (rate n k y) = pcdf k y ∧
      diff n k y = pm k y - (1-frac n k)*mass n k (rate n k y) ∧
      ∀ x : ℝ, 0 < x → x ≤ width n k → x ≠ y → diff n k x < diff n k y := by
  obtain ⟨y,hy⟩ := crossing hk h
  refine ⟨y,hy.left,hy.right,sub_eq_zero.mp hy.zero,?_,?_⟩
  · rw [diff_eq h (lt_trans (by positivity) hy.left),hy.zero,mul_zero,add_zero,scaled]
  · exact fun _ hx hm hne => diff_lt_peak hk h hy hx hm hne

end SelectionCounts
