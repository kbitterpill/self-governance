import UrnStop
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Maximum principle and the cubic barrier

A comparison on a closed interval uses only interior derivatives
and values at the two ends. No initial slope bound is required.
-/

open Set Filter
noncomputable section
namespace SelectionUrn.Barrier

private theorem minimum_curvature {f f' : ℝ → ℝ} {b x q : ℝ}
    (hx : x ∈ Ioo 0 b) (hm : IsMinOn f (Icc 0 b) x)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hd' : HasDerivAt f' q x) :
    0 ≤ q := by
  have hx' := (hm.isLocalMin (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (hd x)
  by_contra! hneg
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd').eventually_lt_const hneg
  obtain ⟨s,hs,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hlim
  obtain ⟨l,u,hl,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx.2 hl.2)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f f' hy
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hz' : z ∈ s := hi ⟨hl.1.trans hz.1, hz.2.trans (lt_min_iff.mp hy').2⟩
  have hl' : slope f' x z < 0 := hu ⟨hz', (show z ≠ x from hz.1.ne')⟩
  have hxy : f x ≤ f y := hm ⟨(hx.1.trans hy).le, (lt_min_iff.mp hy').1.le⟩
  rw [slope_def_field,hx',sub_zero,he] at hl'
  exact (not_lt_of_ge (div_nonneg (div_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr hy.le)) (sub_nonneg.mpr hz.1.le))) hl'

/-- If h f''+t f'-f ≤ 0 with h positive, any negative minimum
would have to occur at the boundary. -/
theorem maximum_principle {f f' f'' h : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hd' : ∀ t, HasDerivAt f' (f'' t) t)
    (hp : ∀ t ∈ Ioo 0 b, 0 < h t)
    (he : ∀ t ∈ Ioo 0 b, h t * f'' t + t * f' t - f t ≤ 0)
    (ha : 0 ≤ f 0) (hc : 0 ≤ f b) :
    ∀ t ∈ Icc 0 b, 0 ≤ f t := by
  have hcont : ContinuousOn f (Icc 0 b) := fun t _ => (hd t).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hcont
  intro t ht
  refine le_trans ?_ (show f x ≤ f t from hm ht)
  rcases hx.1.eq_or_lt with heq | ha'
  · rwa [← heq]
  rcases hx.2.eq_or_lt with heq | hb'
  · rwa [heq]
  have hu : x ∈ Ioo 0 b := ⟨ha',hb'⟩
  have hz := (hm.isLocalMin (Icc_mem_nhds ha' hb')).hasDerivAt_eq_zero (hd x)
  have hq := minimum_curvature hu hm hd (hd' x)
  have hc' := he x hu
  rw [hz, mul_zero, add_zero] at hc'
  exact (mul_nonneg (hp x hu).le hq).trans (sub_nonpos.mp hc')

def cubic (t : ℝ) := 0.38 * (1-t/1.6)^3
def lower (t : ℝ) := 0.38 * max (1-t/1.6) 0 ^ 3

def cubicD (t : ℝ) := -3*0.38/1.6 * (1-t/1.6)^2
def cubicDD (t : ℝ) := 6*0.38/1.6^2 * (1-t/1.6)

theorem lower_early {t : ℝ} (ht : t ≤ 1.6) : lower t = cubic t := by
  unfold lower cubic
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr ht))]

theorem lower_late {t : ℝ} (ht : 1.6 ≤ t) : lower t = 0 := by
  unfold lower
  rw [max_eq_right (sub_nonpos.mpr ((one_le_div (by norm_num)).mpr ht))]
  norm_num

theorem cubic_deriv (t : ℝ) : HasDerivAt cubic (cubicD t) t := by
  have h := (((hasDerivAt_id' t).div_const 1.6).const_sub 1).fun_pow 3
  convert h.const_mul 0.38 using 1 <;> try rfl
  unfold cubicD
  norm_num
  ring

theorem cubic_deriv' (t : ℝ) : HasDerivAt cubicD (cubicDD t) t := by
  have h := (((hasDerivAt_id' t).div_const 1.6).const_sub 1).fun_pow 2
  convert h.const_mul (-3*0.38/1.6) using 1 <;> try rfl
  unfold cubicDD
  norm_num
  ring

theorem cubic_subsolution {t c : ℝ} (ht : t ≤ 1.6) (hc : 1-0.58*t ≤ c) :
    0 ≤ c * cubicDD t + t * cubicD t - cubic t := by
  have hq : 0 ≤ 6*c-3*t*(1.6-t)-(1.6-t)^2 := by
    linarith only [hc, sq_nonneg (t-1.27)]
  have hd : 0 ≤ 1.6-t := by linarith
  have he := mul_nonneg hd hq
  unfold cubicDD cubicD cubic
  convert mul_nonneg (show (0:ℝ) ≤ 0.38/1.6^3 by norm_num) he using 1 <;> try rfl
  ring

/-- Cubic lower bound valid simultaneously for the two signs. -/
theorem compare {G D DD h : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt G (D t) t) (hd' : ∀ t, HasDerivAt D (DD t) t)
    (hh : ∀ t ∈ Icc (0:ℝ) 1.6, 1-0.58*t ≤ h t)
    (he : ∀ t, h t*DD t + t*D t - G t = 0)
    (ha : 0.38 ≤ G 0) (hb : 0 ≤ G 1.6) :
    ∀ t ∈ Icc (0:ℝ) 1.6, lower t ≤ G t := by
  intro t ht
  rw [lower_early ht.2, ← sub_nonneg]
  apply maximum_principle (f := fun t => G t - cubic t) (f' := fun t => D t - cubicD t)
    (f'' := fun t => DD t - cubicDD t) (h := h) (b := 1.6) (by norm_num)
    (fun t => (hd t).fun_sub (cubic_deriv t)) (fun t => (hd' t).fun_sub (cubic_deriv' t))
    _ _ _ _ t ht
  · intro x hx
    linarith only [hh x (Ioo_subset_Icc_self hx),hx.2]
  · intro x hx
    have hl := cubic_subsolution hx.2.le (hh x (Ioo_subset_Icc_self hx))
    linarith only [hl,he x]
  · unfold cubic
    linarith
  · unfold cubic
    norm_num at hb ⊢
    exact hb

end SelectionUrn.Barrier
